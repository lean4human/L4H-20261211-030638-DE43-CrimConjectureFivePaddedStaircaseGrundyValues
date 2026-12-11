import Mathlib

-- CRIM evaluator adapted from TrureTuring, Apache-2.0.
-- D5/S0/Certificates/Games/CrimGrundyRefutation.lean at 1161e97e2525bf5f234321685d4420c8c52f30a4, lines 46–158.

/-- Row lengths. -/
private abbrev crimPaddedPosition := List ℕ

/-- Remove any positive row, preserving the order of all remaining rows. -/
private def crimPaddedRowMoves (p : crimPaddedPosition) : List crimPaddedPosition :=
  List.rec [] (fun n tail rest => (if n = 0 then [] else [tail]) ++ rest.map (n :: ·)) p

/-- Number of cells in column j, with columns numbered from zero. -/
private def crimPaddedHeight (p : crimPaddedPosition) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun n _ rest j => (if j < n then 1 else 0) + rest j) p

/-- Conjugation lists the positive column heights in increasing column order. -/
private def crimPaddedConjugate (p : crimPaddedPosition) : crimPaddedPosition :=
  ((List.range p.sum).map (crimPaddedHeight p)).filter (· != 0)

/-- Row deletion and column deletion by conjugating before and after a row deletion. -/
private def crimPaddedMoves (p : crimPaddedPosition) : List crimPaddedPosition :=
  crimPaddedRowMoves p ++ (crimPaddedRowMoves (crimPaddedConjugate p)).map crimPaddedConjugate

private def crimPaddedRowDecreases (p q : crimPaddedPosition) (h : q ∈ crimPaddedRowMoves p) : q.sum < p.sum := by
  induction p generalizing q with
  | nil => simp [crimPaddedRowMoves] at h
  | cons n p ih =>
    simp only [crimPaddedRowMoves, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨s, hs, rfl⟩
    · split_ifs at h with hn
      · simp at h
      · simp only [List.mem_singleton] at h
        subst q
        simp only [List.sum_cons]
        omega
    · simpa using Nat.add_lt_add_left (ih s hs) n

private def crimPaddedSumIndicator (w n : ℕ) (h : n ≤ w) :
    ((List.range w).map (fun j => if j < n then 1 else 0)).sum = n := by
  induction w with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp
  | succ w ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases hn : n ≤ w
    · rw [ih hn, if_neg (by omega)]
      omega
    · have : n = w + 1 := by omega
      subst n
      have he : ((List.range w).map (fun j => if j < w + 1 then 1 else 0)) =
          (List.range w).map (fun _ => 1) := by
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        simp [show j < w + 1 by omega]
      rw [he]
      simp

private def crimPaddedSumHeights (p : crimPaddedPosition) (w : ℕ) (h : ∀ n ∈ p, n ≤ w) :
    ((List.range w).map (crimPaddedHeight p)).sum = p.sum := by
  induction p with
  | nil => simp [crimPaddedHeight]
  | cons n p ih =>
    change ((List.range w).map (fun j => (if j < n then 1 else 0) + crimPaddedHeight p j)).sum =
      n + p.sum
    rw [List.sum_map_add, crimPaddedSumIndicator w n (h n (by simp)),
      ih (fun x hx => h x (by simp [hx]))]

private def crimPaddedSumNonzero (p : crimPaddedPosition) : (p.filter (· != 0)).sum = p.sum := by
  induction p with
  | nil => rfl
  | cons n p ih =>
    by_cases hn : n = 0 <;> simp [hn, ih]

private def crimPaddedConjugateSum (p : crimPaddedPosition) : (crimPaddedConjugate p).sum = p.sum := by
  rw [crimPaddedConjugate, crimPaddedSumNonzero]
  exact crimPaddedSumHeights p p.sum (fun n hn => List.single_le_sum (fun x _ => Nat.zero_le x) n hn)

private def crimPaddedMoveDecreases (p q : crimPaddedPosition) (h : q ∈ crimPaddedMoves p) : q.sum < p.sum := by
  simp only [crimPaddedMoves, List.mem_append, List.mem_map] at h
  rcases h with h | ⟨s, hs, rfl⟩
  · exact crimPaddedRowDecreases p q h
  · simpa [crimPaddedConjugateSum] using crimPaddedRowDecreases (crimPaddedConjugate p) s hs

private def crimPaddedMissingNonempty (s : Finset ℕ) :
    (Finset.range (s.card + 1) \ s).Nonempty := by
  apply Finset.sdiff_nonempty.mpr
  intro h
  have := Finset.card_le_card h
  simp only [Finset.card_range] at this
  omega

/-- Least natural number absent from a finite set, using Mathlib finite minima. -/
private def crimPaddedMex (s : Finset ℕ) : ℕ :=
  (Finset.range (s.card + 1) \ s).min' (crimPaddedMissingNonempty s)

/-- Sprague–Grundy evaluation by well-founded recursion on the total cell count. -/
private def crimPaddedGrundy : crimPaddedPosition → ℕ :=
  (measure List.sum).wf.fix fun p rec =>
    crimPaddedMex ((crimPaddedMoves p).attach.map
      (fun q => rec q.val (crimPaddedMoveDecreases p q.val q.property))).toFinset

/-- The descending positive staircase with its first row repeated. -/
private def crimPaddedStaircase (n : ℕ) : crimPaddedPosition :=
  n :: (List.range n).map (fun i => n - i)

/-- Conjecture 5 from page 18 of the first arXiv version. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    crimPaddedGrundy (crimPaddedStaircase n) =
      if n = 1 ∨ n = 3 then 2
      else if 6 ≤ n ∧ n % 2 = 0 then 1
      else if n = 5 then 5
      else 3
