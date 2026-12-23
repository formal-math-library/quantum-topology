/-
A small loop in corner data is removed by one first Reidemeister move.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.JogColumn
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Kink
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.LoopDrawing

/-!
# Loops

A horizontal part runs past the column of the next but one vertical part to a column just beyond
it, a short vertical part leads to a neighbouring row, and the vertical part then crosses the
first row: a loop.  Removing the loop gives data whose pictures differ by one first move.  The
small box of the move is made by drawing the loop together and adding a jog.

* `LowDimensionalTopology.GridPicture.isCorners_emod`: data given on one period.
* `LowDimensionalTopology.GridPicture.IsLoop.isKinkData`: the drawn loop makes one kink.
* `LowDimensionalTopology.GridPicture.IsLoop.reidemeisterStep`: one move removes it.
-/

open Grid Grid.RoundStair Diagram Diagram.PlaneDiagram

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K K' y : ℝ} {a b lev a' b' lev' : ℤ → ℝ} {D D' : PlaneDiagram 1}

/-- Values one apart on one period are corner data. -/
theorem isCorners_emod {N : ℕ} (hN : 2 ≤ N) {f g : ℤ → ℝ}
    (h : ∀ r s : ℤ, 0 ≤ r → r < s → s < N → 1 ≤ |f r - f s| ∧ 1 ≤ |g r - g s|) :
    ∃ K, IsCorners N K (fun q => f (q % N)) fun q => g (q % N) := by
  set M : ℝ := ∑ r ∈ Finset.Ico (0 : ℤ) N, (|f r| + |g r|) with hM
  have hN' : (0 : ℤ) < N := by omega
  have mem : ∀ q : ℤ, 0 ≤ q % N ∧ q % N < N := fun q =>
    ⟨Int.emod_nonneg q hN'.ne', Int.emod_lt_of_pos q hN'⟩
  have bound : ∀ q : ℤ, |f (q % N)| ≤ M ∧ |g (q % N)| ≤ M := fun q => by
    have hle := Finset.single_le_sum (f := fun r => |f r| + |g r|) (fun i _ => by positivity)
      (Finset.mem_Ico.2 (mem q))
    rw [hM]
    constructor <;> linarith [abs_nonneg (f (q % N)), abs_nonneg (g (q % N))]
  have apart : ∀ {u v : ℤ}, u % N ≠ v % N →
      1 ≤ |f (u % N) - f (v % N)| ∧ 1 ≤ |g (u % N) - g (v % N)| := by
    intro u v hne
    rcases lt_or_gt_of_ne hne with g₁ | g₁
    · exact h _ _ (mem u).1 g₁ (mem v).2
    · rw [abs_sub_comm, abs_sub_comm (g _)]
      exact h _ _ (mem v).1 g₁ (mem u).2
  have succ : ∀ q : ℤ, (q + 1) % N ≠ q % N := fun q e => by
    have := Int.eq_zero_of_abs_lt_dvd
      (Int.ModEq.dvd (show q % (N : ℤ) = (q + 1) % N from e.symm))
      (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  have dvd : ∀ u v : ℤ, u % N = v % N → (N : ℤ) ∣ u - v := fun u v e =>
    Int.ModEq.dvd (show v % (N : ℤ) = u % N from e.symm)
  refine ⟨2 * M, ⟨fun q => by simp, fun q => by simp, fun q => ⟨(apart (succ q)).1, ?_⟩,
    fun q => ⟨(apart (succ q)).2, ?_⟩, fun u v hlt => dvd u v (by_contra fun e => ?_),
    fun u v hlt => dvd u v (by_contra fun e => ?_)⟩⟩
  · linarith [abs_sub (f ((q + 1) % N)) (f (q % N)), (bound q).1, (bound (q + 1)).1]
  · linarith [abs_sub (g ((q + 1) % N)) (g (q % N)), (bound q).2, (bound (q + 1)).2]
  · linarith [(apart e).1]
  · linarith [(apart e).2]

/-- The periodic columns of the drawing. -/
noncomputable def drawnColumns (n : ℕ) (a' : ℤ → ℝ) (q : ℤ) : ℝ :=
  loopColumns n a' (q % ((n + 1 + 1 : ℕ) : ℤ))

/-- The periodic rows of the drawing. -/
noncomputable def drawnRows (n : ℕ) (b' : ℤ → ℝ) (y : ℝ) (q : ℤ) : ℝ :=
  loopRows n b' y (q % ((n + 1 + 1 : ℕ) : ℤ))

/-- The levels of the drawing: the jog has those of the parts before it. -/
def drawnLevels (n : ℕ) (lev' : ℤ → ℝ) (m : ℤ) : ℝ :=
  if m % (2 * (n + 1 + 1 : ℕ)) ≤ 2 * n then lev' (m % (2 * (n + 1 + 1 : ℕ)))
  else lev' (m % (2 * (n + 1 + 1 : ℕ)) - 2)

/-- The drawing on its first period. -/
theorem drawnColumns_eq {r : ℤ} (r0 : 0 ≤ r) (r1 : r ≤ n + 1) :
    drawnColumns n a' r = loopColumns n a' r := by
  simp only [drawnColumns, Int.emod_eq_of_lt r0 (show r < ((n + 1 + 1 : ℕ) : ℤ) by omega)]

/-- The drawn rows on their first period. -/
theorem drawnRows_eq {r : ℤ} (r0 : 0 ≤ r) (r1 : r ≤ n + 1) :
    drawnRows n b' y r = loopRows n b' y r := by
  simp only [drawnRows, Int.emod_eq_of_lt r0 (show r < ((n + 1 + 1 : ℕ) : ℤ) by omega)]

/-- The levels of the drawing are levels. -/
theorem isLevels_drawn (hvh : ∀ q p, lev' (2 * q) ≠ lev' (2 * p + 1)) (A B : ℤ → ℝ) :
    IsLevels (n + 1 + 1) A B (drawnLevels n lev') := by
  refine ⟨fun m => by simp [drawnLevels], fun q p _ => ?_⟩
  simp only [drawnLevels]
  have hu : (2 * q) % (2 * ((n + 1 + 1 : ℕ) : ℤ)) = 2 * (q % ((n + 1 + 1 : ℕ) : ℤ)) :=
    Int.mul_emod_mul_of_pos _ _ two_pos
  obtain ⟨v, hv⟩ : ∃ v : ℤ, (2 * p + 1) % (2 * ((n + 1 + 1 : ℕ) : ℤ)) = 2 * v + 1 := by
    refine ⟨(2 * p + 1) % (2 * ((n + 1 + 1 : ℕ) : ℤ)) / 2, ?_⟩
    have : (2 * p + 1) % (2 * ((n + 1 + 1 : ℕ) : ℤ)) % 2 = 1 := by
      rw [Int.emod_emod_of_dvd _ (dvd_mul_right 2 _)]
      omega
    omega
  rw [hu, hv]
  generalize q % ((n + 1 + 1 : ℕ) : ℤ) = u
  split_ifs
  · exact hvh u v
  · rw [show 2 * v + 1 - 2 = 2 * (v - 1) + 1 by ring]; exact hvh _ _
  · rw [show 2 * u - 2 = 2 * (u - 1) by ring]; exact hvh _ _
  · rw [show 2 * u - 2 = 2 * (u - 1) by ring, show 2 * v + 1 - 2 = 2 * (v - 1) + 1 by ring]
    exact hvh _ _

/-- The drawing keeps the levels of the data, the last pair doubled. -/
theorem drawnLevels_eq : (∀ m : ℤ, 0 ≤ m → m ≤ 2 * ((n + 1 : ℕ) : ℤ) - 2 →
      drawnLevels n lev' m = lev' m) ∧
    drawnLevels n lev' (2 * ((n + 1 : ℕ) : ℤ)) = lev' (2 * ((n + 1 : ℕ) : ℤ) - 2) ∧
    drawnLevels n lev' (2 * ((n + 1 : ℕ) : ℤ) + 1) = lev' (2 * ((n + 1 : ℕ) : ℤ) - 1) := by
  have small : ∀ m : ℤ, 0 ≤ m → m < 2 * (n : ℤ) + 4 →
      drawnLevels n lev' m = if m ≤ 2 * n then lev' m else lev' (m - 2) := fun m m0 m1 => by
    simp only [drawnLevels,
      Int.emod_eq_of_lt m0 (show m < 2 * ((n + 1 + 1 : ℕ) : ℤ) by push_cast; omega)]
  push_cast
  refine ⟨fun m m0 m1 => ?_, ?_, ?_⟩ <;> rw [small _ (by omega) (by omega)]
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega)]
  · rw [if_neg (by omega)]
    congr 1
    ring

namespace IsLoop

/-- The drawing is corner data. -/
theorem exists_isCorners_drawn (h : IsLoop n K a' b')
    (hy : y = loopSide n b' ∨ y = -2 * loopSide n b') :
    ∃ K', IsCorners (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' y) :=
  isCorners_emod (by omega) fun r s r0 rs s1 => h.sep_drawing hy r0 rs (by omega)

/-- The last horizontal part of the drawing is a jog. -/
theorem isJogColumn_drawn (h : IsLoop n K a' b')
    (hy : y = loopSide n b' ∨ y = -2 * loopSide n b')
    (hc : IsCorners (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' y)) :
    IsJogColumn (n + 1) K' (drawnColumns n a') (drawnRows n b' y) := by
  have h2 := h.two_le
  obtain ⟨c1, c2, c3, -, -⟩ := loopColumns_named n a'
  obtain ⟨d1, d2, d3⟩ := loopRows_named n b' y
  refine ⟨by omega, hc, ?_, fun q q0 q1 => ?_⟩
  · rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, add_sub_cancel_right,
      (drawnRows_eq (by omega) le_rfl), (drawnRows_eq (by omega) (by omega)),
      (drawnRows_eq le_rfl (by omega)), d2, d3, (h.far_snd y le_rfl (by omega)).1]
    rcases h.side_snd with ⟨s, -, e⟩ | ⟨s, -, e⟩ <;> rcases hy with rfl | rfl <;> rw [s]
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · push_cast at q1
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, add_sub_cancel_right,
      (drawnColumns_eq q0 (by omega)), (drawnColumns_eq (by omega) le_rfl),
      (drawnColumns_eq (by omega) (by omega)), c2, c3]
    rcases (by omega : q = n - 1 ∨ q + 1 < n) with rfl | g
    · rw [c1]
      rcases loopSide_cases n a' with s | s <;> rw [s] <;> rintro (⟨u, v⟩ | ⟨u, v⟩) <;> linarith
    · obtain ⟨e, -, f⟩ := h.far_fst q0 g
      rw [e]
      rcases f with ⟨g₁, -⟩ | ⟨g₁, -⟩ <;> rcases loopSide_cases n a' with s | s <;> rw [s] <;>
        rintro (⟨u, v⟩ | ⟨u, v⟩) <;> linarith

/-- The drawing is in a box at the part `n`. -/
theorem isBoxed_drawn (h : IsLoop n K a' b')
    (hy : y = loopSide n b' ∨ y = -2 * loopSide n b')
    (hc : IsCorners (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' y)) :
    IsBoxed (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' y) n := by
  have h2 := h.two_le
  obtain ⟨c1, c2, c3, -, -⟩ := loopColumns_named n a'
  obtain ⟨d1, d2, d3⟩ := loopRows_named n b' y
  have mem : ∀ q : ℤ, 0 ≤ q % ((n + 1 + 1 : ℕ) : ℤ) ∧ q % ((n + 1 + 1 : ℕ) : ℤ) < n + 2 ∧
      ∀ r : ℤ, 0 ≤ r → r ≤ n + 1 → ¬ ((n + 1 + 1 : ℕ) : ℤ) ∣ q - r →
        q % ((n + 1 + 1 : ℕ) : ℤ) ≠ r := fun q => by
    have h1 := Int.emod_lt_of_pos q (show (0 : ℤ) < (n + 1 + 1 : ℕ) by omega)
    refine ⟨Int.emod_nonneg q (by omega), by omega, fun r r0 r1 hnd e => hnd ?_⟩
    refine Int.ModEq.dvd (show r % ((n + 1 + 1 : ℕ) : ℤ) = q % _ from ?_)
    rw [e, Int.emod_eq_of_lt r0 (by omega)]
  refine ⟨by omega, isLoose_of_isCorners hc, ?_, ?_, ?_, ?_, ?_, fun q g₁ g₂ => ?_,
    fun q g₁ g₂ g₃ => ?_⟩
  · rw [(drawnColumns_eq (by omega) (by omega)), c1]
    rcases loopSide_cases n a' with s | s <;> rw [s] <;> norm_num
  · rw [(drawnColumns_eq (by omega) (by omega)), c2]
    norm_num
  · rw [(drawnRows_eq (by omega) (by omega)), d1]
    norm_num
  · rw [(drawnRows_eq (by omega) (by omega)), d2]
    rcases hy with rfl | rfl <;> rcases loopSide_cases n b' with s | s <;> rw [s] <;> norm_num
  · rw [(drawnRows_eq (by omega) le_rfl), d3]
    rcases loopSide_cases n b' with s | s <;> rw [s] <;> norm_num
  · obtain ⟨r0, r1, hne⟩ := mem q
    have n₁ := hne (n - 1) (by omega) (by omega) g₁
    have n₂ := hne n (by omega) (by omega) g₂
    simp only [drawnColumns]
    generalize q % ((n + 1 + 1 : ℕ) : ℤ) = u at *
    rcases (by omega : u + 1 < n ∨ u = n + 1) with g | rfl
    · exact (h.five_le y r0 g).1
    · rw [c3]
      rcases loopSide_cases n a' with s | s <;> rw [s] <;> norm_num
  · obtain ⟨r0, r1, hne⟩ := mem q
    have n₁ := hne (n - 1) (by omega) (by omega) g₁
    have n₂ := hne n (by omega) (by omega) g₂
    have n₃ := hne (n + 1) (by omega) le_rfl g₃
    simp only [drawnRows]
    generalize q % ((n + 1 + 1 : ℕ) : ℤ) = u at *
    exact (h.five_le y r0 (by omega)).2

/-- **The drawn loop makes one kink.** -/
theorem isKinkData (h : IsLoop n K a' b')
    (hc : IsCorners (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' (loopSide n b')))
    (hc' : IsCorners (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' (-2 * loopSide n b'))) :
    IsKinkData (n + 1 + 1) K' (drawnColumns n a') (drawnRows n b' (loopSide n b'))
      (drawnRows n b' (-2 * loopSide n b')) n := by
  have h2 := h.two_le
  obtain ⟨c1, c2, c3, -, -⟩ := loopColumns_named n a'
  refine ⟨h.isBoxed_drawn (Or.inl rfl) hc, h.isBoxed_drawn (Or.inr rfl) hc', fun q hq => ?_,
    ⟨?_, ?_⟩, ?_, ?_⟩
  · have hne : q % ((n + 1 + 1 : ℕ) : ℤ) ≠ n := fun e => hq
      (Int.ModEq.dvd (show (n : ℤ) % ((n + 1 + 1 : ℕ) : ℤ) = q % _ by
        rw [e, Int.emod_eq_of_lt (by omega) (by omega)]))
    simp only [drawnRows, loopRows, if_neg hne]
  · rintro ⟨-, hy⟩
    obtain ⟨d1, d2, d3⟩ := loopRows_named n b' (loopSide n b')
    rw [show (n : ℤ) - 2 + 1 = n - 1 by ring, (drawnRows_eq (by omega) (by omega)),
      (drawnRows_eq (by omega) (by omega)), (drawnRows_eq (by omega) le_rfl), d1, d2, d3] at hy
    rcases loopSide_cases n b' with s | s <;> rw [s] at hy <;> rcases hy with ⟨u, v⟩ | ⟨u, v⟩ <;>
      linarith
  all_goals try
    rintro ⟨hx, -⟩
    rw [(drawnColumns_eq (by omega) (by omega)), (drawnColumns_eq (by omega) (by omega)),
      (drawnColumns_eq (by omega) le_rfl), c1, c2, c3] at hx
    rcases loopSide_cases n a' with s | s <;> rw [s] at hx <;> rcases hx with ⟨u, v⟩ | ⟨u, v⟩ <;>
      linarith
  obtain ⟨d1, d2, d3⟩ := loopRows_named n b' (-2 * loopSide n b')
  constructor
  · rw [show (n : ℤ) - 2 + 1 = n - 1 by ring, (drawnColumns_eq (by omega) (by omega)),
      (drawnColumns_eq (r := (n : ℤ) - 2) (by omega) (by omega)),
      (drawnColumns_eq (by omega) (by omega)),
      c1, c2, (h.far_fst (r := (n : ℤ) - 2) (by omega) (by omega)).1]
    rcases h.side_fst with ⟨s, -, e⟩ | ⟨s, -, e⟩ <;> rw [s]
    · exact Or.inl ⟨by linarith, by norm_num⟩
    · exact Or.inr ⟨by norm_num, by linarith⟩
  · rw [show (n : ℤ) - 2 + 1 = n - 1 by ring, (drawnRows_eq (by omega) (by omega)),
      (drawnRows_eq (by omega) (by omega)), (drawnRows_eq (by omega) le_rfl), d1, d2, d3]
    rcases loopSide_cases n b' with s | s <;> rw [s]
    · exact Or.inl ⟨by norm_num, by norm_num⟩
    · exact Or.inr ⟨by norm_num, by norm_num⟩

/-- **A loop is one first move.**  Pictures of data with a loop and of the data without it, up to
the order of rows and columns and with the levels kept, differ by one move. -/
theorem reidemeisterStep {Ko : ℝ} (h : IsLoop n K a' b') (ho : IsCorners n Ko a b)
    (ha : ∀ q q' : ℤ, 0 ≤ q → q < n → 0 ≤ q' → q' < n →
      (a q < a q' ↔ a' (if q + 1 = n then n else q) < a' (if q' + 1 = n then n else q')))
    (hb : ∀ q q' : ℤ, 0 ≤ q → q < n → 0 ≤ q' → q' < n → (b q < b q' ↔ b' q < b' q'))
    (hD : IsPicture n a b lev D) (hD' : IsPicture (n + 1) a' b' lev' D')
    (hvh : ∀ q p, lev' (2 * q) ≠ lev' (2 * p + 1))
    (hlev : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * n - 2 → lev' m = lev m)
    (hlev₁ : lev' (2 * n) = lev (2 * n - 2)) (hlev₂ : lev' (2 * n + 1) = lev (2 * n - 1)) :
    D.ReidemeisterStep D' := by
  have h2 := h.two_le
  obtain ⟨K₁, cBig⟩ := h.exists_isCorners_drawn (y := loopSide n b') (Or.inl rfl)
  obtain ⟨K₂, cBig'⟩ := h.exists_isCorners_drawn (y := -2 * loopSide n b') (Or.inr rfl)
  -- the data between: the loop replaced by a staircase
  obtain ⟨K₃, cMid⟩ := isCorners_emod (N := n + 1) (f := stairColumns n a')
      (g := loopRows n b' (loopSide n b')) (by omega) fun r s r0 rs s1 => by
    have hs : s = n ∨ s < n := by push_cast at s1; omega
    obtain ⟨e₁, e₂⟩ := h.sep_drawing (Or.inl rfl) r0 rs (by omega)
    refine ⟨?_, e₂⟩
    rw [stairColumns, if_neg (show r ≠ n by omega)]
    rcases hs with rfl | hs
    · rw [(loopColumns_named n a').2.2.2.2, ← (loopColumns_named n a').2.2.1]
      exact (h.sep_drawing (Or.inl rfl) r0 (by omega : r < (n : ℤ) + 1) le_rfl).1
    · rwa [stairColumns, if_neg (show s ≠ n by omega)]
  set A₁ : ℤ → ℝ := fun q => stairColumns n a' (q % ((n + 1 : ℕ) : ℤ)) with hA₁
  set B₁ : ℤ → ℝ := fun q => loopRows n b' (loopSide n b') (q % ((n + 1 : ℕ) : ℤ)) with hB₁
  have small : ∀ r : ℤ, 0 ≤ r → r ≤ n →
      A₁ r = stairColumns n a' r ∧ B₁ r = loopRows n b' (loopSide n b') r := fun r r0 r1 => by
    simp only [hA₁, hB₁, Int.emod_eq_of_lt r0 (show r < ((n + 1 : ℕ) : ℤ) by omega), and_self]
  obtain ⟨-, -, -, -, -, -, -, hl', -, -⟩ := id hD'
  obtain ⟨P, hP⟩ := exists_isPicture (isLoose_of_isCorners cBig)
    (isLevels_drawn (n := n) hvh (drawnColumns n a') (drawnRows n b' (loopSide n b')))
    (Nat.succ_pos _)
  obtain ⟨P', hP'⟩ := exists_isPicture (isLoose_of_isCorners cBig')
    (isLevels_drawn (n := n) hvh (drawnColumns n a') (drawnRows n b' (-2 * loopSide n b')))
    (Nat.succ_pos _)
  obtain ⟨M, hM⟩ := exists_isPicture (isLoose_of_isCorners cMid)
    (lev := lev') ⟨hl'.periodic, fun q p _ => hvh q p⟩ (Nat.succ_pos _)
  obtain ⟨L₀, L₁, L₂⟩ := drawnLevels_eq (n := n) (lev' := lev')
  have merged : ∀ q : ℤ, 0 ≤ q → q < (n + 1 : ℕ) →
      drawnColumns n a' (if q + 1 = (n + 1 : ℕ) then ((n + 1 : ℕ) : ℤ) else q) =
        stairColumns n a' q := by
    intro q q0 q1
    push_cast at q1 ⊢
    split_ifs with e
    · rw [(drawnColumns_eq (by omega) le_rfl), show q = n by omega, (loopColumns_named n a').2.2.1,
        (loopColumns_named n a').2.2.2.2]
    · rw [(drawnColumns_eq q0 (by omega)), stairColumns, if_neg (by omega)]
  have isoD' : D'.PlaneIsotopic P' := by
    refine (h.isJogColumn_drawn (Or.inr rfl) cBig').planeIsotopic h.corners ?_ ?_ hD' hP' L₀ L₁ L₂
    · intro q q' q0 q1 q0' q1'
      rw [merged q q0 q1, merged q' q0' q1']
      exact h.order_stairColumns q0 (by omega) q0' (by omega)
    · intro q q' q0 q1 q0' q1'
      rw [(drawnRows_eq q0 (by omega)), (drawnRows_eq q0' (by omega))]
      exact h.order_loopRows q0 (by omega) q0' (by omega) (Or.inl rfl)
  have isoM : M.PlaneIsotopic P := by
    refine (h.isJogColumn_drawn (Or.inl rfl) cBig).planeIsotopic cMid ?_ ?_ hM hP L₀ L₁ L₂
    · intro q q' q0 q1 q0' q1'
      rw [merged q q0 q1, merged q' q0' q1']
      show A₁ q < A₁ q' ↔ _
      rw [(small q q0 (by omega)).1, (small q' q0' (by omega)).1]
    · intro q q' q0 q1 q0' q1'
      show B₁ q < B₁ q' ↔ _
      rw [(small q q0 (by omega)).2, (small q' q0' (by omega)).2, (drawnRows_eq q0 (by omega)),
        (drawnRows_eq q0' (by omega))]
  have isoD : D.PlaneIsotopic M := by
    have jog : IsJogColumn n K₃ A₁ B₁ := by
      refine ⟨h2, cMid, ?_, fun q q0 q1 => ?_⟩
      · rw [(small n (by omega) le_rfl).2, (small (n - 1) (by omega) (by omega)).2,
          (small 0 le_rfl (by omega)).2, (loopRows_named n b' _).1, (loopRows_named n b' _).2.1,
          (h.far_snd _ le_rfl (by omega)).1]
        rcases h.side_snd with ⟨s, -, e⟩ | ⟨s, -, e⟩ <;> rw [s]
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rw [(small n (by omega) le_rfl).1, (small (n - 1) (by omega) (by omega)).1,
          (small q q0 (by omega)).1, (loopColumns_named n a').2.2.2.1,
          (loopColumns_named n a').2.2.2.2]
        obtain ⟨-, e, f⟩ := h.far_fst q0 q1
        rw [e]
        rcases f with ⟨g, -⟩ | ⟨g, -⟩ <;> rcases loopSide_cases n a' with s | s <;> rw [s] <;>
          rintro (⟨u, v⟩ | ⟨u, v⟩) <;> linarith
    refine jog.planeIsotopic ho ?_ ?_ hD hM hlev hlev₁ hlev₂
    · intro q q' q0 q1 q0' q1'
      have idx : ∀ r : ℤ, 0 ≤ r → r < n →
          0 ≤ (if r + 1 = n then (n : ℤ) else r) ∧ (if r + 1 = n then (n : ℤ) else r) ≤ n :=
        fun r r0 r1 => by split_ifs <;> omega
      obtain ⟨i0, i1⟩ := idx q q0 q1
      obtain ⟨i0', i1'⟩ := idx q' q0' q1'
      rw [ha q q' q0 q1 q0' q1', (small _ i0 i1).1, (small _ i0' i1').1]
      exact h.order_stairColumns i0 i1 i0' i1'
    · intro q q' q0 q1 q0' q1'
      rw [hb q q' q0 q1 q0' q1', (small q q0 (by omega)).2, (small q' q0' (by omega)).2]
      exact h.order_loopRows q0 (by omega) q0' (by omega) (Or.inr ⟨q1, q1'⟩)
  have up : ∀ {g : ℤ → ℝ} {K₀ : ℝ}, IsCorners (n + 1 + 1) K₀ (drawnColumns n a') g →
      K₀ ≤ max K₁ K₂ → IsCorners (n + 1 + 1) (max K₁ K₂) (drawnColumns n a') g := fun hf hK =>
    ⟨hf.periodic_fst, hf.periodic_snd,
      fun q => ⟨(hf.step_fst q).1, (hf.step_fst q).2.trans hK⟩,
      fun q => ⟨(hf.step_snd q).1, (hf.step_snd q).2.trans hK⟩, hf.sep_fst, hf.sep_snd⟩
  obtain ⟨F, F', i₁, hmove, i₂⟩ :=
    (h.isKinkData (up cBig (le_max_left _ _)) (up cBig' (le_max_right _ _))).reidemeisterStep hP hP'
  exact ⟨F, F', (isoD.trans isoM).trans i₁, hmove, i₂.trans isoD'.symm⟩

end IsLoop

end LowDimensionalTopology.GridPicture
