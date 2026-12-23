import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap

/-!
# The pair of graphs of the Asaeda–Haagerup subfactor determines the lattice

The square of the two Asaeda–Haagerup graphs has weights in `D = (5 + √17) / 2`.  A gauge makes
twenty four values positive, and then the unitarity relations, all of them degenerate, give the
other eleven.  So the square and the exchanged square are rigid.

## Main results

* `SmallIndexSubfactors.ah_gaugeEq`: two biunitary families on the square differ by a gauge.
* `SmallIndexSubfactors.ahGraded_isomorphic`, `SmallIndexSubfactors.ahDual_isomorphic`.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- The square of the norm of the Asaeda–Haagerup graphs. -/
def ahD : ℝ := (5 + √17) / 2

/-- The equation of `ahD`. -/
theorem ahD_sq : ahD ^ 2 = 5 * ahD - 2 := by
  have h : √17 ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold ahD
  linear_combination h / 4

/-- The number `ahD` is more than four. -/
theorem four_lt_ahD : 4 < ahD := by
  have h : (4 : ℝ) < √17 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold ahD
  linarith

/-- The edges of the graph of the row `0`. -/
def ahTop : Fin 9 → Fin 6 → Bool := fun x y =>
  (![[0], [0, 1], [1, 2], [2, 3], [2, 4], [3, 5], [4], [4], [5]] x : List (Fin 6)).contains y

/-- The twisted edges from the even vertices of the row `0`. -/
def ahLeft : Fin 9 → Fin 6 → Bool := fun x z =>
  (![[0], [0, 1], [1, 2], [2, 3], [2, 4], [4], [4], [3, 5], [5]] x : List (Fin 6)).contains z

/-- The edges of the graph of the row `1`. -/
def ahRes : Fin 6 → Fin 6 → Bool := fun y u =>
  (![[0], [0, 1], [1, 2], [2, 3, 4], [2], [4, 5]] u : List (Fin 6)).contains y

/-- The square of four graphs of the Asaeda–Haagerup pair. -/
def ahSquare : Square (Fin 9) (Fin 6) (Fin 6) (Fin 6) where
  top := ahTop
  left := ahLeft
  right := ahRes
  bottom := ahRes
  wX := ![1, ahD - 1, 2 * ahD - 1, 2 * ahD - 1, 2 * ahD, ahD - 1, ahD - 1, ahD - 1, 1]
  wY := fun y => √ahD * ![1, ahD - 2, ahD + 1, ahD - 2, ahD - 1, 1] y
  wZ := fun z => √ahD * ![1, ahD - 2, ahD + 1, ahD - 2, ahD - 1, 1] z
  wU := ![1, ahD - 1, 2 * ahD - 1, 3 * ahD - 2, ahD + 1, ahD]

/-- The square of the Asaeda–Haagerup pair with depths and bases. -/
abbrev ahGraded : GradedSquare (Fin 9) (Fin 6) (Fin 6) (Fin 6) where
  toSquare := ahSquare
  dX := ![0, 2, 4, 6, 6, 8, 8, 8, 10]
  dY := ![1, 3, 5, 7, 7, 9]
  dZ := ![1, 3, 5, 7, 7, 9]
  dU := ![0, 2, 4, 6, 6, 8]
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := by decide
  odd_dY := by decide
  odd_dZ := by decide
  even_dU := by decide
  dist_top := by decide
  dist_bottom := by decide
  dist_left := by decide
  dist_right := by decide
  wX_pos x := by
    have := four_lt_ahD
    fin_cases x <;> simp [ahSquare] <;> linarith
  wY_pos y := by
    have := four_lt_ahD
    fin_cases y <;> simp [ahSquare] <;>
      first | linarith | exact mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)
  wZ_pos z := by
    have := four_lt_ahD
    fin_cases z <;> simp [ahSquare] <;>
      first | linarith | exact mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)
  wU_pos u := by
    have := four_lt_ahD
    fin_cases u <;> simp [ahSquare] <;> linarith

/-- Twenty four cells, each with an edge that is on none of the later ones. -/
def ahTree : List ((Fin 9 × Fin 6 × Fin 6 × Fin 6) × Edge (Fin 9) (Fin 6) (Fin 6) (Fin 6)) :=
  [((2, 4, 2, 2), .inl (.inr (2, 4))), ((3, 3, 2, 3), .inl (.inl (3, 3))),
    ((3, 2, 2, 2), .inr (.inl (3, 2))), ((3, 3, 3, 2), .inl (.inl (3, 2))),
    ((5, 3, 4, 3), .inl (.inl (5, 3))), ((5, 5, 4, 5), .inl (.inl (5, 5))),
    ((4, 5, 4, 4), .inl (.inr (4, 5))), ((4, 3, 2, 4), .inl (.inl (4, 4))),
    ((2, 3, 2, 2), .inl (.inr (2, 3))), ((2, 2, 1, 2), .inl (.inl (2, 2))),
    ((1, 2, 1, 1), .inl (.inr (1, 2))), ((1, 1, 0, 1), .inl (.inl (1, 1))),
    ((0, 1, 0, 0), .inl (.inr (0, 1))), ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((1, 0, 0, 0), .inl (.inr (0, 0))), ((1, 1, 1, 0), .inl (.inl (1, 0))),
    ((2, 1, 1, 1), .inl (.inr (1, 1))), ((2, 2, 2, 1), .inl (.inl (2, 1))),
    ((4, 2, 2, 2), .inl (.inr (2, 2))), ((4, 3, 4, 2), .inl (.inl (4, 2))),
    ((6, 3, 4, 4), .inl (.inl (6, 4))), ((7, 3, 3, 4), .inl (.inr (3, 3))),
    ((7, 5, 5, 4), .inl (.inl (7, 4))), ((8, 5, 5, 5), .inl (.inl (8, 5)))]

/-- The absolute value in the block of size two at the depth `2`. -/
def ahA : ℝ := √(ahD * (ahD - 2)) / (ahD - 1)

/-- The absolute value in the block of size two at the depth `4`. -/
def ahB : ℝ := √(ahD * (ahD - 2) * (ahD + 1)) / (2 * ahD - 1)

/-- The absolute value in the first block of size two at the depth `6`. -/
def ahC : ℝ := √(ahD * (ahD + 1) * (ahD - 2) / ((2 * ahD - 1) * (3 * ahD - 2)))

/-- The absolute value in the second block of size two at the depth `6`. -/
def ahE : ℝ := √((ahD + 1) * (ahD - 1) / (2 * (3 * ahD - 2)))

/-- The values that the cells of `ahTree` force on the other cells. -/
def ahValues : List ((Fin 9 × Fin 6 × Fin 6 × Fin 6) × ℝ) :=
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1),
    ((1, 1, 0, 0), -(1 / (ahD - 1))), ((1, 1, 0, 1), ahA), ((1, 1, 1, 0), ahA),
    ((1, 1, 1, 1), 1 / (ahD - 1)), ((1, 2, 1, 1), 1), ((2, 1, 1, 1), 1),
    ((2, 2, 1, 1), -(1 / (2 * ahD - 1))), ((2, 2, 1, 2), ahB), ((2, 2, 2, 1), ahB),
    ((2, 2, 2, 2), 1 / (2 * ahD - 1)), ((2, 3, 2, 2), 1), ((2, 4, 2, 2), 1),
    ((3, 2, 2, 2), 1), ((3, 3, 2, 2), -((ahD + 2) / (3 * ahD - 2))), ((3, 3, 2, 3), ahC),
    ((3, 3, 3, 2), ahC), ((3, 3, 3, 3), (ahD + 2) / (3 * ahD - 2)), ((3, 4, 2, 2), 1),
    ((4, 2, 2, 2), 1), ((4, 3, 2, 2), ahD / (3 * ahD - 2)), ((4, 3, 2, 4), ahE),
    ((4, 3, 4, 2), ahE), ((4, 3, 4, 4), -(ahD / (3 * ahD - 2))), ((4, 4, 2, 2), -1),
    ((4, 5, 4, 4), 1), ((5, 3, 4, 3), 1), ((5, 5, 4, 5), 1), ((6, 3, 4, 4), 1),
    ((6, 5, 4, 4), 1), ((7, 3, 3, 4), 1), ((7, 5, 5, 4), 1), ((8, 5, 5, 5), 1)]

variable {W : Cells (Fin 9) (Fin 6) (Fin 6) (Fin 6)}

/-- The absolute values in the blocks of size two. -/
private theorem ah_norms (hW : ahSquare.IsBiunitary W) :
    ‖W 1 1 0 1‖ = ahA ∧ ‖W 1 1 1 0‖ = ahA ∧ ‖W 2 2 1 2‖ = ahB ∧ ‖W 2 2 2 1‖ = ahB ∧
    ‖W 3 3 2 3‖ = ahC ∧ ‖W 3 3 3 2‖ = ahC ∧ ‖W 4 3 2 4‖ = ahE ∧ ‖W 4 3 4 2‖ = ahE ∧
    ‖W 3 3 2 2‖ = (ahD + 2) / (3 * ahD - 2) ∧ ‖W 4 3 2 2‖ = ahD / (3 * ahD - 2) := by
  have h4 := four_lt_ahD
  have hs : √ahD * √ahD = ahD := Real.mul_self_sqrt (by linarith)
  have p1 : 0 < ahD - 1 := by linarith
  have p2 : 0 < ahD - 2 := by linarith
  have p3 : 0 < 2 * ahD - 1 := by linarith
  have p4 : 0 < 3 * ahD - 2 := by linarith
  have p0 : 0 < ahD := by linarith
  have hA2 : ahA ^ 2 = ahD * (ahD - 2) / (ahD - 1) ^ 2 := by
    rw [ahA, div_pow, Real.sq_sqrt (by positivity)]
  have hB2 : ahB ^ 2 = ahD * (ahD - 2) * (ahD + 1) / (2 * ahD - 1) ^ 2 := by
    rw [ahB, div_pow, Real.sq_sqrt (by positivity)]
  have hC2 : ahC ^ 2 = ahD * (ahD + 1) * (ahD - 2) / ((2 * ahD - 1) * (3 * ahD - 2)) :=
    Real.sq_sqrt (by positivity)
  have hE2 : ahE ^ 2 = (ahD + 1) * (ahD - 1) / (2 * (3 * ahD - 2)) :=
    Real.sq_sqrt (by positivity)
  have q4 : ahD * 3 - 2 ≠ 0 := by linarith
  have q3 : ahD * 2 - 1 ≠ 0 := by linarith
  have hA : 0 ≤ ahA := by unfold ahA; positivity
  have hB : 0 ≤ ahB := by unfold ahB; positivity
  have a1101 : ‖W 1 1 0 1‖ = ahA := by
    have h := hW.sum_norm_sq_X 0 1 1 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (ahD - 2) * hs
  have a1110 : ‖W 1 1 1 0‖ = ahA := by
    have h := hW.sum_norm_sq_X 1 0 1 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (ahD - 2) * hs
  have a2212 : ‖W 2 2 1 2‖ = ahB := by
    have h := hW.sum_norm_sq_X 1 2 2 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hB ?_
    rw [hB2]
    field_simp at h ⊢
    linear_combination h + (ahD - 2) * (ahD + 1) * hs
  have a2221 : ‖W 2 2 2 1‖ = ahB := by
    have h := hW.sum_norm_sq_X 2 1 2 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hB ?_
    rw [hB2]
    field_simp at h ⊢
    linear_combination h + (ahD - 2) * (ahD + 1) * hs
  have a3323 : ‖W 3 3 2 3‖ = ahC := by
    have h := hW.sum_norm_sq_X 2 3 3 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq (Real.sqrt_nonneg _) ?_
    rw [hC2]
    field_simp at h ⊢
    linear_combination h + (ahD - 2) * (ahD + 1) * hs
  have a3332 : ‖W 3 3 3 2‖ = ahC := by
    have h := hW.sum_norm_sq_X 3 2 3 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq (Real.sqrt_nonneg _) ?_
    rw [hC2]
    field_simp at h ⊢
    linear_combination h + (ahD - 2) * (ahD + 1) * hs
  have a4324 : ‖W 4 3 2 4‖ = ahE := by
    have h := hW.sum_norm_sq_X 2 4 3 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq (Real.sqrt_nonneg _) ?_
    rw [hE2]
    field_simp at h ⊢
    refine mul_left_cancel₀ p0.ne' ?_
    linear_combination h + (ahD - 1) * (ahD + 1) * hs
  have a4342 : ‖W 4 3 4 2‖ = ahE := by
    have h := hW.sum_norm_sq_X 4 2 3 (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_succ, hW.eq_zero] at h
    refine norm_eq_of_sq_eq (Real.sqrt_nonneg _) ?_
    rw [hE2]
    field_simp at h ⊢
    refine mul_left_cancel₀ p0.ne' ?_
    linear_combination h + (ahD - 1) * (ahD + 1) * hs
  have hD := ahD_sq
  have a3322 : ‖W 3 3 2 2‖ = (ahD + 2) / (3 * ahD - 2) := by
    have h := hW.sum_norm_sq_Y 3 3 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, a3323, hC2] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    field_simp at h ⊢
    grind
  have a4322 : ‖W 4 3 2 2‖ = ahD / (3 * ahD - 2) := by
    have h := hW.sum_norm_sq_Y 4 3 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, a4324, hE2] at h
    refine norm_eq_of_sq_eq (by positivity) ?_
    field_simp at h ⊢
    grind
  exact ⟨a1101, a1110, a2212, a2221, a3323, a3332, a4324, a4342, a3322, a4322⟩

/-- The values on `ahTree`. -/
private theorem ah_tree_values (hW : ahSquare.IsBiunitary W)
    (hn : ∀ p ∈ ahTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 2 4 2 2 = 1 ∧ W 3 3 2 3 = (ahC : ℂ) ∧ W 3 2 2 2 = 1 ∧ W 3 3 3 2 = (ahC : ℂ) ∧
    W 5 3 4 3 = 1 ∧
    W 5 5 4 5 = 1 ∧ W 4 5 4 4 = 1 ∧ W 4 3 2 4 = (ahE : ℂ) ∧ W 2 3 2 2 = 1 ∧ W 2 2 1 2 = (ahB : ℂ) ∧
    W 1 2 1 1 = 1 ∧ W 1 1 0 1 = (ahA : ℂ) ∧ W 0 1 0 0 = 1 ∧ W 0 0 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧
    W 1 1 1 0 = (ahA : ℂ) ∧ W 2 1 1 1 = 1 ∧ W 2 2 2 1 = (ahB : ℂ) ∧ W 4 2 2 2 = 1 ∧
    W 4 3 4 2 = (ahE : ℂ) ∧ W 6 3 4 4 = 1 ∧ W 7 3 3 4 = 1 ∧ W 7 5 5 4 = 1 ∧ W 8 5 5 5 = 1 := by
  obtain ⟨a1101, a1110, a2212, a2221, a3323, a3332, a4324, a4342, -, -⟩ :=
    ah_norms hW
  have n1 : ∀ {x u z y}, ahSquare.left x z = true → ahSquare.bottom z u = true →
      (∀ y', ahSquare.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a2422 : ‖W 2 4 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3222 : ‖W 3 2 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5343 : ‖W 5 3 4 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5545 : ‖W 5 5 4 5‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4544 : ‖W 4 5 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2322 : ‖W 2 3 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1211 : ‖W 1 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4222 : ‖W 4 2 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a6344 : ‖W 6 3 4 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7334 : ‖W 7 3 3 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a7554 : ‖W 7 5 5 4‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a8555 : ‖W 8 5 5 5‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [ahTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a2422, a3323, a3222, a3332, a5343, a5545, a4544, a4324, a2322, a2212, a1211,
    a1101, a0100, a0000, a1000, a1110, a2111, a2221, a4222, a4342, a6344, a7334, a7554, a8555,
    Complex.ofReal_one] at hn
  exact hn

/-- The values derived in the blocks of size two at the depths `2` and `4`. -/
private theorem ah_chain_values (hW : ahSquare.IsBiunitary W)
    (hn : ∀ p ∈ ahTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 1 1 0 0 = -(1 / ((ahD : ℂ) - 1)) ∧ W 1 1 1 1 = 1 / ((ahD : ℂ) - 1) ∧
    W 2 2 1 1 = -(1 / (2 * (ahD : ℂ) - 1)) ∧ W 2 2 2 2 = 1 / (2 * (ahD : ℂ) - 1) := by
  obtain ⟨t2422, t3323, t3222, t3332, t5343, t5545, t4544, t4324, t2322, t2212, t1211, t1101,
    t0100, t0000, t1000, t1110, t2111, t2221, t4222, t4342, t6344, t7334, t7554, t8555⟩ :=
    ah_tree_values hW hn
  have h4 := four_lt_ahD
  have h1 : (ahD : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith
  have h2 : 2 * (ahD : ℂ) - 1 ≠ 0 := by
    have : ((2 * ahD - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have h2' : (ahD : ℂ) * 2 - 1 ≠ 0 := by rwa [mul_comm]
  have hA : (ahA : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ahA]
    exact div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne' (by linarith)
  have hB : (ahB : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ahB]
    exact div_ne_zero (Real.sqrt_pos.2 (mul_pos (by nlinarith) (by linarith))).ne' (by linarith)
  have v1100 : W 1 1 0 0 = -(1 / ((ahD : ℂ) - 1)) := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_six, hW.eq_zero, t0000, t1000, t0100] at h
    field_simp
    linear_combination h
  have v1111 : W 1 1 1 1 = 1 / ((ahD : ℂ) - 1) := by
    have h := hW.sum_Y 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1110, t1101, v1100] at h
    refine mul_right_cancel₀ hA ?_
    linear_combination h
  have v2211 : W 2 2 1 1 = -(1 / (2 * (ahD : ℂ) - 1)) := by
    have h := hW.sum_U 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_six, hW.eq_zero, t2111, t1211, v1111] at h
    field_simp at h ⊢
    linear_combination h
  have v2222 : W 2 2 2 2 = 1 / (2 * (ahD : ℂ) - 1) := by
    have h := hW.sum_Y 2 2 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, map_ofNat, t2221, t2212, v2211] at h
    refine mul_right_cancel₀ hB ?_
    linear_combination h
  exact ⟨v1100, v1111, v2211, v2222⟩

/-- The values derived at the branches. -/
private theorem ah_branch_values (hW : ahSquare.IsBiunitary W)
    (hn : ∀ p ∈ ahTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 3 3 2 2 = -((ahD + 2) / (3 * ahD - 2) : ℝ) ∧ W 3 4 2 2 = 1 ∧
    W 3 3 3 3 = ((ahD + 2) / (3 * ahD - 2) : ℝ) ∧ W 4 3 2 2 = (ahD / (3 * ahD - 2) : ℝ) ∧
    W 4 4 2 2 = -1 ∧ W 4 3 4 4 = -(ahD / (3 * ahD - 2) : ℝ) ∧ W 6 5 4 4 = 1 := by
  obtain ⟨t2422, t3323, t3222, t3332, t5343, t5545, t4544, t4324, t2322, t2212, t1211, t1101,
    t0100, t0000, t1000, t1110, t2111, t2221, t4222, t4342, t6344, t7334, t7554, t8555⟩ :=
    ah_tree_values hW hn
  obtain ⟨-, -, -, v2222⟩ := ah_chain_values hW hn
  obtain ⟨-, -, -, -, -, -, -, -, a3322, a4322⟩ := ah_norms hW
  have h4 := four_lt_ahD
  have a3422 : ‖W 3 4 2 2‖ = 1 := hW.norm_eq_one (by decide) (by decide) (by decide)
  have a4422 : ‖W 4 4 2 2‖ = 1 := hW.norm_eq_one (by decide) (by decide) (by decide)
  have hp : 0 < 3 * ahD - 2 := by linarith
  have q4 : ahD * 3 - 2 ≠ 0 := by linarith
  have h2 : 2 * (ahD : ℂ) - 1 ≠ 0 := by
    have : ((2 * ahD - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have hp' : ((3 * ahD - 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
  have hp'' : (ahD : ℂ) * 3 - 2 ≠ 0 := by
    have : ((ahD * 3 - 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 q4
    simpa using this
  obtain ⟨v3422, e3322⟩ : W 3 4 2 2 = ((1 : ℝ) : ℂ) ∧
      ((3 * ahD - 2 : ℝ) : ℂ) * W 3 3 2 2 = -((1 + (ahD + 1) * 1 : ℝ) : ℂ) := by
    refine eq_of_degenerate ?_ a3322 a3422 rfl ?_ (by linarith) one_ne_zero
    · have h := hW.sum_U 2 2 3 2 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [ahSquare, Fin.sum_univ_six, hW.eq_zero, map_ofNat, t3222, t2322,
        t2422, v2222] at h
      field_simp at h
      push_cast
      linear_combination h
    · field_simp
      ring
  obtain ⟨v4422, e4322⟩ : W 4 4 2 2 = ((-1 : ℝ) : ℂ) ∧
      ((3 * ahD - 2 : ℝ) : ℂ) * W 4 3 2 2 = -((1 + (ahD + 1) * (-1) : ℝ) : ℂ) := by
    refine eq_of_degenerate ?_ a4322 a4422 (by norm_num) ?_ (by linarith) one_ne_zero
    · have h := hW.sum_U 2 2 4 2 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [ahSquare, Fin.sum_univ_six, hW.eq_zero, map_ofNat, t4222, t2322,
        t2422, v2222] at h
      field_simp at h
      push_cast
      linear_combination h
    · field_simp
      ring
  have v3322 : W 3 3 2 2 = -((ahD + 2) / (3 * ahD - 2) : ℝ) := by
    refine mul_left_cancel₀ hp' ?_
    rw [e3322, mul_neg, ← Complex.ofReal_mul, mul_div_cancel₀ _ hp.ne']
    push_cast
    ring
  have v4322 : W 4 3 2 2 = (ahD / (3 * ahD - 2) : ℝ) := by
    refine mul_left_cancel₀ hp' ?_
    rw [e4322, ← Complex.ofReal_mul, mul_div_cancel₀ _ hp.ne']
    push_cast
    ring
  push_cast at v3422 v4422
  have hC : (ahC : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ahC]
    exact (Real.sqrt_pos.2 (div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (mul_pos (by linarith) hp))).ne'
  have hE : (ahE : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ahE]
    exact (Real.sqrt_pos.2 (div_pos (by nlinarith) (by linarith))).ne'
  have v3333 : W 3 3 3 3 = ((ahD + 2) / (3 * ahD - 2) : ℝ) := by
    have h := hW.sum_Y 3 3 3 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, map_ofNat, t3332, t3323, v3322] at h
    push_cast
    refine mul_right_cancel₀ hC ?_
    linear_combination h
  have v4344 : W 4 3 4 4 = -(ahD / (3 * ahD - 2) : ℝ) := by
    have h := hW.sum_Y 4 3 4 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, map_ofNat, t4342, t4324, v4322] at h
    push_cast
    refine mul_right_cancel₀ hE ?_
    linear_combination h
  have v6544 : W 6 5 4 4 = 1 := by
    have h := hW.sum_U 4 4 6 4 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [ahSquare, Fin.sum_univ_six, hW.eq_zero, map_ofNat, t6344, t4544,
      v4344] at h
    have h3 : 3 * (ahD : ℂ) - 2 ≠ 0 := by rwa [mul_comm]
    field_simp at h
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (show ahD ≠ 0 by linarith)) ?_
    linear_combination h
  exact ⟨v3322, v3422, v3333, v4322, v4422, v4344, v6544⟩

/-- A biunitary family whose values on `ahTree` are non-negative has the values `ahValues`. -/
theorem ah_eq_values (hW : ahSquare.IsBiunitary W)
    (hn : ∀ p ∈ ahTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    ∀ p ∈ ahValues, W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (p.2 : ℂ) := by
  obtain ⟨t2422, t3323, t3222, t3332, t5343, t5545, t4544, t4324, t2322, t2212, t1211, t1101,
    t0100, t0000, t1000, t1110, t2111, t2221, t4222, t4342, t6344, t7334, t7554, t8555⟩ :=
    ah_tree_values hW hn
  obtain ⟨v1100, v1111, v2211, v2222⟩ := ah_chain_values hW hn
  obtain ⟨v3322, v3422, v3333, v4322, v4422, v4344, v6544⟩ := ah_branch_values hW hn
  simp [ahValues,
    t2422, t3323, t3222, t3332, t5343, t5545, t4544, t4324, t2322, t2212, t1211, t1101,
    t0100, t0000, t1000, t1110, t2111, t2221, t4222, t4342, t6344, t7334, t7554, t8555,
    v1100, v1111, v2211, v2222, v3322, v3422, v3333, v4322, v4422, v4344, v6544]

/-- **The cells of the Asaeda–Haagerup pair are unique up to gauge.** -/
theorem ah_gaugeEq {W W' : Cells (Fin 9) (Fin 6) (Fin 6) (Fin 6)} (hW : ahSquare.IsBiunitary W)
    (hW' : ahSquare.IsBiunitary W') : GaugeEq W W' := by
  have key : ∀ {V : Cells (Fin 9) (Fin 6) (Fin 6) (Fin 6)}, ahSquare.IsBiunitary V →
      ∃ g, ∀ p ∈ ahValues, act g V p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (p.2 : ℂ) := by
    intro V hV
    obtain ⟨g, hg⟩ := exists_act_eq_norm V ahTree (by decide +kernel) (by decide +kernel)
    refine ⟨g, ah_eq_values (hV.act g) fun p hp => ?_⟩
    rw [hg p hp]
    simp
  obtain ⟨g, hg⟩ := key hW
  obtain ⟨g', hg'⟩ := key hW'
  have h : act g W = act g' W' := (hW.act g).ext_mem (hW'.act g') (ahValues.map Prod.fst)
    (by decide +kernel) (List.forall_mem_map.2 fun p hp => (hg p hp).trans (hg' p hp).symm)
  exact GaugeEq.trans ⟨g, h⟩ (GaugeEq.symm ⟨g', rfl⟩)

/-- The square of the Asaeda–Haagerup pair is rigid. -/
theorem ahGraded_rigid (W W' : Cells (Fin 9) (Fin 6) (Fin 6) (Fin 6))
    (hW : ahGraded.toSquare.IsBiunitary W) (hW' : ahGraded.toSquare.IsBiunitary W') :
    ∃ σ : ahGraded.Symmetry, GaugeEq (σ.comp W) W' :=
  ahGraded.exists_symmetry_gaugeEq (ah_gaugeEq hW hW')

/-- The square of the dual of the Asaeda–Haagerup pair. -/
abbrev ahDual : GradedSquare (Fin 6) (Fin 6) (Fin 6) (Fin 9) :=
  ahGraded.swap (by decide) (by decide)

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- λ-lattices with the graphs of the Asaeda–Haagerup pair are isomorphic. -/
theorem ahGraded_isomorphic (hd : L.modulus = L'.modulus)
    {f : ahGraded.topShape.V ≃ L.PrincipalVertex}
    {g : ahGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : ahGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : ahGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L ahGraded.topShape ahGraded.bottomShape ahGraded.sideShape f g)
    (h' : IsShapeMatching L' ahGraded.topShape ahGraded.bottomShape ahGraded.sideShape f' g') :
    L.Isomorphic L' :=
  ahGraded.isomorphic_of_isShapeMatching hd (by decide) ahGraded_rigid h h'

/-- λ-lattices with the graphs of the dual of the Asaeda–Haagerup pair are isomorphic. -/
theorem ahDual_isomorphic (hd : L.modulus = L'.modulus)
    {f : ahDual.topShape.V ≃ L.PrincipalVertex}
    {g : ahDual.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : ahDual.topShape.V ≃ L'.PrincipalVertex}
    {g' : ahDual.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L ahDual.topShape ahDual.bottomShape ahDual.sideShape f g)
    (h' : IsShapeMatching L' ahDual.topShape ahDual.bottomShape ahDual.sideShape f' g') :
    L.Isomorphic L' :=
  ahDual.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => ahGraded.rigid_swap ahGraded_rigid) h h'

end SmallIndexSubfactors

end
