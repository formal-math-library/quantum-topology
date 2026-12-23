import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GHJBlock
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The cells of the pair of graphs `3311`

Both rows and both vertical graphs of the square of `3311` are the same graph, with weights in
`D = 3 + √3`.  Its biunitary values have a free parameter.  Those whose corner at the branch
satisfies the equation of two turns are, up to gauge and the exchanges of the short branches,
among two.

## Main results

* `SmallIndexSubfactors.ghjGraded`: the square.
* `SmallIndexSubfactors.ghjTwoTurns_corner_act`: the equation is invariant under gauge.
* `SmallIndexSubfactors.ghj_gaugeEq_of_three`: of three such values two differ by a gauge and a
  symmetry.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

/-- The square of the norm of the graph `3311`. -/
def ghjD : ℝ := 3 + √3

/-- The equation of `ghjD`. -/
theorem ghjD_sq : ghjD ^ 2 = 6 * ghjD - 6 := by
  have h : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold ghjD
  linear_combination h

/-- The number `ghjD` is more than four. -/
theorem four_lt_ghjD : 4 < ghjD := by
  have h : (1 : ℝ) < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold ghjD
  linarith

/-- The edges of the graph `3311`. -/
def ghjAdj : Fin 6 → Fin 3 → Bool := fun x y =>
  (![[0], [0, 1], [1, 2], [1], [1], [2]] x : List (Fin 3)).contains y

/-- The square of the pair with depths and bases. -/
abbrev ghjGraded : GradedSquare (Fin 6) (Fin 3) (Fin 3) (Fin 6) where
  top := ghjAdj
  left := ghjAdj
  right y u := ghjAdj u y
  bottom z u := ghjAdj u z
  wX := ![1, ghjD - 1, ghjD - 1, ghjD - 2, ghjD - 2, 1]
  wY := fun y => √ghjD * ![1, ghjD - 2, 1] y
  wZ := fun z => √ghjD * ![1, ghjD - 2, 1] z
  wU := ![1, ghjD - 1, ghjD - 1, ghjD - 2, ghjD - 2, 1]
  dX := ![0, 2, 4, 4, 4, 6]
  dY := ![1, 3, 5]
  dZ := ![1, 3, 5]
  dU := ![0, 2, 4, 4, 4, 6]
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
    have := four_lt_ghjD
    fin_cases x <;> simp <;> linarith
  wY_pos y := by
    have := four_lt_ghjD
    fin_cases y <;> simp <;>
      first | linarith | exact mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)
  wZ_pos z := by
    have := four_lt_ghjD
    fin_cases z <;> simp <;>
      first | linarith | exact mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)
  wU_pos u := by
    have := four_lt_ghjD
    fin_cases u <;> simp <;> linarith

/-- The exchange of the short branches in the row `0`. -/
def ghjExchangeTop : ghjGraded.Symmetry where
  σX := Equiv.swap 3 4
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := Equiv.refl _
  top_eq := by decide
  left_eq := by decide
  right_eq _ _ := rfl
  bottom_eq _ _ := rfl
  dX_eq := by decide
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq _ := rfl
  wX_eq x := by fin_cases x <;> rfl
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq _ := rfl
  x₀_eq := by decide
  u₀_eq := rfl

/-- The exchange of the short branches in the row `1`. -/
def ghjExchangeBottom : ghjGraded.Symmetry where
  σX := Equiv.refl _
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := Equiv.swap 3 4
  top_eq _ _ := rfl
  left_eq _ _ := rfl
  right_eq := by decide
  bottom_eq := by decide
  dX_eq _ := rfl
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq := by decide
  wX_eq _ := rfl
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq u := by fin_cases u <;> rfl
  x₀_eq := rfl
  u₀_eq := by decide

/-- The exchange of the short branches in both rows. -/
def ghjExchangeBoth : ghjGraded.Symmetry where
  σX := Equiv.swap 3 4
  σY := Equiv.refl _
  σZ := Equiv.refl _
  σU := Equiv.swap 3 4
  top_eq := by decide
  left_eq := by decide
  right_eq := by decide
  bottom_eq := by decide
  dX_eq := by decide
  dY_eq _ := rfl
  dZ_eq _ := rfl
  dU_eq := by decide
  wX_eq x := by fin_cases x <;> rfl
  wY_eq _ := rfl
  wZ_eq _ := rfl
  wU_eq u := by fin_cases u <;> rfl
  x₀_eq := by decide
  u₀_eq := by decide

/-- The corner at the branch, freed from the phases of its first row and column. -/
def ghjCorner (W : Cells (Fin 6) (Fin 3) (Fin 3) (Fin 6)) (a b : Fin 3) : ℂ :=
  conj (W (![2, 3, 4] a) 1 1 1) * W (![2, 3, 4] a) (![2, 3, 4] b) 1 1 *
    conj (W 1 (![2, 3, 4] b) 1 1)

/-- The weights of the three branches. -/
def ghjBranchWeight : Fin 3 → ℂ := ![(ghjD - 1 : ℝ), (ghjD - 2 : ℝ), (ghjD - 2 : ℝ)]

/-- The equation of two turns through the corner is invariant under gauge. -/
theorem ghjTwoTurns_corner_act {W : Cells (Fin 6) (Fin 3) (Fin 3) (Fin 6)}
    (h : ghjTwoTurns ghjBranchWeight (ghjCorner W) = 0)
    (g : Edge (Fin 6) (Fin 3) (Fin 3) (Fin 6) → Circle) :
    ghjTwoTurns ghjBranchWeight (ghjCorner (act g W)) = 0 := by
  have hc : ghjCorner (act g W) =
      fun a b => conj (phase g 1 1 1 1 : ℂ) * ghjCorner W a b := by
    funext a b
    simp only [ghjCorner, act, phase, Circle.coe_mul, map_mul, ← Circle.coe_inv_eq_conj,
      Circle.coe_inv]
    field_simp
  rw [hc, ghjTwoTurns_smul, h, mul_zero]

/-- Fifteen cells, each with an edge that is on none of the later ones. -/
def ghjTree : List ((Fin 6 × Fin 6 × Fin 3 × Fin 3) × Edge (Fin 6) (Fin 3) (Fin 3) (Fin 6)) :=
  [((1, 3, 1, 1), .inl (.inr (1, 3))), ((1, 4, 1, 1), .inl (.inr (1, 4))),
    ((2, 5, 2, 2), .inl (.inr (2, 5))), ((2, 2, 1, 2), .inl (.inl (2, 2))),
    ((1, 2, 1, 1), .inl (.inr (1, 2))), ((1, 1, 0, 1), .inl (.inl (1, 1))),
    ((0, 1, 0, 0), .inl (.inr (0, 1))), ((0, 0, 0, 0), .inl (.inl (0, 0))),
    ((1, 0, 0, 0), .inl (.inr (0, 0))), ((1, 1, 1, 0), .inl (.inl (1, 0))),
    ((2, 1, 1, 1), .inr (.inl (2, 1))), ((2, 2, 2, 1), .inl (.inl (2, 1))),
    ((3, 1, 1, 1), .inl (.inl (3, 1))), ((4, 1, 1, 1), .inl (.inl (4, 1))),
    ((5, 2, 2, 2), .inl (.inl (5, 2)))]

/-- The cells of the square. -/
def ghjCells : List (Fin 6 × Fin 6 × Fin 3 × Fin 3) :=
  ghjTree.map Prod.fst ++ [(1, 1, 0, 0), (1, 1, 1, 1), (2, 2, 1, 1), (2, 2, 2, 2), (2, 3, 1, 1),
    (2, 4, 1, 1), (3, 2, 1, 1), (3, 3, 1, 1), (3, 4, 1, 1), (4, 2, 1, 1), (4, 3, 1, 1),
    (4, 4, 1, 1), (5, 5, 2, 2)]

/-- The absolute value off the diagonal in the blocks of size two. -/
def ghjA : ℝ := √(ghjD * (ghjD - 2)) / (ghjD - 1)

/-- The values on the cells when those on `ghjTree` are positive and the cells `(2, 3, 1, 1)` and
`(3, 2, 1, 1)` have the values `B` and `E`. -/
def ghjValues (B E : ℂ) : List ((Fin 6 × Fin 6 × Fin 3 × Fin 3) × ℂ) :=
  let p : ℂ := (ghjD - 1 : ℝ)
  let q : ℂ := (ghjD - 2 : ℝ)
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 0, 0, 0), 1), ((1, 1, 0, 1), (ghjA : ℂ)),
    ((1, 1, 1, 0), (ghjA : ℂ)), ((1, 2, 1, 1), 1), ((1, 3, 1, 1), 1), ((1, 4, 1, 1), 1),
    ((2, 1, 1, 1), 1), ((3, 1, 1, 1), 1), ((4, 1, 1, 1), 1), ((2, 2, 1, 2), (ghjA : ℂ)),
    ((2, 2, 2, 1), (ghjA : ℂ)), ((2, 5, 2, 2), 1), ((5, 2, 2, 2), 1),
    ((1, 1, 0, 0), -(1 / p)), ((1, 1, 1, 1), 1 / p), ((2, 2, 1, 1), -(1 / p)),
    ((2, 2, 2, 2), 1 / p), ((5, 5, 2, 2), -1),
    ((2, 3, 1, 1), B), ((2, 4, 1, 1), -B), ((3, 2, 1, 1), E), ((4, 2, 1, 1), -E),
    ((3, 3, 1, 1), (-1 - p * E - p * B + E * B) / (2 * q)),
    ((3, 4, 1, 1), (-1 - p * E + p * B - E * B) / (2 * q)),
    ((4, 3, 1, 1), (-1 + p * E - p * B - E * B) / (2 * q)),
    ((4, 4, 1, 1), (-1 + p * E + p * B + E * B) / (2 * q))]

variable {W : Cells (Fin 6) (Fin 3) (Fin 3) (Fin 6)}

/-- The absolute values off the diagonal of the blocks of size two. -/
private theorem ghj_norms (hW : ghjGraded.toSquare.IsBiunitary W) :
    ‖W 1 1 0 1‖ = ghjA ∧ ‖W 1 1 1 0‖ = ghjA ∧ ‖W 2 2 1 2‖ = ghjA ∧ ‖W 2 2 2 1‖ = ghjA ∧
    ‖W 2 2 1 1‖ = 1 / (ghjD - 1) := by
  have h4 := four_lt_ghjD
  have hs : √ghjD * √ghjD = ghjD := Real.mul_self_sqrt (by linarith)
  have p1 : 0 < ghjD - 1 := by linarith
  have p2 : 0 < ghjD - 2 := by linarith
  have p0 : 0 < ghjD := by linarith
  have hA : 0 ≤ ghjA := by unfold ghjA; positivity
  have hA2 : ghjA ^ 2 = ghjD * (ghjD - 2) / (ghjD - 1) ^ 2 := by
    rw [ghjA, div_pow, Real.sq_sqrt (by positivity)]
  have a1101 : ‖W 1 1 0 1‖ = ghjA := by
    have h := hW.sum_norm_sq_X 0 1 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (ghjD - 2) * hs
  have a1110 : ‖W 1 1 1 0‖ = ghjA := by
    have h := hW.sum_norm_sq_X 1 0 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (ghjD - 2) * hs
  have a2212 : ‖W 2 2 1 2‖ = ghjA := by
    have h := hW.sum_norm_sq_X 1 2 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (ghjD - 2) * hs
  have a2221 : ‖W 2 2 2 1‖ = ghjA := by
    have h := hW.sum_norm_sq_X 2 1 2 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (ghjD - 2) * hs
  refine ⟨a1101, a1110, a2212, a2221, norm_eq_of_sq_eq (by positivity) ?_⟩
  have h := hW.sum_norm_sq_Y 2 2 1 (by decide) (by decide)
  simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, a2212, hA2] at h
  field_simp at h ⊢
  linear_combination h

/-- The values on `ghjTree`. -/
private theorem ghj_tree_values (hW : ghjGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ ghjTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 1 3 1 1 = 1 ∧ W 1 4 1 1 = 1 ∧ W 2 5 2 2 = 1 ∧ W 2 2 1 2 = ghjA ∧ W 1 2 1 1 = 1 ∧
    W 1 1 0 1 = ghjA ∧ W 0 1 0 0 = 1 ∧ W 0 0 0 0 = 1 ∧ W 1 0 0 0 = 1 ∧ W 1 1 1 0 = ghjA ∧
    W 2 1 1 1 = 1 ∧ W 2 2 2 1 = ghjA ∧ W 3 1 1 1 = 1 ∧ W 4 1 1 1 = 1 ∧ W 5 2 2 2 = 1 := by
  obtain ⟨a1101, a1110, a2212, a2221, -⟩ := ghj_norms hW
  have n1 : ∀ {x u z y}, ghjGraded.left x z = true → ghjGraded.bottom z u = true →
      (∀ y', ghjGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a1311 : ‖W 1 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1411 : ‖W 1 4 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2522 : ‖W 2 5 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1211 : ‖W 1 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1000 : ‖W 1 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2111 : ‖W 2 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3111 : ‖W 3 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4111 : ‖W 4 1 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5222 : ‖W 5 2 2 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [ghjTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, a1311, a1411, a2522, a2212, a1211, a1101, a0100, a0000, a1000, a1110, a2111, a2221,
    a3111, a4111, a5222, Complex.ofReal_one] at hn
  exact hn

/-- The relations of the corner. -/
private theorem ghj_corner_relations (hW : ghjGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ ghjTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hf : ghjTwoTurns ghjBranchWeight (ghjCorner W) = 0) :
    let p : ℝ := ghjD - 1
    let q : ℝ := ghjD - 2
    W 1 1 0 0 = -(1 / (p : ℂ)) ∧ W 1 1 1 1 = 1 / (p : ℂ) ∧
    (p : ℂ) * W 2 2 1 1 = -1 ∧ W 2 4 1 1 = -W 2 3 1 1 ∧ W 4 2 1 1 = -W 3 2 1 1 ∧
    2 * (q : ℂ) * W 3 3 1 1 =
      -1 - p * W 3 2 1 1 - p * W 2 3 1 1 + W 3 2 1 1 * W 2 3 1 1 ∧
    2 * (q : ℂ) * W 3 4 1 1 =
      -1 - p * W 3 2 1 1 + p * W 2 3 1 1 - W 3 2 1 1 * W 2 3 1 1 ∧
    2 * (q : ℂ) * W 4 3 1 1 =
      -1 + p * W 3 2 1 1 - p * W 2 3 1 1 - W 3 2 1 1 * W 2 3 1 1 ∧
    2 * (q : ℂ) * W 4 4 1 1 =
      -1 + p * W 3 2 1 1 + p * W 2 3 1 1 + W 3 2 1 1 * W 2 3 1 1 ∧
    ((W 2 3 1 1 ^ 2 = 1 ∧ W 3 2 1 1 ^ 2 = -1) ∨ (W 2 3 1 1 ^ 2 = -1 ∧ W 3 2 1 1 ^ 2 = 1)) := by
  obtain ⟨t1311, t1411, -, -, t1211, t1101, t0100, t0000, t1000, t1110, t2111, -, t3111, t4111,
    -⟩ := ghj_tree_values hW hn
  obtain ⟨-, -, -, -, a2211⟩ := ghj_norms hW
  have h4 := four_lt_ghjD
  have h1 : (ghjD : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith
  have hA : (ghjA : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ghjA]
    exact div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne' (by linarith)
  have v1100 : W 1 1 0 0 = -(1 / ((ghjD : ℂ) - 1)) := by
    have h := hW.sum_U 0 0 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t0000, t1000, t0100] at h
    field_simp
    linear_combination h
  have v1111 : W 1 1 1 1 = 1 / ((ghjD : ℂ) - 1) := by
    have h := hW.sum_Y 1 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, t1110, t1101, v1100] at h
    refine mul_right_cancel₀ hA ?_
    linear_combination h
  have hp : ((ghjD : ℂ) - 1) * (1 / ((ghjD : ℂ) - 1)) = 1 := by field_simp
  have n1 : ∀ {x u z y}, ghjGraded.left x z = true → ghjGraded.bottom z u = true →
      (∀ y', ghjGraded.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have hA' : ‖((ghjD - 1 : ℝ) : ℂ) * W 2 2 1 1‖ = 1 := by
    rw [norm_mul, a2211, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      mul_one_div, div_self (by linarith)]
  have key := ghj_block (p := ghjD - 1) (q := ghjD - 2) (A := W 2 2 1 1) (B := W 2 3 1 1)
    (C := W 2 4 1 1) (E := W 3 2 1 1) (F := W 3 3 1 1) (G := W 3 4 1 1) (H := W 4 2 1 1)
    (I := W 4 3 1 1) (J := W 4 4 1 1) (by linarith) (by ring)
    (by linear_combination -ghjD_sq) hA'
    (n1 (by decide) (by decide) (by decide)) (n1 (by decide) (by decide) (by decide))
    (n1 (by decide) (by decide) (by decide)) (n1 (by decide) (by decide) (by decide))
    (n1 (by decide) (by decide) (by decide)) (n1 (by decide) (by decide) (by decide))
    (n1 (by decide) (by decide) (by decide))
    (by
      have h := hW.sum_U 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t1311, t1411, t2111,
        v1111] at h
      field_simp at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_U 1 1 3 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t1311, t1411, t3111,
        v1111] at h
      field_simp at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_U 1 1 4 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t1311, t1411, t4111,
        v1111] at h
      field_simp at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_X 1 1 2 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1211, t2111, t3111, t4111,
        v1111] at h
      field_simp at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_X 1 1 3 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1311, t2111, t3111, t4111,
        v1111] at h
      field_simp at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_X 1 1 4 1 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t1411, t2111, t3111, t4111,
        v1111] at h
      field_simp at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_U 1 1 2 3 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t2111, t3111] at h
      push_cast
      linear_combination h)
    (by
      have h := hW.sum_U 1 1 2 4 (by decide) (by decide) (by decide) (by decide)
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t2111, t4111] at h
      push_cast
      linear_combination h)
    (by
      have hc : ghjCorner W = ![![W 2 2 1 1, W 2 3 1 1, W 2 4 1 1],
          ![W 3 2 1 1, W 3 3 1 1, W 3 4 1 1], ![W 4 2 1 1, W 4 3 1 1, W 4 4 1 1]] := by
        funext a b
        fin_cases a <;> fin_cases b <;>
          simp [ghjCorner, t1211, t1311, t1411, t2111, t3111, t4111]
      rwa [hc] at hf)
  intro p q
  exact ⟨by simp [p, v1100], by simp [p, v1111], key⟩

/-- Values with positive values on `ghjTree` that satisfy the equation have the values
`ghjValues B E`, the phases `B`, `E` one of them real and the other imaginary. -/
theorem ghj_eq_values (hW : ghjGraded.toSquare.IsBiunitary W)
    (hn : ∀ p ∈ ghjTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ))
    (hf : ghjTwoTurns ghjBranchWeight (ghjCorner W) = 0) :
    (∀ p ∈ ghjValues (W 2 3 1 1) (W 3 2 1 1), W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ((W 2 3 1 1 ^ 2 = 1 ∧ W 3 2 1 1 ^ 2 = -1) ∨
        (W 2 3 1 1 ^ 2 = -1 ∧ W 3 2 1 1 ^ 2 = 1)) := by
  obtain ⟨t1311, t1411, t2522, t2212, t1211, t1101, t0100, t0000, t1000, t1110, t2111, t2221,
    t3111, t4111, t5222⟩ := ghj_tree_values hW hn
  obtain ⟨v1100, v1111, hpA, v2411, v4211, eF, eG, eI, eJ, hcases⟩ :=
    ghj_corner_relations hW hn hf
  refine ⟨?_, hcases⟩
  have h4 := four_lt_ghjD
  have hp : ((ghjD - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hq : 2 * ((ghjD - 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (by linarith))
  have hA : (ghjA : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ghjA]
    exact div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne' (by linarith)
  have v2211 : W 2 2 1 1 = -(1 / ((ghjD - 1 : ℝ) : ℂ)) := by
    field_simp
    linear_combination hpA
  have v2222 : W 2 2 2 2 = 1 / ((ghjD - 1 : ℝ) : ℂ) := by
    have h := hW.sum_Y 2 2 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_three, hW.eq_zero, t2221, t2212, v2211] at h
    refine mul_right_cancel₀ hA ?_
    push_cast
    linear_combination h
  have v5522 : W 5 5 2 2 = -1 := by
    have h := hW.sum_U 2 2 5 2 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero, t5222, t2522, v2222] at h
    field_simp at h
    push_cast at hp
    rw [div_self hp] at h
    linear_combination h
  simp only [ghjValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨t0000, t0100, t1000, t1101, t1110, t1211, t1311, t1411, t2111, t3111, t4111, t2212,
    t2221, t2522, t5222, v1100, v1111, v2211, v2222, v5522, trivial, v2411, trivial, v4211,
    (eq_div_iff hq).2 (by linear_combination eF), (eq_div_iff hq).2 (by linear_combination eG),
    (eq_div_iff hq).2 (by linear_combination eI), (eq_div_iff hq).2 (by linear_combination eJ)⟩

/-- A gauge brings values that satisfy the equation to the normal form. -/
theorem ghj_exists_normal (hW : ghjGraded.toSquare.IsBiunitary W)
    (hf : ghjTwoTurns ghjBranchWeight (ghjCorner W) = 0) :
    ∃ N, GaugeEq W N ∧ ghjGraded.toSquare.IsBiunitary N ∧
      (∀ p ∈ ghjValues (N 2 3 1 1) (N 3 2 1 1), N p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ((N 2 3 1 1 ^ 2 = 1 ∧ N 3 2 1 1 ^ 2 = -1) ∨
        (N 2 3 1 1 ^ 2 = -1 ∧ N 3 2 1 1 ^ 2 = 1)) := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W ghjTree (by decide +kernel) (by decide +kernel)
  refine ⟨act g W, ⟨g, rfl⟩, hW.act g,
    ghj_eq_values (hW.act g) (fun p hp => ?_) (ghjTwoTurns_corner_act hf g)⟩
  rw [hg p hp]
  simp

/-- Normal forms with the same squares of the phases differ by an exchange of the short
branches. -/
theorem ghj_exists_symmetry {N N' : Cells (Fin 6) (Fin 3) (Fin 3) (Fin 6)}
    (hN : ghjGraded.toSquare.IsBiunitary N) (hN' : ghjGraded.toSquare.IsBiunitary N')
    (hv : ∀ p ∈ ghjValues (N 2 3 1 1) (N 3 2 1 1), N p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2)
    (hv' : ∀ p ∈ ghjValues (N' 2 3 1 1) (N' 3 2 1 1),
      N' p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2)
    (hB : N 2 3 1 1 ^ 2 = N' 2 3 1 1 ^ 2) (hE : N 3 2 1 1 ^ 2 = N' 3 2 1 1 ^ 2) :
    ∃ σ : ghjGraded.Symmetry, σ.comp N = N' := by
  simp only [ghjValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hv hv'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hB.symm with h | h <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hE.symm with h' | h' <;>
    [use GradedSquare.Symmetry.refl ghjGraded; use ghjExchangeTop; use ghjExchangeBottom;
      use ghjExchangeBoth] <;>
    refine GradedSquare.Symmetry.comp_eq_of_mem _ hN hN' ghjCells (by decide +kernel) ?_ <;>
    simp [ghjCells, ghjTree, GradedSquare.Symmetry.comp, GradedSquare.Symmetry.refl,
      ghjExchangeTop, ghjExchangeBottom, ghjExchangeBoth, Equiv.swap_apply_def, hv, hv', h, h'] <;>
    ring_nf <;> simp

/-- **Of three families of values that satisfy the equation two differ by a gauge and a
symmetry.** -/
theorem ghj_gaugeEq_of_three (V : Fin 3 → Cells (Fin 6) (Fin 3) (Fin 3) (Fin 6))
    (hV : ∀ i, ghjGraded.toSquare.IsBiunitary (V i))
    (hf : ∀ i, ghjTwoTurns ghjBranchWeight (ghjCorner (V i)) = 0) :
    ∃ i j, i ≠ j ∧ ∃ σ : ghjGraded.Symmetry, GaugeEq (σ.comp (V i)) (V j) := by
  classical
  choose N hN using fun i => ghj_exists_normal (hV i) (hf i)
  obtain ⟨i, j, hij, hd⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => decide (N i 2 3 1 1 ^ 2 = 1)) (by simp)
  have hi := (hN i).2.2.2
  have hj := (hN j).2.2.2
  obtain ⟨hB, hE⟩ : N i 2 3 1 1 ^ 2 = N j 2 3 1 1 ^ 2 ∧ N i 3 2 1 1 ^ 2 = N j 3 2 1 1 ^ 2 := by
    rcases hi with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj with ⟨c, d⟩ | ⟨c, d⟩ <;>
      first | exact ⟨a.trans c.symm, b.trans d.symm⟩ | norm_num [a, c] at hd
  obtain ⟨σ, hσ⟩ := ghj_exists_symmetry (hN i).2.1 (hN j).2.1 (hN i).2.2.1 (hN j).2.2.1 hB hE
  exact ⟨i, j, hij, σ, σ.gaugeEq_comp_of_normal (hN i).1 (hN j).1 hσ⟩

end SmallIndexSubfactors

end
