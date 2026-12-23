import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Rigidity
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSwap
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SquareSymmetry

/-!
# The pair of graphs of the Haagerup subfactor determines the lattice

The square of the two Haagerup graphs has weights in `D = (5 + √13) / 2`.  A gauge makes fifteen
values positive, and the unitarity relations give the others as functions of the value `α` of one
cell, of fixed real part and absolute value.  The two possible values of `α` are exchanged by the
symmetry of the square, so the square and the exchanged square are rigid.

## Main results

* `SmallIndexSubfactors.haagerupGraded_rigid`.
* `SmallIndexSubfactors.haagerupGraded_isomorphic`, `SmallIndexSubfactors.haagerupDual_isomorphic`.
-/

open scoped ComplexConjugate

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice

/-- The square of the norm of the Haagerup graphs. -/
def haagerupD : ℝ := (5 + √13) / 2

/-- The number `haagerupD` is more than four. -/
theorem four_lt_haagerupD : 4 < haagerupD := by
  have h : (3 : ℝ) < √13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold haagerupD
  linarith

/-- The edges of the graph of the row `0`. -/
def haagerupTop : Fin 6 → Fin 4 → Bool := fun x y =>
  (![[0], [2], [3], [0, 1], [1, 2], [1, 3]] x : List (Fin 4)).contains y

/-- The twisted edges from the even vertices of the row `0`. -/
def haagerupLeft : Fin 6 → Fin 4 → Bool := fun x z =>
  (![[0], [3], [2], [0, 1], [1, 2], [1, 3]] x : List (Fin 4)).contains z

/-- The edges of the graph of the row `1`. -/
def haagerupRes : Fin 4 → Fin 4 → Bool := fun y u =>
  (![[0], [0, 1], [1, 2, 3], [1]] u : List (Fin 4)).contains y

/-- The square of four graphs of the Haagerup pair. -/
def haagerupSquare : Square (Fin 6) (Fin 4) (Fin 4) (Fin 4) where
  top := haagerupTop
  left := haagerupLeft
  right := haagerupRes
  bottom := haagerupRes
  wX := ![1, 1, 1, haagerupD - 1, haagerupD - 1, haagerupD - 1]
  wY := fun y => √haagerupD * ![1, haagerupD - 2, 1, 1] y
  wZ := fun z => √haagerupD * ![1, haagerupD - 2, 1, 1] z
  wU := ![1, haagerupD - 1, haagerupD, haagerupD - 2]

/-- The square of the Haagerup pair with depths and bases. -/
abbrev haagerupGraded : GradedSquare (Fin 6) (Fin 4) (Fin 4) (Fin 4) where
  toSquare := haagerupSquare
  dX := ![0, 6, 6, 2, 4, 4]
  dY := ![1, 3, 5, 5]
  dZ := ![1, 3, 5, 5]
  dU := ![0, 2, 4, 4]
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
    have := four_lt_haagerupD
    fin_cases x <;> simp [haagerupSquare] <;> linarith
  wY_pos y := by
    have := four_lt_haagerupD
    fin_cases y <;> simp [haagerupSquare] <;>
      first | linarith | exact mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)
  wZ_pos z := by
    have := four_lt_haagerupD
    fin_cases z <;> simp [haagerupSquare] <;>
      first | linarith | exact mul_pos (Real.sqrt_pos.2 (by linarith)) (by linarith)
  wU_pos u := by
    have := four_lt_haagerupD
    fin_cases u <;> simp [haagerupSquare] <;> linarith

/-- The exchange of the two long branches as a symmetry of the square. -/
def haagerupExchange : haagerupGraded.Symmetry where
  σX := Equiv.swap 1 2 * Equiv.swap 4 5
  σY := Equiv.swap 2 3
  σZ := Equiv.swap 2 3
  σU := Equiv.refl _
  top_eq := by decide
  left_eq := by decide
  right_eq := by decide
  bottom_eq := by decide
  dX_eq := by decide
  dY_eq := by decide
  dZ_eq := by decide
  dU_eq _ := rfl
  wX_eq x := by fin_cases x <;> rfl
  wY_eq y := by fin_cases y <;> rfl
  wZ_eq z := by fin_cases z <;> rfl
  wU_eq _ := rfl
  x₀_eq := by decide
  u₀_eq := rfl

/-- Fifteen cells, each with an edge that is on none of the later ones. -/
def haagerupTree : List ((Fin 6 × Fin 4 × Fin 4 × Fin 4) × Edge (Fin 6) (Fin 4) (Fin 4) (Fin 4)) :=
  [((3, 1, 0, 1), .inr (.inr (1, 1))), ((0, 1, 0, 0), .inl (.inr (0, 1))),
    ((0, 0, 0, 0), .inl (.inl (0, 0))), ((3, 0, 0, 0), .inl (.inr (0, 0))),
    ((3, 1, 1, 0), .inl (.inl (3, 0))), ((1, 2, 3, 2), .inl (.inl (1, 2))),
    ((2, 2, 2, 3), .inl (.inl (2, 3))), ((4, 2, 1, 2), .inl (.inl (4, 2))),
    ((4, 3, 1, 1), .inr (.inl (4, 1))), ((4, 2, 2, 1), .inl (.inl (4, 1))),
    ((5, 2, 1, 3), .inl (.inl (5, 3))), ((3, 2, 1, 1), .inl (.inr (1, 2))),
    ((3, 3, 1, 1), .inl (.inl (3, 1))), ((5, 3, 1, 1), .inl (.inr (1, 3))),
    ((5, 2, 3, 1), .inl (.inl (5, 1)))]

/-- The absolute value in the block of size two at the depth `2`. -/
def haagerupA : ℝ := √(haagerupD * (haagerupD - 2)) / (haagerupD - 1)

/-- The absolute value in the blocks of size two at the depth `4`. -/
def haagerupN : ℝ := √((haagerupD - 2) / (haagerupD - 1))

/-- The values on the cells when the values on `haagerupTree` are positive and the cell
`(4, 2, 1, 1)` has the value `α`. -/
def haagerupValues (α : ℂ) : List ((Fin 6 × Fin 4 × Fin 4 × Fin 4) × ℂ) :=
  [((0, 0, 0, 0), 1), ((0, 1, 0, 0), 1), ((1, 2, 3, 2), 1), ((2, 2, 2, 3), 1), ((3, 0, 0, 0), 1),
    ((3, 1, 0, 0), -1 / ((haagerupD : ℂ) - 1)), ((3, 1, 0, 1), (haagerupA : ℂ)),
    ((3, 1, 1, 0), (haagerupA : ℂ)), ((3, 1, 1, 1), 1 / ((haagerupD : ℂ) - 1)),
    ((3, 2, 1, 1), 1), ((3, 3, 1, 1), 1),
    ((4, 1, 1, 1), -((haagerupD : ℂ) * α + ((haagerupD : ℂ) - 2))), ((4, 2, 1, 1), α),
    ((4, 2, 1, 2), (haagerupN : ℂ)), ((4, 2, 2, 1), (haagerupN : ℂ)), ((4, 2, 2, 2), -conj α),
    ((4, 3, 1, 1), 1),
    ((5, 1, 1, 1), -((haagerupD : ℂ) * conj α + ((haagerupD : ℂ) - 2))),
    ((5, 2, 1, 1), conj α), ((5, 2, 1, 3), (haagerupN : ℂ)), ((5, 2, 3, 1), (haagerupN : ℂ)),
    ((5, 2, 3, 3), -α), ((5, 3, 1, 1), 1)]

variable {W : Cells (Fin 6) (Fin 4) (Fin 4) (Fin 4)}

/-- The absolute values off the diagonal of the blocks of size two, and of `(4, 2, 1, 1)` and
`(5, 2, 1, 1)`. -/
private theorem haagerup_norms (hW : haagerupSquare.IsBiunitary W) :
    ‖W 3 1 0 1‖ = haagerupA ∧ ‖W 3 1 1 0‖ = haagerupA ∧ ‖W 4 2 1 2‖ = haagerupN ∧
    ‖W 4 2 2 1‖ = haagerupN ∧ ‖W 5 2 1 3‖ = haagerupN ∧ ‖W 5 2 3 1‖ = haagerupN ∧
    ‖W 4 2 1 1‖ ^ 2 = 1 / (haagerupD - 1) ∧ ‖W 5 2 1 1‖ ^ 2 = 1 / (haagerupD - 1) := by
  have h4 := four_lt_haagerupD
  have hs : √haagerupD * √haagerupD = haagerupD := Real.mul_self_sqrt (by linarith)
  have hA : 0 ≤ haagerupA := by
    unfold haagerupA
    have : 0 < haagerupD - 1 := by linarith
    positivity
  have hN : 0 ≤ haagerupN := Real.sqrt_nonneg _
  have hA2 : haagerupA ^ 2 = haagerupD * (haagerupD - 2) / (haagerupD - 1) ^ 2 := by
    rw [haagerupA, div_pow, Real.sq_sqrt (by nlinarith)]
  have hN2 : haagerupN ^ 2 = (haagerupD - 2) / (haagerupD - 1) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have h1 : haagerupD - 1 ≠ 0 := by linarith
  have h0 : haagerupD ≠ 0 := by linarith
  have a3101 : ‖W 3 1 0 1‖ = haagerupA := by
    have h := hW.sum_norm_sq_X 0 1 1 (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (haagerupD - 2) * hs
  have a3110 : ‖W 3 1 1 0‖ = haagerupA := by
    have h := hW.sum_norm_sq_X 1 0 1 (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hA ?_
    rw [hA2]
    field_simp at h ⊢
    linear_combination h + (haagerupD - 2) * hs
  have a4212 : ‖W 4 2 1 2‖ = haagerupN := by
    have h := hW.sum_norm_sq_X 1 2 2 (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hN ?_
    rw [hN2]
    field_simp at h ⊢
    refine mul_left_cancel₀ h0 ?_
    linear_combination h + (haagerupD - 2) * hs
  have a4221 : ‖W 4 2 2 1‖ = haagerupN := by
    have h := hW.sum_norm_sq_X 2 1 2 (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hN ?_
    rw [hN2]
    field_simp at h ⊢
    refine mul_left_cancel₀ h0 ?_
    linear_combination h + (haagerupD - 2) * hs
  have a5213 : ‖W 5 2 1 3‖ = haagerupN := by
    have h := hW.sum_norm_sq_X 1 3 2 (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hN ?_
    rw [hN2]
    field_simp at h ⊢
    refine mul_left_cancel₀ h0 ?_
    linear_combination h + (haagerupD - 2) * hs
  have a5231 : ‖W 5 2 3 1‖ = haagerupN := by
    have h := hW.sum_norm_sq_X 3 1 2 (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_six, hW.eq_zero] at h
    refine norm_eq_of_sq_eq hN ?_
    rw [hN2]
    field_simp at h ⊢
    refine mul_left_cancel₀ h0 ?_
    linear_combination h + (haagerupD - 2) * hs
  have a4211 : ‖W 4 2 1 1‖ ^ 2 = 1 / (haagerupD - 1) := by
    have h := hW.sum_norm_sq_Y 4 2 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a4212, hN2] at h
    field_simp at h ⊢
    linear_combination h
  have a5211 : ‖W 5 2 1 1‖ ^ 2 = 1 / (haagerupD - 1) := by
    have h := hW.sum_norm_sq_Y 5 2 1 (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, a5213, hN2] at h
    field_simp at h ⊢
    linear_combination h
  exact ⟨a3101, a3110, a4212, a4221, a5213, a5231, a4211, a5211⟩

/-- The values on `haagerupTree`. -/
private theorem haagerup_tree_values (hW : haagerupSquare.IsBiunitary W)
    (hn : ∀ p ∈ haagerupTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 3 1 0 1 = haagerupA ∧ W 0 1 0 0 = 1 ∧ W 0 0 0 0 = 1 ∧ W 3 0 0 0 = 1 ∧
    W 3 1 1 0 = haagerupA ∧ W 1 2 3 2 = 1 ∧ W 2 2 2 3 = 1 ∧ W 4 2 1 2 = haagerupN ∧
    W 4 3 1 1 = 1 ∧ W 4 2 2 1 = haagerupN ∧ W 5 2 1 3 = haagerupN ∧ W 3 2 1 1 = 1 ∧
    W 3 3 1 1 = 1 ∧ W 5 3 1 1 = 1 ∧ W 5 2 3 1 = haagerupN := by
  obtain ⟨a3101, a3110, a4212, a4221, a5213, a5231, -, -⟩ := haagerup_norms hW
  have n1 : ∀ {x u z y}, haagerupSquare.left x z = true → haagerupSquare.bottom z u = true →
      (∀ y', haagerupSquare.IsCell x u z y' → y' = y) → ‖W x u z y‖ = 1 := hW.norm_eq_one
  have a0100 : ‖W 0 1 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a0000 : ‖W 0 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3000 : ‖W 3 0 0 0‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a1232 : ‖W 1 2 3 2‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a2223 : ‖W 2 2 2 3‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a4311 : ‖W 4 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3211 : ‖W 3 2 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a3311 : ‖W 3 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  have a5311 : ‖W 5 3 1 1‖ = 1 := n1 (by decide) (by decide) (by decide)
  simp only [haagerupTree, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, a3101, a3110, a4212, a4221, a5213, a5231, a0100, a0000, a3000, a1232,
    a2223, a4311, a3211, a3311, a5311, Complex.ofReal_one] at hn
  exact hn

/-- The cell `(4, 1, 1, 1)` and the cell `(5, 1, 1, 1)` in terms of the cells next to them, and
the two cells that close the blocks of size two. -/
private theorem haagerup_block_values (hW : haagerupSquare.IsBiunitary W)
    (hn : ∀ p ∈ haagerupTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    W 3 1 0 0 = -1 / ((haagerupD : ℂ) - 1) ∧ W 3 1 1 1 = 1 / ((haagerupD : ℂ) - 1) ∧
    W 4 1 1 1 = -((haagerupD : ℂ) * W 4 2 1 1 + ((haagerupD : ℂ) - 2)) ∧
    W 5 1 1 1 = -((haagerupD : ℂ) * W 5 2 1 1 + ((haagerupD : ℂ) - 2)) ∧
    W 4 2 2 2 = -conj (W 4 2 1 1) ∧ W 5 2 3 3 = -conj (W 5 2 1 1) := by
  obtain ⟨t3101, t0100, t0000, t3000, t3110, -, -, t4212, t4311, t4221, t5213, t3211, t3311,
    t5311, t5231⟩ := haagerup_tree_values hW hn
  have h4 := four_lt_haagerupD
  have h1 : (haagerupD : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    linarith
  have hA : (haagerupA : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, haagerupA]
    exact div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne' (by linarith)
  have hN : (haagerupN : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, haagerupN]
    exact (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'
  have t3100 : W 3 1 0 0 = -1 / ((haagerupD : ℂ) - 1) := by
    have h := hW.sum_U 0 0 3 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_four, hW.eq_zero, t0000, t3000,
      t0100] at h
    rw [eq_div_iff h1]
    linear_combination h
  have t3111 : W 3 1 1 1 = 1 / ((haagerupD : ℂ) - 1) := by
    have h := hW.sum_Y 3 1 1 0 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t3110, t3101, t3100] at h
    refine mul_right_cancel₀ hA ?_
    linear_combination h
  have t4111 : W 4 1 1 1 = -((haagerupD : ℂ) * W 4 2 1 1 + ((haagerupD : ℂ) - 2)) := by
    have h := hW.sum_U 1 1 4 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_four, hW.eq_zero, t3111, t3211, t3311,
      t4311] at h
    field_simp at h
    linear_combination h
  have t5111 : W 5 1 1 1 = -((haagerupD : ℂ) * W 5 2 1 1 + ((haagerupD : ℂ) - 2)) := by
    have h := hW.sum_U 1 1 5 3 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_four, hW.eq_zero, t3111, t3211, t3311,
      t5311] at h
    field_simp at h
    linear_combination h
  have t4222 : W 4 2 2 2 = -conj (W 4 2 1 1) := by
    have h := hW.sum_Y 4 2 2 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t4221, t4212] at h
    refine mul_right_cancel₀ hN ?_
    linear_combination h
  have t5233 : W 5 2 3 3 = -conj (W 5 2 1 1) := by
    have h := hW.sum_Y 5 2 3 1 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [Fin.sum_univ_four, hW.eq_zero, t5231, t5213] at h
    refine mul_right_cancel₀ hN ?_
    linear_combination h
  exact ⟨t3100, t3111, t4111, t5111, t4222, t5233⟩

/-- A number with the absolute values forced on the cell `(4, 2, 1, 1)` has a fixed real part and
a fixed square of the imaginary part. -/
private theorem haagerup_re_im {a b : ℂ} (ha : ‖a‖ ^ 2 = 1 / (haagerupD - 1))
    (hb : ‖b‖ ^ 2 = 1 / (haagerupD - 1))
    (ha' : ‖(haagerupD : ℂ) * a + ((haagerupD : ℂ) - 2)‖ = 1)
    (hb' : ‖(haagerupD : ℂ) * b + ((haagerupD : ℂ) - 2)‖ = 1) : b = a ∨ b = conj a := by
  have h4 := four_lt_haagerupD
  have hsq : ∀ c : ℂ, ‖(haagerupD : ℂ) * c + ((haagerupD : ℂ) - 2)‖ = 1 →
      (haagerupD * c.re + (haagerupD - 2)) ^ 2 + (haagerupD * c.im) ^ 2 = 1 := by
    intro c hc
    have h : ‖(haagerupD : ℂ) * c + ((haagerupD : ℂ) - 2)‖ ^ 2 = 1 := by rw [hc, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simp at h
    linear_combination h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at ha hb
  have hre : b.re = a.re := by
    have : 2 * haagerupD * (haagerupD - 2) * (b.re - a.re) = 0 := by
      linear_combination hsq b hb' - hsq a ha' - haagerupD ^ 2 * (hb - ha)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (mul_ne_zero (by linarith) (by linarith))
    · linarith
  have him : (b.im - a.im) * (b.im + a.im) = 0 := by
    rw [hre] at hb
    linear_combination hb - ha
  rcases mul_eq_zero.1 him with h | h
  · exact .inl (Complex.ext hre (by linarith))
  · exact .inr (Complex.ext (by simpa using hre) (by simp; linarith))

/-- A biunitary family whose values on `haagerupTree` are non-negative has the values
`haagerupValues α`, `α` its value at `(4, 2, 1, 1)`, and `α` and the value at `(5, 2, 1, 1)` are
conjugate. -/
theorem haagerup_eq_values (hW : haagerupSquare.IsBiunitary W)
    (hn : ∀ p ∈ haagerupTree,
      W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = (‖W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2‖ : ℂ)) :
    (∀ p ∈ haagerupValues (W 4 2 1 1), W p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ‖W 4 2 1 1‖ ^ 2 = 1 / (haagerupD - 1) ∧
      ‖(haagerupD : ℂ) * W 4 2 1 1 + ((haagerupD : ℂ) - 2)‖ = 1 := by
  obtain ⟨t3101, t0100, t0000, t3000, t3110, t1232, t2223, t4212, t4311, t4221, t5213, t3211,
    t3311, t5311, t5231⟩ := haagerup_tree_values hW hn
  obtain ⟨t3100, t3111, t4111, t5111, t4222, t5233⟩ := haagerup_block_values hW hn
  obtain ⟨-, -, -, -, -, -, a4211, a5211⟩ := haagerup_norms hW
  have h4 := four_lt_haagerupD
  have a4111 : ‖W 4 1 1 1‖ = 1 := hW.norm_eq_one (by decide) (by decide) (by decide)
  have a5111 : ‖W 5 1 1 1‖ = 1 := hW.norm_eq_one (by decide) (by decide) (by decide)
  have hα : ‖(haagerupD : ℂ) * W 4 2 1 1 + ((haagerupD : ℂ) - 2)‖ = 1 := by
    rw [← norm_neg, ← t4111, a4111]
  have hβ : ‖(haagerupD : ℂ) * W 5 2 1 1 + ((haagerupD : ℂ) - 2)‖ = 1 := by
    rw [← norm_neg, ← t5111, a5111]
  have t5211 : W 5 2 1 1 = conj (W 4 2 1 1) := by
    refine (haagerup_re_im a4211 a5211 hα hβ).resolve_left fun he => ?_
    have h := hW.sum_U 1 1 4 5 (by decide) (by decide) (by decide) (by decide)
    simp (disch := decide) [haagerupSquare, Fin.sum_univ_four, hW.eq_zero, t4311, t5311, he,
      show W 5 1 1 1 = W 4 1 1 1 by rw [t5111, t4111, he], Complex.mul_conj', a4111] at h
    have hr := congrArg Complex.re h
    simp [← Complex.ofReal_pow] at hr
    nlinarith [sq_nonneg ‖W 4 2 1 1‖]
  refine ⟨?_, a4211, hα⟩
  simp [haagerupValues, t3101, t0100, t0000, t3000, t3110, t1232, t2223, t4212, t4311, t4221,
    t5213, t3211, t3311, t5311, t5231, t3100, t3111, t4111, t5111, t4222, t5233, t5211]

/-- The cells of the square. -/
def haagerupCells : List (Fin 6 × Fin 4 × Fin 4 × Fin 4) :=
  haagerupTree.map Prod.fst ++ [(3, 1, 0, 0), (3, 1, 1, 1), (4, 1, 1, 1), (4, 2, 1, 1),
    (4, 2, 2, 2), (5, 1, 1, 1), (5, 2, 1, 1), (5, 2, 3, 3)]

/-- A gauge brings biunitary values to the normal form. -/
theorem haagerup_exists_normal (hW : haagerupSquare.IsBiunitary W) :
    ∃ N, GaugeEq W N ∧ haagerupSquare.IsBiunitary N ∧
      (∀ p ∈ haagerupValues (N 4 2 1 1), N p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 = p.2) ∧
      ‖N 4 2 1 1‖ ^ 2 = 1 / (haagerupD - 1) ∧
      ‖(haagerupD : ℂ) * N 4 2 1 1 + ((haagerupD : ℂ) - 2)‖ = 1 := by
  obtain ⟨g, hg⟩ := exists_act_eq_norm W haagerupTree (by decide +kernel) (by decide +kernel)
  refine ⟨act g W, ⟨g, rfl⟩, hW.act g, haagerup_eq_values (hW.act g) fun p hp => ?_⟩
  rw [hg p hp]
  simp

/-- **The square of the Haagerup pair is rigid.** -/
theorem haagerupGraded_rigid (W W' : Cells (Fin 6) (Fin 4) (Fin 4) (Fin 4))
    (hW : haagerupGraded.toSquare.IsBiunitary W) (hW' : haagerupGraded.toSquare.IsBiunitary W') :
    ∃ σ : haagerupGraded.Symmetry, GaugeEq (σ.comp W) W' := by
  obtain ⟨N, hWN, hN, hNv, hN1, hN2⟩ := haagerup_exists_normal hW
  obtain ⟨N', hWN', hN', hN'v, hN'1, hN'2⟩ := haagerup_exists_normal hW'
  simp only [haagerupValues, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hNv hN'v
  rcases haagerup_re_im hN1 hN'1 hN2 hN'2 with h | h
  · refine haagerupGraded.exists_symmetry_gaugeEq (hWN.trans ?_)
    rw [hN.ext_mem hN' haagerupCells (by decide +kernel)
      (by simp [haagerupCells, haagerupTree, hNv, hN'v, h])]
    exact hWN'.symm
  · refine ⟨haagerupExchange, haagerupExchange.gaugeEq_comp_of_normal hWN hWN' ?_⟩
    refine haagerupExchange.comp_eq_of_mem hN hN' haagerupCells (by decide +kernel) ?_
    simp [haagerupCells, haagerupTree, GradedSquare.Symmetry.comp, haagerupExchange,
      Equiv.swap_apply_def, hNv, hN'v, h]

/-- The square of the dual of the Haagerup pair. -/
abbrev haagerupDual : GradedSquare (Fin 4) (Fin 4) (Fin 4) (Fin 6) :=
  haagerupGraded.swap (by decide) (by decide)

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- λ-lattices with the graphs of the Haagerup pair are isomorphic. -/
theorem haagerupGraded_isomorphic (hd : L.modulus = L'.modulus)
    {f : haagerupGraded.topShape.V ≃ L.PrincipalVertex}
    {g : haagerupGraded.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : haagerupGraded.topShape.V ≃ L'.PrincipalVertex}
    {g' : haagerupGraded.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L haagerupGraded.topShape haagerupGraded.bottomShape
      haagerupGraded.sideShape f g)
    (h' : IsShapeMatching L' haagerupGraded.topShape haagerupGraded.bottomShape
      haagerupGraded.sideShape f' g') :
    L.Isomorphic L' :=
  haagerupGraded.isomorphic_of_isShapeMatching hd (by decide) haagerupGraded_rigid h h'

/-- λ-lattices with the graphs of the dual of the Haagerup pair are isomorphic. -/
theorem haagerupDual_isomorphic (hd : L.modulus = L'.modulus)
    {f : haagerupDual.topShape.V ≃ L.PrincipalVertex}
    {g : haagerupDual.bottomShape.V ≃ L.dual.PrincipalVertex}
    {f' : haagerupDual.topShape.V ≃ L'.PrincipalVertex}
    {g' : haagerupDual.bottomShape.V ≃ L'.dual.PrincipalVertex}
    (h : IsShapeMatching L haagerupDual.topShape haagerupDual.bottomShape
      haagerupDual.sideShape f g)
    (h' : IsShapeMatching L' haagerupDual.topShape haagerupDual.bottomShape
      haagerupDual.sideShape f' g') :
    L.Isomorphic L' :=
  haagerupDual.isomorphic_of_isShapeMatching hd (by decide)
    (fun _ _ => haagerupGraded.rigid_swap haagerupGraded_rigid) h h'

end SmallIndexSubfactors

end
