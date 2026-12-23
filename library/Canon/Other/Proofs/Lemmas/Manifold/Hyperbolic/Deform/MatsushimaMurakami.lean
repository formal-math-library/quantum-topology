import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameExterior

/-!
# The Matsushima–Murakami inequality

The flat connection on the bundle of `𝔰𝔩(2, ℂ)` over hyperbolic space is a metric connection plus
the symmetric parts of the brackets `frameShift a`. The squares of the exterior derivative and of
its adjoint on forms of degree one or two differ by the divergence of a quadratic vector field,
the flux, from a sum of squares that is at least the square of the form. There is no integration:
the inequalities hold at every point.

## Main results

* `Canon.EquivariantForm.norm_sq_add_divergence_flux_le`
* `Canon.EquivariantForm.norm_sq_sub_divergence_flux_le`
-/

noncomputable section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Canon.EquivariantForm

/-- The symmetric part of the bracket in the direction `a`. -/
def symShift (a : Fin 3) : Fibre →L[ℝ] Fibre :=
  (1 / 2 : ℝ) • (frameShift a + ContinuousLinearMap.adjoint (frameShift a))

/-- The adjoint of a bracket in terms of its symmetric part. -/
theorem adjoint_frameShift_apply (a : Fin 3) (X : Fibre) :
    ContinuousLinearMap.adjoint (frameShift a) X = (2 : ℝ) • symShift a X - frameShift a X := by
  simp [symShift, smul_smul]

/-- The symmetric part is symmetric. -/
theorem inner_symShift_left (a : Fin 3) (X Y : Fibre) :
    ⟪symShift a X, Y⟫ = ⟪X, symShift a Y⟫ := by
  simp [symShift, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- Formulas for the symmetric parts, with `√2 / 2` as coefficient. -/
theorem symShift_apply (a : Fin 3) (X : Fibre) :
    symShift a X = ![(Real.sqrt 2 / 2) • !₂[X 2 - X 1, -X 0, X 0],
      (Real.sqrt 2 / 2) • !₂[Complex.I * X 2 + Complex.I * X 1, -Complex.I * X 0,
        -Complex.I * X 0],
      !₂[0, X 1, -X 2]] a := by
  refine ext_inner_right ℝ fun Y => ?_
  simp only [symShift, smul_apply, add_apply, inner_smul_left, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left, conj_trivial]
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, frameShift_zero, frameShift_one,
      frameShift_two] <;>
    (try rw [show Real.sqrt 2 = 2 * (Real.sqrt 2 / 2) by ring]) <;>
    generalize Real.sqrt 2 / 2 = r <;>
    simp [PiLp.inner_apply, Fin.sum_univ_three, Complex.inner] <;>
    ring

/-- The flux: the quadratic vector field whose divergence is the mixed part of the energy. -/
def flux (V : Triple) (a : Fin 3) : ℝ :=
  ∑ b, (⟪V b, symShift a (V b)⟫ - 2 * ⟪V b, symShift b (V a)⟫)

/-- The divergence for `dx dy dt / t³` of a vector field given in the frame. -/
def frameDivergence (X : Space → Fin 3 → ℝ) (v : Space) : ℝ :=
  ∑ a, frameDeriv a (fun w => X w a) v - 2 * X v 2

/-- The square of a triple is at most the squares of the symmetric parts of the derivative and of
its adjoint. -/
theorem norm_sq_le_symShift (V : Triple) :
    ‖V‖ ^ 2 ≤ (∑ c : Fin 3, ‖symShift (c + 1) (V (c + 2)) - symShift (c + 2) (V (c + 1))‖ ^ 2) +
      ‖∑ a, symShift a (V a)‖ ^ 2 := by
  have hr : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  simp only [symShift_apply]
  generalize Real.sqrt 2 / 2 = r at hr ⊢
  have key : (∑ c : Fin 3, ‖![r • !₂[(V (c + 2)) 2 - (V (c + 2)) 1, -(V (c + 2)) 0, (V (c + 2)) 0],
        r • !₂[Complex.I * (V (c + 2)) 2 + Complex.I * (V (c + 2)) 1, -Complex.I * (V (c + 2)) 0,
          -Complex.I * (V (c + 2)) 0],
        !₂[0, (V (c + 2)) 1, -(V (c + 2)) 2]] (c + 1) -
      ![r • !₂[(V (c + 1)) 2 - (V (c + 1)) 1, -(V (c + 1)) 0, (V (c + 1)) 0],
        r • !₂[Complex.I * (V (c + 1)) 2 + Complex.I * (V (c + 1)) 1, -Complex.I * (V (c + 1)) 0,
          -Complex.I * (V (c + 1)) 0],
        !₂[0, (V (c + 1)) 1, -(V (c + 1)) 2]] (c + 2)‖ ^ 2) +
      ‖∑ a, ![r • !₂[(V a) 2 - (V a) 1, -(V a) 0, (V a) 0],
        r • !₂[Complex.I * (V a) 2 + Complex.I * (V a) 1, -Complex.I * (V a) 0,
          -Complex.I * (V a) 0],
        !₂[0, (V a) 1, -(V a) 2]] a‖ ^ 2 =
      ‖V‖ ^ 2 + Complex.normSq (r • (V 0 1 + V 0 2) +
          r • (-Complex.I * (V 1 1 - V 1 2)) + V 2 0) +
        (Complex.normSq (r • (-Complex.I * (V 0 1 - V 0 2)) - r • (V 1 1 + V 1 2)) +
          Complex.normSq (V 1 0 - r • (-Complex.I * (V 2 1 - V 2 2))) +
          Complex.normSq (r • (V 2 1 + V 2 2) - V 0 0)) := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
    ring_nf
    simp only [hr]
    ring
  rw [key]
  have := Complex.normSq_nonneg (r • (V 0 1 + V 0 2) +
    r • (-Complex.I * (V 1 1 - V 1 2)) + V 2 0)
  have := Complex.normSq_nonneg (r • (-Complex.I * (V 0 1 - V 0 2)) - r • (V 1 1 + V 1 2))
  have := Complex.normSq_nonneg (V 1 0 - r • (-Complex.I * (V 2 1 - V 2 2)))
  have := Complex.normSq_nonneg (r • (V 2 1 + V 2 2) - V 0 0)
  linarith

/-- The terms of order zero in the mixed part of the energy. -/
theorem mixed_zeroth_eq (V : Triple) :
    2 * (∑ c : Fin 3, ⟪(frameShift (c + 1) (V (c + 2)) - symShift (c + 1) (V (c + 2))) -
          (frameShift (c + 2) (V (c + 1)) - symShift (c + 2) (V (c + 1))) -
          (if c + 1 = 2 then (1 : ℝ) else 0) • V (c + 2) +
          (if c + 2 = 2 then (1 : ℝ) else 0) • V (c + 1),
        symShift (c + 1) (V (c + 2)) - symShift (c + 2) (V (c + 1))⟫) +
      2 * ⟪(2 : ℝ) • V 2 - ∑ a, (frameShift a (V a) - symShift a (V a)), ∑ a, symShift a (V a)⟫ =
      -2 * flux V 2 := by
  have hr : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  simp only [Fin.sum_univ_three, Fin.isValue,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    symShift_apply, flux, frameShift_zero, frameShift_one, frameShift_two]
  rw [show Real.sqrt 2 = 2 * (Real.sqrt 2 / 2) by ring]
  generalize Real.sqrt 2 / 2 = r at hr ⊢
  simp [PiLp.inner_apply, Fin.sum_univ_three, Complex.inner]
  ring_nf
  simp only [hr]
  ring

/-- The terms of order one in the mixed part of the energy, for derivatives `P a b` of the
component `b` in direction `a`. -/
theorem mixed_first_eq (P : Fin 3 → Triple) (V : Triple) :
    2 * (∑ c : Fin 3, ⟪P (c + 1) (c + 2) - P (c + 2) (c + 1),
        symShift (c + 1) (V (c + 2)) - symShift (c + 2) (V (c + 1))⟫) -
      2 * ⟪∑ a, P a a, ∑ a, symShift a (V a)⟫ =
      ∑ a, ∑ b, (2 * ⟪P a b, symShift a (V b)⟫ - 2 * ⟪P a b, symShift b (V a)⟫ -
        2 * ⟪P a a, symShift b (V b)⟫) := by
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- The frame derivative of the flux. -/
theorem frameDeriv_flux {V : Space → Triple} {v : Space} (hV : DifferentiableAt ℝ V v)
    (a : Fin 3) :
    frameDeriv a (fun w => flux (V w) a) v =
      ∑ b, (2 * ⟪frameDeriv a V v b, symShift a (V v b)⟫ -
        2 * ⟪frameDeriv a V v b, symShift b (V v a)⟫ -
        2 * ⟪frameDeriv a V v a, symShift b (V v b)⟫) := by
  have hp : ∀ b, DifferentiableAt ℝ (fun w => V w b) v := fun b =>
    (component b).differentiableAt.comp v hV
  have hT : ∀ c b, HasFDerivAt (fun w => symShift c (V w b))
      ((symShift c).comp (fderiv ℝ (fun w => V w b) v)) v := fun c b =>
    (symShift c).hasFDerivAt.comp v (hp b).hasFDerivAt
  have h : HasFDerivAt (fun w => flux (V w) a) _ v :=
    HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
      ((hp b).hasFDerivAt.inner ℝ (hT a b)).fun_sub
        (((hp b).hasFDerivAt.inner ℝ (hT b a)).const_mul 2)
  simp only [component_frameDeriv hV]
  rw [frameDeriv, h.fderiv]
  simp only [frameDeriv, FunLike.coe_sum, Finset.sum_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    inner_smul_left, conj_trivial, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← inner_symShift_left a, ← inner_symShift_left b,
    real_inner_comm (fderiv ℝ (fun w => V w b) v (EuclideanSpace.single a 1))
      (symShift a (V v b)),
    real_inner_comm (fderiv ℝ (fun w => V w a) v (EuclideanSpace.single a 1))
      (symShift b (V v b))]
  ring

/-- The divergence of the flux is the mixed part of the energy. -/
theorem frameDivergence_flux {V : Space → Triple} {v : Space} (hV : DifferentiableAt ℝ V v) :
    frameDivergence (fun w => flux (V w)) v =
      2 * (∑ c : Fin 3, ⟪frameDeriv (c + 1) V v (c + 2) - frameDeriv (c + 2) V v (c + 1) +
          ((frameShift (c + 1) (V v (c + 2)) - symShift (c + 1) (V v (c + 2))) -
            (frameShift (c + 2) (V v (c + 1)) - symShift (c + 2) (V v (c + 1))) -
            (if c + 1 = 2 then (1 : ℝ) else 0) • V v (c + 2) +
            (if c + 2 = 2 then (1 : ℝ) else 0) • V v (c + 1)),
        symShift (c + 1) (V v (c + 2)) - symShift (c + 2) (V v (c + 1))⟫) +
      2 * ⟪-(∑ a, frameDeriv a V v a) + ((2 : ℝ) • V v 2 -
          ∑ a, (frameShift a (V v a) - symShift a (V v a))), ∑ a, symShift a (V v a)⟫ := by
  have h1 := mixed_first_eq (fun a => frameDeriv a V v) (V v)
  have h0 := mixed_zeroth_eq (V v)
  simp only [← frameDeriv_flux hV] at h1
  simp only [frameDivergence, inner_add_left, inner_neg_left, Finset.sum_add_distrib, mul_add]
    at h0 ⊢
  linarith

/-- The square of a sum is at least the mixed term plus the square of the second summand. -/
theorem two_inner_add_norm_sq_le (A B : Fibre) : 2 * ⟪A, B⟫ + ‖B‖ ^ 2 ≤ ‖A + B‖ ^ 2 := by
  rw [norm_add_sq_real]
  linarith [sq_nonneg ‖A‖]

/-- The square of a difference is at least the square of the second term less the mixed term. -/
theorem norm_sq_sub_two_inner_le (A B : Fibre) : ‖B‖ ^ 2 - 2 * ⟪A, B⟫ ≤ ‖A - B‖ ^ 2 := by
  rw [norm_sub_sq_real]
  linarith [sq_nonneg ‖A‖]

/-- **Matsushima–Murakami inequality**, degree one. -/
theorem norm_sq_add_divergence_flux_le {V : Space → Triple} {v : Space}
    (hV : DifferentiableAt ℝ V v) :
    ‖V v‖ ^ 2 + frameDivergence (fun w => flux (V w)) v ≤
      ‖dOne.apply V v‖ ^ 2 + ‖dZero.formalAdjoint.apply V v‖ ^ 2 := by
  have hA : ∀ c, dOne.apply V v c =
      (frameDeriv (c + 1) V v (c + 2) - frameDeriv (c + 2) V v (c + 1) +
        ((frameShift (c + 1) (V v (c + 2)) - symShift (c + 1) (V v (c + 2))) -
          (frameShift (c + 2) (V v (c + 1)) - symShift (c + 2) (V v (c + 1))) -
          (if c + 1 = 2 then (1 : ℝ) else 0) • V v (c + 2) +
          (if c + 2 = 2 then (1 : ℝ) else 0) • V v (c + 1))) +
        (symShift (c + 1) (V v (c + 2)) - symShift (c + 2) (V v (c + 1))) := fun c => by
    rw [dOne_apply hV, component_frameDeriv hV, component_frameDeriv hV]
    abel
  have hE : dZero.formalAdjoint.apply V v =
      (-(∑ a, frameDeriv a V v a) + ((2 : ℝ) • V v 2 -
        ∑ a, (frameShift a (V v a) - symShift a (V v a)))) + ∑ a, symShift a (V v a) := by
    rw [dZero_formalAdjoint_apply hV]
    simp only [adjoint_frameShift_apply, component_frameDeriv hV, two_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    abel
  rw [frameDivergence_flux hV, PiLp.norm_sq_eq_of_L2 _ (dOne.apply V v), hE]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
    (two_inner_add_norm_sq_le _ _).trans_eq (congrArg (fun X => ‖X‖ ^ 2) (hA c).symm)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have h := two_inner_add_norm_sq_le (-(∑ a, frameDeriv a V v a) +
    ((2 : ℝ) • V v 2 - ∑ a, (frameShift a (V v a) - symShift a (V v a))))
    (∑ a, symShift a (V v a))
  linarith [norm_sq_le_symShift (V v)]

/-- **Matsushima–Murakami inequality**, degree two. -/
theorem norm_sq_sub_divergence_flux_le {W : Space → Triple} {v : Space}
    (hW : DifferentiableAt ℝ W v) :
    ‖W v‖ ^ 2 - frameDivergence (fun w => flux (W w)) v ≤
      ‖dTwo.apply W v‖ ^ 2 + ‖dOne.formalAdjoint.apply W v‖ ^ 2 := by
  have hA : ∀ c, dOne.formalAdjoint.apply W v c =
      (frameDeriv (c + 1) W v (c + 2) - frameDeriv (c + 2) W v (c + 1) +
        ((frameShift (c + 1) (W v (c + 2)) - symShift (c + 1) (W v (c + 2))) -
          (frameShift (c + 2) (W v (c + 1)) - symShift (c + 2) (W v (c + 1))) -
          (if c + 1 = 2 then (1 : ℝ) else 0) • W v (c + 2) +
          (if c + 2 = 2 then (1 : ℝ) else 0) • W v (c + 1))) -
        (symShift (c + 1) (W v (c + 2)) - symShift (c + 2) (W v (c + 1))) := fun c => by
    rw [dOne_formalAdjoint_apply hW, component_frameDeriv hW, component_frameDeriv hW]
    simp only [adjoint_frameShift_apply, two_smul]
    abel
  have hE : dTwo.apply W v = ∑ a, symShift a (W v a) -
      (-(∑ a, frameDeriv a W v a) + ((2 : ℝ) • W v 2 -
        ∑ a, (frameShift a (W v a) - symShift a (W v a)))) := by
    rw [dTwo_apply hW]
    simp only [component_frameDeriv hW, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  rw [frameDivergence_flux hW, PiLp.norm_sq_eq_of_L2 _ (dOne.formalAdjoint.apply W v), hE]
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
    (norm_sq_sub_two_inner_le _ _).trans_eq (congrArg (fun X => ‖X‖ ^ 2) (hA c).symm)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have h := norm_sq_sub_two_inner_le (-(∑ a, frameDeriv a W v a) +
    ((2 : ℝ) • W v 2 - ∑ a, (frameShift a (W v a) - symShift a (W v a))))
    (∑ a, symShift a (W v a))
  rw [norm_sub_rev] at h
  linarith [norm_sq_le_symShift (W v)]

end Canon.EquivariantForm

end
