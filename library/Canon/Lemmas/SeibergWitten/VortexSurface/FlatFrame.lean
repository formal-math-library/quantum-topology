/-
The linearised Seiberg-Witten equations on flat space and frames for a flat vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# Flat vortices in quaternions

The flat vortex is constant along the plane that is spanned by the unit vector `τ` and its product
with the complex structure `v`. The normal plane is spanned by `ν` in the same way, and `w` is a
unit spinor. In such a frame pairs of functions of the plane describe the fields near the vortex and
the values of the linearised equations.

## Main definitions

* `SeibergWitten.VortexSurface.flatHessian`: the linearised equations on flat space.
* `SeibergWitten.VortexSurface.flatForm`, `SeibergWitten.VortexSurface.flatSpinor`: the vortex.
* `SeibergWitten.VortexSurface.flatMode`, `SeibergWitten.VortexSurface.flatComode`: the modes.
* `SeibergWitten.VortexSurface.IsFlatFrame`: the frames.
* `SeibergWitten.VortexSurface.IsFlatFrame.pairIsometry`,
  `SeibergWitten.VortexSurface.IsFlatFrame.copairIsometry`: fields and values as pairs.
-/

open Complex MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The linearised equations on the flat space of the points `b τ + z ν`, where `i` acts as `v`. -/
def flatHessian (s : ℝ) (v n : Fin 3 → ℝ) (τ ν : ℍ[ℝ]) (A φ : ℂ → ℍ[ℝ])
    (V : ℂ → ℂ → SpinorPair) (b z : ℂ) : SpinorPair :=
  pathSymbol s τ (fderiv ℝ (fun a => V a z) b 1) +
    pathSymbol s (imQ v * τ) (fderiv ℝ (fun a => V a z) b I) +
    pathSymbol s ν (fderiv ℝ (V b) z 1) + pathSymbol s (imQ v * ν) (fderiv ℝ (V b) z I) +
    fieldTerm s n (A z) (φ z) (V b z)

/-- The connection of the flat vortex along the plane `z = 0`. -/
def flatForm (g : ℂ → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (ν : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  (2 * ρ ^ 2 * slope g (ρ * ‖z‖)) • (imQ v * (z.re • ν + z.im • (imQ v * ν)))

/-- The spinor of the flat vortex along the plane `z = 0`. -/
def flatSpinor (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (n : Fin 3 → ℝ) (w : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] :=
  (ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖z‖ : ℝ))) • (z.re • w - z.im • (w * imQ n))

/-- The translations of the flat vortex. -/
def flatMode (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (v n : Fin 3 → ℝ) (ν w : ℍ[ℝ]) (h z : ℂ) : SpinorPair :=
  modeValue κ g ρ ‖z‖ (star (h.re • ν - h.im • (imQ v * ν)) * imQ v)
    (h.re • w + h.im • (w * imQ n))

/-- The modes of the second type of the flat vortex. -/
def flatComode (κ : ℝ) (g : ℂ → ℝ) (ρ : ℝ) (v n : Fin 3 → ℝ) (τ ν w : ℍ[ℝ]) (h z : ℂ) :
    SpinorPair :=
  modeValue κ g ρ ‖z‖ (h.re • (imQ v * (ν * star τ)) + h.im • (ν * star τ))
    (h.re • (star τ * w) + h.im • (star τ * w * imQ n))

/-- Unit vectors `τ` and `ν` that span orthogonal complex lines for the complex structure `v`, and a
unit spinor `w` of the line bundle. -/
structure IsFlatFrame (v n : Fin 3 → ℝ) (τ ν w : ℍ[ℝ]) : Prop where
  direction : v ⬝ᵥ v = 1
  spinorDirection : n ⬝ᵥ n = 1
  norm_base : ‖τ‖ = 1
  norm_normal : ‖ν‖ = 1
  norm_spinor : ‖w‖ = 1
  inner_eq : ⟪τ, ν⟫ = 0
  inner_mul_eq : ⟪imQ v * τ, ν⟫ = 0
  imQ_mul : imQ v * w = w * imQ n

/-- The complex numbers as quaternions, with `-v` as imaginary unit. -/
def lineValue (v : Fin 3 → ℝ) (a : ℂ) : ℍ[ℝ] := (a.re : ℍ[ℝ]) - a.im • imQ v

variable {v n : Fin 3 → ℝ} {τ ν w : ℍ[ℝ]} {a b : ℂ}

theorem lineValue_eq (a : ℂ) : lineValue v a = a.re • 1 - a.im • imQ v := by
  rw [lineValue]
  congr 1
  ext <;> simp

theorem lineValue_add : lineValue v (a + b) = lineValue v a + lineValue v b := by
  simp only [lineValue_eq, add_re, add_im]
  module

theorem lineValue_smul (c : ℝ) : lineValue v (c • a) = c • lineValue v a := by
  simp only [lineValue_eq, smul_re, smul_im, smul_eq_mul]
  module

theorem lineValue_mul (hv : v ⬝ᵥ v = 1) : lineValue v (a * b) = lineValue v a * lineValue v b := by
  have h := imQ_mul_self_of_dotProduct_self hv
  simp only [lineValue_eq, mul_re, mul_im, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, h]
  module

theorem lineValue_mul_imQ : lineValue v a * imQ v = imQ v * lineValue v a := by
  simp only [lineValue_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem imQ_mul_lineValue (hv : v ⬝ᵥ v = 1) : imQ v * lineValue v a = lineValue v (-(I * a)) := by
  have h := imQ_mul_self_of_dotProduct_self hv
  simp only [lineValue_eq, mul_sub, mul_smul_comm, mul_one, h, neg_re, neg_im, mul_re, mul_im, I_re,
    I_im]
  module

theorem star_lineValue : star (lineValue v a) = lineValue v (conj a) := by
  simp only [lineValue_eq]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

theorem lineValue_neg (a : ℂ) :
    lineValue v (-a) = -lineValue v a := by
  simp only [lineValue_eq, neg_re, neg_im]
  module

/-- Pairs of the plane as fields near a flat vortex. -/
def flatPair (v n : Fin 3 → ℝ) (τ ν w : ℍ[ℝ])
    (x y : EuclideanSpace ℂ (Fin 2)) : SpinorPair :=
  WithLp.toLp 2 (star τ * (lineValue v (y 0) - ν * star τ * lineValue v (x 0)),
    w * lineValue n (x 1) - ν * star τ * (w * lineValue n (y 1)))

/-- Pairs of the plane as values of the linearised equations near a flat vortex. -/
def flatCopair (v n : Fin 3 → ℝ) (τ ν w : ℍ[ℝ])
    (x y : EuclideanSpace ℂ (Fin 2)) : SpinorPair :=
  WithLp.toLp 2 (lineValue v (x 0) - ν * star τ * lineValue v (y 0),
    star τ * (w * lineValue n (y 1) - ν * star τ * (w * lineValue n (x 1))))

section Linear

variable (x y : EuclideanSpace ℂ (Fin 2))

theorem flatPair_add (x' y' : EuclideanSpace ℂ (Fin 2)) :
    flatPair v n τ ν w (x + x') (y + y') = flatPair v n τ ν w x y + flatPair v n τ ν w x' y' := by
  refine pair_ext ?_ ?_
  · simp [flatPair, lineValue_add, mul_add, mul_sub]
    abel
  · simp [flatPair, lineValue_add, mul_add]
    abel

theorem flatPair_smul (c : ℝ) :
    flatPair v n τ ν w (c • x) (c • y) = c • flatPair v n τ ν w x y := by
  refine pair_ext ?_ ?_
  · simp [flatPair, lineValue_smul, mul_sub, smul_sub, -real_smul]
  · simp [flatPair, lineValue_smul, smul_sub, -real_smul]

theorem flatPair_neg :
    flatPair v n τ ν w (-x) (-y) = -flatPair v n τ ν w x y := by
  have h1 := flatPair_smul (v := v) (n := n) (τ := τ) (ν := ν) (w := w) x y (-1)
  simpa using h1

theorem flatCopair_add (x' y' : EuclideanSpace ℂ (Fin 2)) :
    flatCopair v n τ ν w (x + x') (y + y') =
      flatCopair v n τ ν w x y + flatCopair v n τ ν w x' y' := by
  refine pair_ext ?_ ?_
  · simp [flatCopair, lineValue_add, mul_add]
    abel
  · simp [flatCopair, lineValue_add, mul_add, mul_sub]
    abel

theorem flatCopair_smul (c : ℝ) :
    flatCopair v n τ ν w (c • x) (c • y) = c • flatCopair v n τ ν w x y := by
  refine pair_ext ?_ ?_
  · simp [flatCopair, lineValue_smul, smul_sub, -real_smul]
  · simp [flatCopair, lineValue_smul, mul_sub, smul_sub, -real_smul]

end Linear

/-- The derivative of a linear expression in two functions. -/
private theorem fderiv_pair
    {L : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → SpinorPair}
    (hadd : ∀ x y x' y', L (x + x') (y + y') = L x y + L x' y')
    (hsmul : ∀ x y (c : ℝ), L (c • x) (c • y) = c • L x y)
    {f f' : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : DifferentiableAt ℝ f b)
    (hf' : DifferentiableAt ℝ f' b) (u : ℂ) :
    fderiv ℝ (fun a => L (f a) (f' a)) b u = L (fderiv ℝ f b u) (fderiv ℝ f' b u) := by
  let T : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] SpinorPair :=
    { toFun := fun p => L p.1 p.2
      map_add' := fun p q => hadd _ _ _ _
      map_smul' := fun c p => hsmul _ _ _ }
  exact congrArg (fun T : ℂ →L[ℝ] SpinorPair => T u)
    (T.toContinuousLinearMap.hasFDerivAt.comp b (hf.hasFDerivAt.prodMk hf'.hasFDerivAt)).fderiv

/-- The derivative of a field in terms of pairs. -/
theorem fderiv_flatPair {f f' : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : DifferentiableAt ℝ f b)
    (hf' : DifferentiableAt ℝ f' b) (u : ℂ) :
    fderiv ℝ (fun a => flatPair v n τ ν w (f a) (f' a)) b u =
      flatPair v n τ ν w (fderiv ℝ f b u) (fderiv ℝ f' b u) :=
  fderiv_pair flatPair_add flatPair_smul hf hf' u

/-- The derivative of a value in terms of pairs. -/
theorem fderiv_flatCopair {f f' : ℂ → EuclideanSpace ℂ (Fin 2)} (hf : DifferentiableAt ℝ f b)
    (hf' : DifferentiableAt ℝ f' b) (u : ℂ) :
    fderiv ℝ (fun a => flatCopair v n τ ν w (f a) (f' a)) b u =
      flatCopair v n τ ν w (fderiv ℝ f b u) (fderiv ℝ f' b u) :=
  fderiv_pair flatCopair_add flatCopair_smul hf hf' u

/-- A linear expression in two pairs that keeps the lengths. -/
private def isometryOfNorm
    (L : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) → SpinorPair)
    (hadd : ∀ x y x' y', L (x + x') (y + y') = L x y + L x' y')
    (hsmul : ∀ x y (c : ℝ), L (c • x) (c • y) = c • L x y)
    (hnorm : ∀ x y, ‖L x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℝ] SpinorPair :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun := fun p => L p.fst p.snd
      map_add' := fun p q => hadd _ _ _ _
      map_smul' := fun c p => hsmul _ _ _
      norm_map' := fun p => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((hnorm _ _).trans ?_)
        rw [WithLp.prod_norm_sq_eq_of_L2] }
    (by
      rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))).finrank_eq,
        (WithLp.linearEquiv 2 ℝ (ℍ[ℝ] × ℍ[ℝ])).finrank_eq, Module.finrank_prod, Module.finrank_prod,
        Quaternion.finrank_eq_four, finrank_real_of_complex]
      simp)

namespace IsFlatFrame

variable (h : IsFlatFrame v n τ ν w) (x y : EuclideanSpace ℂ (Fin 2))
include h

theorem star_mul_self : star τ * τ = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h.norm_base]
  simp

theorem mul_star_self : τ * star τ = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h.norm_base]
  simp

theorem normal_eq : ν = ν * star τ * τ := by
  rw [mul_assoc, h.star_mul_self, mul_one]

theorem star_unit : star (ν * star τ) = -(ν * star τ) := by
  have h1 := h.inner_eq
  rw [Quaternion.inner_def] at h1
  ext
  · simp at h1 ⊢
    linarith
  all_goals simp
  all_goals ring

theorem unit_mul_self : ν * star τ * (ν * star τ) = -1 := by
  have h1 : ν * star τ * star (ν * star τ) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_mul, norm_star,
      h.norm_base, h.norm_normal]
    simp
  rw [h.star_unit, mul_neg] at h1
  rw [← h1, neg_neg]

theorem imQ_mul_unit : imQ v * (ν * star τ) = -(ν * star τ * imQ v) := by
  have h1 : (imQ v * star (ν * star τ)).re = 0 := by
    simpa only [star_mul, star_star, ← mul_assoc] using
      (Quaternion.inner_def (imQ v * τ) ν).symm.trans h.inner_mul_eq
  have h2 := h.star_unit
  generalize ν * star τ = j at *
  have h4 : j.re = 0 := by
    have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h2
    simp at h3
    linarith
  ext
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 ⊢
    linarith
  all_goals simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h4]
  all_goals ring

/-- Products in the frame. -/
theorem rules : star (ν * star τ) = -(ν * star τ) ∧ (∀ q, τ * (star τ * q) = q) ∧
    (∀ q, ν * star τ * (ν * star τ * q) = -q) ∧
    (∀ q, imQ v * (ν * star τ * q) = -(ν * star τ * (imQ v * q))) ∧
    (∀ q, imQ v * (w * q) = w * (imQ n * q)) ∧
    (∀ a, imQ v * lineValue v a = lineValue v (-(I * a))) ∧
    (∀ a, imQ n * lineValue n a = lineValue n (-(I * a))) ∧ star (imQ v) = -imQ v :=
  ⟨h.star_unit, fun q => by rw [← mul_assoc, h.mul_star_self, one_mul],
    fun q => by rw [← mul_assoc (ν * star τ), h.unit_mul_self, neg_one_mul],
    fun q => by rw [← mul_assoc (imQ v), h.imQ_mul_unit, neg_mul, mul_assoc (ν * star τ)],
    fun q => by rw [← mul_assoc, h.imQ_mul, mul_assoc], fun a => imQ_mul_lineValue h.direction,
    fun a => imQ_mul_lineValue h.spinorDirection,
    by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]⟩

/-- More products in the frame. -/
theorem rules' :
    (∀ a q, lineValue v a * (ν * star τ * q) = ν * star τ * (lineValue v (conj a) * q)) ∧
    (∀ a q, lineValue v a * (w * q) = w * (lineValue n a * q)) ∧
    (∀ a, w * (lineValue n a * star w) = lineValue v a) ∧
    (∀ a b, lineValue v a * lineValue v b = lineValue v (a * b)) ∧
    ∀ a b, lineValue n a * lineValue n b = lineValue n (a * b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.rules
  have h9 (a : ℂ) (q : ℍ[ℝ]) : lineValue v a * (w * q) = w * (lineValue n a * q) := by
    simp only [lineValue_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, h5]
  refine ⟨fun a q => ?_, h9, fun a => ?_, fun a b => (lineValue_mul h.direction).symm,
    fun a b => (lineValue_mul h.spinorDirection).symm⟩
  · simp only [lineValue_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, h4, conj_re,
      conj_im]
    module
  · have h10 : w * star w = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h.norm_spinor]
      simp
    rw [← h9, h10, mul_one]

/-- The length of the values of a frame. -/
theorem norm_lineValue_sub_sq (a b : ℂ) :
    ‖lineValue v a - ν * star τ * lineValue v b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.rules
  obtain ⟨h9, h10, h11, h12, h13⟩ := h.rules'
  have hL (a : ℂ) : ‖lineValue v a‖ ^ 2 = ‖a‖ ^ 2 := by
    have h14 := h12 a (conj a)
    rw [← star_lineValue, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, mul_conj,
      normSq_eq_norm_sq, ← sq] at h14
    refine Quaternion.coe_injective (h14.trans ?_)
    rw [lineValue, ofReal_im, zero_smul, sub_zero, ofReal_re]
  have hj : ‖ν * star τ‖ = 1 := by rw [norm_mul, norm_star, h.norm_base, h.norm_normal, one_mul]
  have h14 : ⟪lineValue v a, ν * star τ * lineValue v b⟫ = 0 := by
    rw [Quaternion.inner_def, star_mul, h1]
    have h15 : star (lineValue v a * (star (lineValue v b) * -(ν * star τ))) =
        -(lineValue v a * (star (lineValue v b) * -(ν * star τ))) := by
      have h16 := h9 (a * conj b) 1
      simp only [mul_one] at h16
      rw [mul_neg, mul_neg, star_neg, star_lineValue, ← mul_assoc (lineValue v a), h12, star_mul,
        h1, star_lineValue, neg_mul, ← h16]
    have h16 := congrArg (fun q : ℍ[ℝ] => q.re) h15
    simp only [Quaternion.re_star, Quaternion.re_neg] at h16
    linarith
  rw [norm_sub_sq_real, h14, norm_mul, hj, one_mul, hL, hL]
  ring

/-- The map to the fields keeps the lengths. -/
theorem norm_flatPair_sq : ‖flatPair v n τ ν w x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := h.rules'
  have h1 (a : ℂ) : w * lineValue n a = lineValue v a * w := by
    simpa using (h10 a 1).symm
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  show ‖star τ * (lineValue v (y 0) - ν * star τ * lineValue v (x 0))‖ ^ 2 +
    ‖w * lineValue n (x 1) - ν * star τ * (w * lineValue n (y 1))‖ ^ 2 = _
  rw [h1, h1, ← mul_assoc (ν * star τ), ← sub_mul, norm_mul, norm_mul, norm_star, h.norm_base,
    h.norm_spinor, one_mul, mul_one, h.norm_lineValue_sub_sq, h.norm_lineValue_sub_sq]
  simp
  ring

/-- The map to the values of the equations keeps the lengths. -/
theorem norm_flatCopair_sq : ‖flatCopair v n τ ν w x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨h9, h10, h11, h12, h13⟩ := h.rules'
  have h1 (a : ℂ) : w * lineValue n a = lineValue v a * w := by
    simpa using (h10 a 1).symm
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  show ‖lineValue v (x 0) - ν * star τ * lineValue v (y 0)‖ ^ 2 +
    ‖star τ * (w * lineValue n (y 1) - ν * star τ * (w * lineValue n (x 1)))‖ ^ 2 = _
  rw [h1, h1, ← mul_assoc (ν * star τ), ← sub_mul, norm_mul, norm_mul, norm_star, h.norm_base,
    h.norm_spinor, one_mul, mul_one, h.norm_lineValue_sub_sq, h.norm_lineValue_sub_sq]
  simp
  ring

/-- Pairs of the plane are the fields near a flat vortex. -/
def pairIsometry :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℝ] SpinorPair :=
  isometryOfNorm (flatPair v n τ ν w) flatPair_add flatPair_smul h.norm_flatPair_sq

/-- Pairs of the plane are the values of the linearised equations near a flat vortex. -/
def copairIsometry :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℝ] SpinorPair :=
  isometryOfNorm (flatCopair v n τ ν w) flatCopair_add flatCopair_smul h.norm_flatCopair_sq

end IsFlatFrame

end SeibergWitten.VortexSurface
