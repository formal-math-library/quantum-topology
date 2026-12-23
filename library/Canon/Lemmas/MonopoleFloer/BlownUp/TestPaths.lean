/-
Scalar products of obstructions on the blow-up with paths of variations.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Continuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Obstructions and paths of variations

The scalar product of an obstruction along a trajectory with a path of variations changes at the
rate given by the linearised equation.  So it is constant for solutions of this equation.

## Main result

* `MonopoleFloer.IsObstructionWithin.hasDerivAt_tangentInner`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.MonopoleKnot (contDiff_fieldInner contDiff_of_isSmoothFamily
  continuous_fieldInner isSmoothFamily_smul isSmoothField_slice)

noncomputable section

namespace MonopoleFloer

/-- A continuous function is the derivative of a smooth one if it is the derivative in the sense of
distributions. -/
private theorem hasDerivAt_of_integral {f F : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : Continuous F)
    (h : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, (deriv χ t * f t + χ t * F t) = 0) (t : ℝ) : HasDerivAt f (F t) t := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have h1 : ∀ᵐ t, F t - deriv f t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.sub hf').locallyIntegrable
      fun χ hχ hc => ?_
    have i1 : Integrable (fun t => deriv χ t * f t) :=
      ((hχ.continuous_deriv (by simp)).mul hf.continuous).integrable_of_hasCompactSupport
        hc.deriv.mul_right
    have i2 : Integrable (fun t => χ t * F t) :=
      (hχ.continuous.mul hF).integrable_of_hasCompactSupport hc.mul_right
    have i3 : Integrable (fun t => χ t * deriv f t) :=
      (hχ.continuous.mul hf').integrable_of_hasCompactSupport hc.mul_right
    have i4 : Integrable (fun t => χ t * f t) :=
      (hχ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_right
    have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ => (hχ.differentiable (by simp) t).hasDerivAt)
      (fun t _ => (hf.differentiable (by simp) t).hasDerivAt) i3 i1 i4
    have h3 := h χ hχ hc
    rw [integral_add i1 i2] at h3
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub i2 i3, h2]
    linarith
  have h2 : (fun t => F t - deriv f t) = fun _ => 0 :=
    ((hF.sub hf').ae_eq_iff_eq volume continuous_const).1 h1
  rw [sub_eq_zero.1 (congrFun h2 t)]
  exact (hf.differentiable (by simp) t).hasDerivAt

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The derivative of the vector field on the blow-up is homogeneous. -/
theorem hessian_smul (c : BlownUp Y) (s : ℝ) (v : Tangent Y) :
    hessian he u q c (s • v) = s • hessian he u q c v := by
  have h (r : ℝ) : c.move r (s • v) = c.move (s * r) v := by
    simp [BlownUp.move, smul_smul, mul_comm s r, mul_assoc]
  have h' {f : ℝ → ℝ} : deriv (fun r => f (s * r)) 0 = s * deriv f 0 :=
    (deriv_comp_mul_left s f 0).trans (by rw [mul_zero, smul_eq_mul])
  refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
  · simp only [hessian, h]
    exact h' (f := fun r => (blownGradient he u q (c.move r v)).1 y k)
  · simp only [hessian, h]
    exact h' (f := fun r => (blownGradient he u q (c.move r v)).2.1)
  · simp only [hessian, h]
    exact (deriv_comp_mul_left s (fun r => (blownGradient he u q (c.move r v)).2.2 y) 0).trans
      (by rw [mul_zero]; rfl)

/-- The linearised equation for a multiple of a path of variations. -/
theorem linearisedFlow_smul (γ : ℝ → BlownUp Y) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) (t : ℝ) :
    linearisedFlow he u q γ (fun t => χ t • v t) t =
      deriv χ t • v t + χ t • linearisedFlow he u q γ v t := by
  have h1 := hχ.differentiable (by simp) t
  have h2 (y : Y) := contDiff_of_isSmoothFamily hv.1 y
  have h3 : tangentTimeDeriv (fun t => χ t • v t) t =
      deriv χ t • v t + χ t • tangentTimeDeriv v t := by
    refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
    · exact deriv_fun_mul h1 ((contDiff_pi.1 (h2 y).1 k).differentiable (by simp) t)
    · exact deriv_fun_mul h1 (hv.2.differentiable (by simp) t)
    · exact (deriv_fun_smul h1 ((h2 y).2.differentiable (by simp) t)).trans (add_comm _ _)
  rw [linearisedFlow, h3, hessian_smul, linearisedFlow, smul_add, add_assoc]

variable [CompactSpace Y]

/-- The scalar product of variations is linear. -/
theorem tangentInner_smul_add_smul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {k v w : Tangent Y} (hk : IsSmoothField (k.1, k.2.2)) (hv : IsSmoothField (v.1, v.2.2))
    (hw : IsSmoothField (w.1, w.2.2)) (a b : ℝ) :
    tangentInner e k (a • v + b • w) = a * tangentInner e k v + b * tangentInner e k w := by
  have h : fieldInner e (k.1, k.2.2) ((a • v + b • w).1, (a • v + b • w).2.2) =
      a * fieldInner e (k.1, k.2.2) (v.1, v.2.2) + b * fieldInner e (k.1, k.2.2) (w.1, w.2.2) := by
    rw [fieldInner, fieldInner, fieldInner, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_frameVolume he (continuous_fieldInner hk hv)).const_mul a)
        ((integrable_frameVolume he (continuous_fieldInner hk hw)).const_mul b)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, inner_add_right, real_inner_smul_right, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [tangentInner, h]
  simp only [tangentInner, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

omit [CompactSpace Y] in
/-- Multiples of a path of variations along a path of points. -/
theorem IsTangentAlong.smul {γ : ℝ → BlownUp Y} {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : IsTangentAlong e γ fun t => χ t • v t := by
  have h := isSmoothFamily_smul hv.1.1 hχ
  refine ⟨⟨h, hχ.mul hv.1.2⟩, fun t => ⟨isSmoothField_slice h t, ?_⟩⟩
  simp only [Prod.smul_snd, Pi.smul_apply, real_inner_smul_right]
  rw [integral_const_mul, (hv.2 t).2, mul_zero]

/-- **Obstructions and paths of variations.**  The scalar product changes at the rate given by the
linearised equation. -/
theorem IsObstructionWithin.hasDerivAt_tangentInner {T : Set (ℝ → Tangent Y)} {γ : ℝ → BlownUp Y}
    {κ v : ℝ → Tangent Y} (hκ : IsObstructionWithin he u q T γ κ) (hv : IsTangentAlong e γ v)
    (hT : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (fun t => χ t • v t) ∈ T)
    (hL : IsSmoothTangentPath (linearisedFlow he u q γ v)) (t : ℝ) :
    HasDerivAt (fun t => tangentInner e (κ t) (v t))
      (tangentInner e (κ t) (linearisedFlow he u q γ v t)) t := by
  have hκ' := hκ.isTangentAlong.1
  refine hasDerivAt_of_integral
    ((contDiff_fieldInner he hκ'.1 hv.1.1).add (hκ'.2.mul hv.1.2))
    ((contDiff_fieldInner he hκ'.1 hL.1).add (hκ'.2.mul hL.2)).continuous (fun χ hχ hc => ?_) t
  obtain ⟨R, -, hR⟩ := hc.exists_pos_le_norm
  refine (integral_congr_ae (ae_of_all _ fun t => ?_)).trans
    (hκ.integral_eq_zero _ (hT χ hχ) (hv.smul hχ) ⟨R, fun t ht => by rw [hR t ht, zero_smul]⟩)
  simp only [linearisedFlow_smul γ hχ hv.1]
  rw [tangentInner_smul_add_smul he (isSmoothField_slice hκ'.1 t) (isSmoothField_slice hv.1.1 t)
    (isSmoothField_slice hL.1 t)]
  rfl

end MonopoleFloer
