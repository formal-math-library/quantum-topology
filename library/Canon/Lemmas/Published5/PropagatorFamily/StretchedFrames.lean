/-
Framings of the three-sphere that do not depend smoothly on the time.
-/
import Canon.Lemmas.Published5.PropagatorFamily.TurnedFrames
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stretched frames

The frame of translations of the three-sphere, divided at the point `x` and the time `t` by the
positive number `exp (ψ(x) ∫₀ᵗ |s| ds)`, is standard at infinity and smooth at each time, but it
does not depend smoothly on the time.

## Main definitions

* `Published5.stretchedFrame t`: the stretched frame.

## Main results

* `Published5.not_contMDiffOn_stretchedFrame`: its dependence on the time is not smooth.
* `Published5.framedDirection_stretchedFrame`: a direction read in it is a positive multiple of the
  one read in the frame of translations.
-/

open Set Filter Module Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The integral of the absolute value. -/
def absIntegral (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, |s|

/-- Its derivative is the absolute value. -/
theorem hasDerivAt_absIntegral (t : ℝ) : HasDerivAt absIntegral |t| t :=
  (continuous_abs.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- It is not smooth. -/
theorem not_contDiffAt_absIntegral : ¬ ContDiffAt ℝ ∞ absIntegral 0 := fun h => by
  have h₁ : ContDiffAt ℝ ∞ (deriv absIntegral) 0 := h.derivWithin (by simp)
  rw [show deriv absIntegral = abs from funext fun t => (hasDerivAt_absIntegral t).deriv] at h₁
  exact not_differentiableAt_abs_zero (h₁.differentiableAt (by simp))

/-- The factor at a time and a point. -/
def stretch (t : ℝ) (p : S) : ℝ := Real.exp (absIntegral t * hill p)

/-- The frame of translations, divided by the factor. -/
def stretchedFrame (t : ℝ) : (p : S) → E ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  frameMul sphereFrame fun p => (stretch t p)⁻¹ • (1 : E →L[ℝ] E)

/-- A positive multiple of the identity preserves the orientation. -/
theorem det_stretch_pos (t : ℝ) (p : S) : 0 < ((stretch t p)⁻¹ • (1 : E →L[ℝ] E)).det := by
  show 0 < LinearMap.det ((stretch t p)⁻¹ • (1 : E →ₗ[ℝ] E))
  rw [LinearMap.det_smul, map_one, mul_one]
  exact pow_pos (inv_pos.2 (Real.exp_pos _)) _

/-- The stretched frames are standard at infinity. -/
theorem isStandardAtInfinity_stretchedFrame (t : ℝ) :
    IsStandardAtInfinity PropagatorWitnesses.orientation end₃ 1 (stretchedFrame t) := by
  refine isStandardAtInfinity_frameMul sphereFrame_isStandardAtInfinity ?_ (det_stretch_pos t)
    fun w hw => ?_
  · have h : ContDiff ℝ ∞ fun x : ℝ => (Real.exp (absIntegral t * x))⁻¹ • (1 : E →L[ℝ] E) :=
      ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).inv
        fun x => (Real.exp_pos _).ne').smul contDiff_const
    exact h.comp_contMDiff contMDiff_hill
  · simp [stretch, hill_end₃ hw]

/-- The stretched frame on a vector. -/
theorem stretchedFrame_apply (t : ℝ) (p : S) (v : E) :
    stretchedFrame t p v = (stretch t p)⁻¹ • v :=
  frameMul_apply _ _ (bijective_of_det_pos (by exact det_stretch_pos t p)) v

/-- The coordinates of a vector in the stretched frame. -/
theorem framedDirection_stretchedFrame (t : ℝ) (x₀ : S) (w : E × E) :
    framedDirection x₀ (stretchedFrame t) w =
      stretch t ((extChartAt (𝓡 3) x₀).symm w.1) • framedDirection x₀ sphereFrame w := by
  refine (stretchedFrame t _).symm_apply_eq.2 ((stretchedFrame_apply t _ _).trans ?_).symm
  exact inv_smul_smul₀ (Real.exp_pos _).ne' _

/-- The stretched frames do not depend smoothly on the time. -/
theorem not_contMDiffOn_stretchedFrame (i : Fin 3) :
    ¬ ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞
      (fun q : ℝ × S =>
        (⟨q.2, stretchedFrame q.1 q.2 (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) S))
      {q | q.2 ≠ end₃ 0} := fun h => by
  have hU : IsOpen {q : ℝ × S | q.2 ≠ end₃ 0} := isOpen_compl_singleton.preimage continuous_snd
  have h0 : ((0 : ℝ), ((0 : E) : S)) ∈ {q : ℝ × S | q.2 ≠ end₃ 0} := by
    rw [PropagatorWitnesses.end₃_zero]
    exact OnePoint.coe_ne_infty _
  have h₁ := (Bundle.contMDiffAt_totalSpace.1 ((h _ h0).contMDiffAt (hU.mem_nhds h0))).2
  have h₂ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun t : ℝ => (t, ((0 : E) : S))) 0 :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h₃ : ContDiffAt ℝ ∞ (fun t => (stretch t ((0 : E) : S))⁻¹ • (EuclideanSpace.single i 1 : E))
      0 := by
    refine (contMDiffAt_iff_contDiffAt.1 (h₁.comp (0 : ℝ) h₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply, TangentBundle.trivializationAt_apply]
    exact ((DFunLike.congr_fun (PropagatorWitnesses.tangentCoordChange_coe 0 0 0) _).trans
      (stretchedFrame_apply t _ _)).symm
  have h₄ := ((contDiffAt_piLp_apply (p := 2) (i := i)).comp (0 : ℝ) h₃).log
    (by simp [stretch])
  refine not_contDiffAt_absIntegral
    (h₄.neg.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  simp [stretch, show hill ((0 : E) : S) = 1 from bump_zero]

end Published5
