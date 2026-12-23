import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopy of framed links is given by one smooth family

Smooth families of framed links can be inverted and, after their parameters have been made
constant near the junction, concatenated. So the relation of being joined by one family is an
equivalence and coincides with isotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Port

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a reparametrised curve. -/
lemma curveVelocity_comp {γ : ℝ → M} {h : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ (h t)) (hh : DifferentiableAt ℝ h t) :
    curveVelocity I (γ ∘ h) t = deriv h t • curveVelocity I γ (h t) := by
  rw [curveVelocity, mfderiv_comp t hγ hh.mdifferentiableAt]
  show mfderiv 𝓘(ℝ) I γ (h t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) h t (1 : ℝ)) = _
  have : mfderiv 𝓘(ℝ) 𝓘(ℝ) h t (1 : ℝ) = deriv h t • (show TangentSpace 𝓘(ℝ) (h t) from
      (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := h) (x := t)).trans (mul_one _).symm
  exact (congrArg _ this).trans (ContinuousLinearMap.map_smul _ _ _)

end Port
