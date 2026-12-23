/-
The symmetric angular form of an embedded manifold and the means of pull-backs with a bump.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.AngularFormPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GaugeFixing

/-!
# The symmetric angular form and the pull-backs with a bump

## Main result

* `StatementNotions.exists_symmetricAngularForm_eq`: the symmetric angular form of an embedded
  manifold is the mean of the pull-backs of the angular form made with a radial bump, up to a
  smooth form.
-/

open Manifold
open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- **The symmetric angular form is the mean of the pull-backs with a bump** up to a smooth form. -/
theorem exists_symmetricAngularForm_eq {n N : ℕ} {P : PolarisedManifold n}
    (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (ho : A.orientation = P.orientation)
    (hs : ∀ x, A.s x = 0) (hr : ∀ x y, ‖x‖ = ‖y‖ → A.g x = A.g y) :
    ∃ μ : P.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ ∧
      symmetricAngularForm A.e = meanPullback A A.e A.e + μ := by
  have hμ := isSmoothForm_innerPullback A
  refine ⟨(2⁻¹ : ℝ) • (innerPullback A + (-1 : ℝ) ^ (n + 1) • transposeForm (innerPullback A)),
    (hμ.add ((hμ.pullback contMDiff_swap).const_smul _)).const_smul _, ?_⟩
  have h : angularForm A.e = angularPullback A A.e A.e + innerPullback A :=
    funext (angularForm_eq A ho hs hr)
  rw [symmetricAngularForm, h, meanPullback, pullback_add, ← smul_add]
  refine congrArg _ ?_
  rw [smul_add]
  exact add_add_add_comm _ _ _ _

end StatementNotions
