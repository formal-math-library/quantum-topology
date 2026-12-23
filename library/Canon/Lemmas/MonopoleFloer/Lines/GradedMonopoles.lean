/-
Monopoles that have the degrees of their labels.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic

/-!
# Monopoles with the degrees of their labels

The sets of the pairs near the monopoles are labelled by generators with degrees. Monopoles have
degrees, too. We say what it means that these agree.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsGraded`: they agree for one generator.
-/

open MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The nondegenerate monopoles with the label `x`, for the one-form `w`, have the degrees of their
labels. -/
def IsGraded (D : SliceDatum) {Λ : Type*} {A : Λ → ℝ}
    (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) (w : D.Slice → Fin 3 → ℝ) (x : Λ) :
    Prop :=
  ∀ l, l.label = x → ∀ p ∈ lab l, (∃ h, (D.perturb (q := fun _ => (w, 0)) h).IsNondegenerate p) →
    D.HasDegree p l.degree

end FurtherProofs.MonopoleKnot.SliceDatum
