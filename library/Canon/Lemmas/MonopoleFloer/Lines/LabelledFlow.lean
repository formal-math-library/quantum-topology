/-
Trajectories of monopole Floer theory whose ends have labels.
-/
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels

/-!
# Trajectories with labels

Clusters of stationary pairs have labels and degrees.  A trajectory leads from pairs with one label
to pairs with another one.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLabelledFlow D lab p E l m v`: the trajectory `v` leads
  from the label `l` to the label `m`.
-/

open Filter MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {Λ : Type*} {A : Λ → ℝ}
  (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))

/-- The path `v` is a trajectory for the perturbation `p` with energy at most `E`.  It leads from
pairs with the label `l` to pairs with the label `m`. -/
structure IsLabelledFlow (p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) (E : ℝ)
    (l m : GradedLabel A) (v : ℝ → MonopoleFloer.Field D.Slice) : Prop where
  isFlowOn : IsFlowOn D.isLocalFrameOn D.field (fun _ => p) univ v
  integral_le (a b : ℝ) : a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E
  eventually_atBot : ∀ᶠ t in atBot, v t ∈ lab l
  eventually_atTop : ∀ᶠ t in atTop, v t ∈ lab m

end FurtherProofs.MonopoleKnot.SliceDatum
