/-
Labels of pairs of monopole Floer theory which do not rise along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Blends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points

/-!
# Labels of pairs

Clusters of stationary pairs have labels in an ordered set.  Labels that do not rise along the
trajectories of the perturbations of some data filter the complexes of these data.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsLabelling he u lab`: open sets of pairs with labels.
* `FurtherProofs.MonopoleKnot.KeepsLabels he u lab q B n ρ E`: the labels do not rise along the
  trajectories for blends of the perturbations `q i`.
-/

open Filter Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) {Λ : Type*} [Preorder Λ]
  (lab : Λ → Set (MonopoleFloer.Field Y))

/-- The sets `lab l` of pairs with the label `l` are open and disjoint, and gauge transformations
permute them and keep the order of the labels. -/
structure IsLabelling : Prop where
  exists_forall_mem {l : Λ} {x : MonopoleFloer.Field Y} : x ∈ lab l → IsSmoothField x →
    ∃ k, ∃ r > 0, ∀ y, IsSmoothField y → fieldNorm e k (y - x) < r → y ∈ lab l
  eq_of_mem {l m : Λ} {x : MonopoleFloer.Field Y} : x ∈ lab l → x ∈ lab m → l = m
  exists_gaugeField_mem {g : Y → ℂ} : g ∈ gaugeGroup Y → ∃ σ : Λ → Λ, Monotone σ ∧
    ∀ l, ∀ x ∈ lab l, IsSmoothField x → gaugeField he u g x ∈ lab (σ l)

variable {κ : Type*} [Fintype κ]

/-- The labels do not rise along the trajectories for blends of the perturbations `q i` whose energy
is at most `E`.  Stationary pairs of convex combinations which are limits of pairs with labels have
labels. -/
structure KeepsLabels (q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (B : ℕ → ℝ) (n : ℕ)
    (ρ E : ℝ) : Prop where
  exists_mem {w : κ → ℝ} {x : MonopoleFloer.Field Y} : (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    IsStationary he u (fun x => ∑ i, w i • q i x) x →
    (∀ k, ∀ r > 0, ∃ l, ∃ y ∈ lab l, IsSmoothField y ∧ fieldNorm e k (y - x) < r) → ∃ l, x ∈ lab l
  exists_le {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {z : ℝ → MonopoleFloer.Field Y} {l : Λ} : IsBlend e q B n ρ p → IsFlowOn he u p univ z →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
    (∀ᶠ t in atBot, z t ∈ lab l) → ∃ m ≤ l, ∀ᶠ t in atTop, z t ∈ lab m

end FurtherProofs.MonopoleKnot
