/-
Stationary pairs near a generator, and sections with the zeros of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLabel

/-!
# Sections with the zeros of a generator

A generator `[y, k]` of the Floer complex of a Heegaard diagram stands for a stationary solution on
the manifold, whose zeros are the lines of the points of the tuple `y` and `k` times the short orbit.
We describe the sections of the line bundle of an exact field with these zeros.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.HasLabel`: stationary pairs near a generator.
* `SeibergWitten.HeegaardPlug.PlugField.IsLabelSection`: sections with the zeros of a generator.
-/

open Complex Filter Manifold Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L)

/-- All paths whose spinors are near the one of the stationary pair `x` are near the generator
`[y, k]`. The spinors belong to the unit field `n`. -/
def HasLabel (n : M → Fin 3 → ℝ) (ε : ℝ) (y : SymmetricProductSpace S g) (k : ℕ)
    (x : MonopoleFloer.Field M) : Prop :=
  ∀ (P : PathSequence o) (m : ℕ) (s : ℝ), P.field m = F.toExactField → P.direction = n →
    MonopoleFloer.IsSmoothFamily (P.path m) →
    (∀ t, |t - s| ≤ 1 → ∀ z, ‖(P.path m t).2 z - x.2 z‖ ≤ 1 / 16) → IsNearLabel P F ε y k m s

/-- The section `σ` of the line bundle of the exact field `G` vanishes along the lines of the points
of the tuple `y` and, if `k` is not zero, along the short orbit. On the screen it has no other zeros,
and these have the orders one and `k` for the complex structure of the field. -/
structure IsLabelSection (G : ExactField o) (n : M → Fin 3 → ℝ) (y : SymmetricProductSpace S g)
    (k : ℕ) (σ : M → ℍ[ℝ]) : Prop where
  continuousAt (z : M) (hz : G.field z ≠ 0) : ContinuousAt σ z
  imQ_mul (z : M) (hz : z ∈ F.screen) : imQ (G.field z) * σ z = σ z * imQ (n z)
  eq_zero (γ : ℝ → M) (hγ : G.IsTrajectory γ)
    (h : (∃ p ∈ points y, F.page (p, 3 / 2) ∈ range γ) ∨ k ≠ 0 ∧ F.winding (γ 0) = 0) : σ (γ 0) = 0
  winding_eq_zero_or (z : M) (hz : z ∈ F.screen) (h : σ z = 0) :
    F.winding z = 0 ∨ ∃ p ∈ points y, ∃ t ∈ Ioo 1 2, z = F.page (p, t)
  exists_page (p : S) (hp : p ∈ points y) : ∃ f : ℂ → ℍ[ℝ], ContinuousAt f 0 ∧ f 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝 0, let z := F.page ((chartAt ℂ p).symm (chartAt ℂ p p + w), 3 / 2)
      σ z = spinorSMul (n z) w (f w)
  exists_short : ∃ f : ℂ → ℍ[ℝ], ContinuousAt f 0 ∧ f 0 ≠ 0 ∧ ∀ᶠ w in 𝓝 0,
    σ (F.short (0, w)) = spinorSMul (n (F.short (0, w))) (w ^ k) (f w)

end SeibergWitten.HeegaardPlug.PlugField
