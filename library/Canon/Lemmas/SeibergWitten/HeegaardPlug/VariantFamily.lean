/-
Smooth families of variants of the field of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Variant

/-!
# Families of variants

Variants of the field of a plug may depend smoothly on the points of a vector space.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsVariantFamily`
-/

open Manifold
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The exact fields `K p` are variants of the field of the plug, and they depend smoothly on the
points `p` of `V`. Along smooth curves they form mild paths. -/
structure PlugField.IsVariantFamily {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : PlugField o ι a b c thin T L) (A : Set M) (E μ : ℝ) (K : V → ExactField o) : Prop where
  isVariant (p : V) : F.IsVariant A (K p) E μ
  contMDiff_frame (i j : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : V × M => frameMatrix F.isFrame (K p.1).frame p.2 i j
  contMDiff_form (i : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
    fun p : V × M => (K p.1).form p.2 fun _ => F.frame i p.2
  isMildPath {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) : IsMildPath (K ∘ γ)

end SeibergWitten.HeegaardPlug
