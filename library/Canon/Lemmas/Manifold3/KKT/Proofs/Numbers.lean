/-
Existence and uniqueness of Pontryagin numbers of framings standard at infinity.
-/
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberUnique
import Canon.Lemmas.Manifold.Pontryagin.SphereFilling

/-!
# The Pontryagin number of a framing standard at infinity

A framing of the complement of a point of a closed oriented three-manifold which is standard at
infinity has exactly one Pontryagin number.

## Main results

* `Manifold.existsUnique_isAsymptoticFramingNumber`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Orientation (𝓡 3) M}
  {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A framing standard at infinity has exactly one Pontryagin number.** -/
theorem existsUnique_isAsymptoticFramingNumber (hs : IsStandardAtInfinity o e r τ) :
    ∃! p, IsAsymptoticFramingNumber o e r τ p := by
  have : Nonempty M := ⟨e 0⟩
  obtain ⟨ρ, h, e₀, φ₀, τ₀, τ₀', τ', h0, hr, he, hφ, hi, hrange, hglue, ht, hf, hf₀, hF, hfr,
    hF₀, hfr₀⟩ := hs.exists_fillings
  obtain ⟨q, hq⟩ := exists_isFramingNumber hF hfr
  obtain ⟨q₀, hq₀⟩ := exists_isFramingNumber hF₀ hfr₀
  refine existsUnique_of_exists_of_unique ⟨q - q₀, hs, ρ, h, e₀, φ₀, τ₀, τ₀', τ', q, q₀, h0, hr,
    he, hφ, hi, hrange, hglue, ht, hf, hf₀, hq, hq₀, rfl⟩ fun p p' hp hp' => hp.unique hp'

end Manifold

end
