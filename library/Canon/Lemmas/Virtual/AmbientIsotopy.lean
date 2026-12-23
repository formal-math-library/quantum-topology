/-
Isotopic links in a thickened surface are ambient isotopic.
-/
import Canon.Virtual.SurfaceIsotopy
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Virtual.SmoothIsotopyExtension

/-!
# Isotopy and ambient isotopy in a thickened surface

Isotopy of links in a thickened surface `S × [0, 1]` is defined by smooth families of links.  It is
the same as ambient isotopy: a smooth family of diffeomorphisms of the thickened surface, which
starts at the identity and does not move the points near the two ends, carries the one oriented
link to the other.

## Main results

* `Virtual.SurfaceLink.isIsotopic_iff_exists_ambientIsotopy`
-/

open Set
open scoped Manifold ContDiff

namespace Virtual.SurfaceLink

/-- **Isotopic means ambient isotopic.**  Two links in thickened surfaces are isotopic exactly when
they lie in the same thickened oriented surface and a smooth family of diffeomorphisms of it, which
starts at the identity and fixes all points near the two ends, carries the components of the first,
in some order, to those of the second. -/
theorem isIsotopic_iff_exists_ambientIsotopy (P Q : SurfaceLink) :
    P.IsIsotopic Q ↔ ∃ (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n)
      (h₁ : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
      (h₂ : ∀ x : P.S × unitInterval, ∃ i t, L i t ∈ connectedComponent x),
      Q = P.withLink L h₁ h₂ ∧ ∃ (σ : Equiv.Perm (Fin P.n))
        (ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
          (P.S × unitInterval)),
        ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
            (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2) ∧
          ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞ ∧
          (∀ i t, ψ 1 (P.link (σ i) t) = L i t) ∧
          ∃ δ > (0 : ℝ), ∀ u (p : P.S × unitInterval), (p.2 : ℝ) ∉ Ioo δ (1 - δ) → ψ u p = p := by
  constructor
  · rintro ⟨L, h₁, h₂, ⟨σ, h⟩, rfl⟩
    have : FiniteDimensional ℝ P.E :=
      Module.finite_of_finrank_pos (P.finrank_eq.symm ▸ Nat.zero_lt_two)
    exact ⟨L, h₁, h₂, rfl, σ, Knot.Link.exists_ambient_isotopy_of_isotopicB
      (L := P.link.reindex σ) (fun i t => P.mem_interior (σ i) t) h₁ h⟩
  · rintro ⟨L, h₁, h₂, rfl, σ, ψ, hψ, hψ0, hψ1, -⟩
    exact ⟨L, h₁, h₂, ⟨σ, Knot.Link.isotopic_of_smoothAmbientIsotopic
      ⟨inferInstance, inferInstance, ψ, hψ, hψ0, funext fun p => hψ1 p.1 p.2⟩⟩, rfl⟩

end Virtual.SurfaceLink
