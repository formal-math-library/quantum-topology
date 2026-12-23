/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.LeastCoordinates
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Develops
import Canon.Lemmas.NormalSurfaces.Haken.Trace.NotSpherical
import Canon.Manifold3.Incompressible

/-!
# Least developing coordinates from a function in general position

A function in general position whose zeros are injective on fundamental groups and have an
obstructed homomorphism gives a developing state that is no union of spheres, and so least
developing coordinates.

* `NormalSurfaces.Haken.exists_isLeastDeveloping_of_position`: the coordinates.
-/

open TetrahedralGluing

namespace NormalSurfaces.Haken

/-- Loops of an injective set that are null in the space are null in the set. -/
theorem homotopic_refl_of_isPi1Injective {M : Type*} [TopologicalSpace M] {S : Set M}
    (h : Manifold3.IsPi1Injective S) (x : S) (γ : Path x x)
    (hγ : (γ.map continuous_subtype_val).Homotopic (Path.refl x.1)) :
    γ.Homotopic (Path.refl x) := by
  have e : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x
        (FundamentalGroup.fromPath ⟦γ⟧) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x
        (FundamentalGroup.fromPath ⟦Path.refl x⟧) := Quotient.sound hγ
  exact Quotient.exact (h x e)

/-- **Least developing coordinates exist** when some function in general position has zeros that
are injective on fundamental groups and have an obstructed homomorphism. -/
theorem exists_isLeastDeveloping_of_position {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hrev : g.HasNoReversedEdge) [PathConnectedSpace g.space]
    (hs : SemilocallySimplyConnected g.space) (x₀ : g.space) {f : g.space → ℝ}
    (hf : IsInGeneralPosition g f) [LocallyPathConnectedSpace {x : g.space | f x = 0}]
    (hinj : Manifold3.IsPi1Injective {x : g.space | f x = 0})
    (hob : HasObstructedHom {x : g.space | f x = 0}) :
    ∃ x, IsLeastDeveloping g (faceTranslation x₀) x := by
  obtain ⟨N, hN⟩ := exists_isFine hf
  have hinj' := homotopic_refl_of_isPi1Injective hinj
  exact exists_isLeastDeveloping hrev (isEdgePlaced_faceTranslation x₀) (traceState hf hN)
    (develops_traceState hf hN x₀ hs hinj') (not_isSpherical_traceState hf hN hs hinj' hob)

end NormalSurfaces.Haken
