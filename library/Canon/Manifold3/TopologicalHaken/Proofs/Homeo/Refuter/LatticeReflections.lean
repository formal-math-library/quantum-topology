/-
The reflections listed at a lattice vertex of a splitting.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.AllMirrors
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMirrors
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.VertexMarks
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Reflections of lattice vertices

A stabiliser that is listed and acts as a lattice has a finite list of odd involutions that meets
each class of them.

## Main results

* `LowDimensionalTopology.Refuter.exists_reflectionList`
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {x : X}

/-- **A listed stabiliser that is a lattice has finitely many classes of odd involutions.** -/
theorem exists_reflectionList {K : Subgroup (stabilizer O x)} [K.Normal] [K.FiniteIndex]
    {ρ : stabilizer O x →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice (K.map ρ))
    (htrans : ∀ a, ∀ g ∈ cuspStab (K.map ρ) a, (∀ z, (a (g z)).height = (a z).height) →
      ∃ u, ∀ z, a (g z) = similarity 1 one_pos (.refl ℝ _) u (a z))
    {Q : Presentation} (φ : listedGroup Q ≃* stabilizer O x) :
    ∃ refl : List (stabilizer O x), refl.Pairwise (fun a b => ¬ IsConj a b) ∧
      (∀ r ∈ refl, r * r = 1 ∧ χ r ≠ 1) ∧
      ∀ g : stabilizer O x, g * g = 1 → χ g ≠ 1 → ∃ r ∈ refl, IsConj g r := by
  obtain ⟨k, D, hD⟩ := exists_certificate_of_listed hρ hΓ htrans φ
  obtain ⟨L, hne, hodd, hall⟩ :=
    hD.exists_mirror_list ((χ.comp (stabilizer O x).subtype).comp φ.toMonoidHom)
  refine ⟨L.map φ, ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (hne.imp ?_)
    intro a b hab hconj
    exact hab (by simpa using φ.symm.toMonoidHom.map_isConj hconj)
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    exact ⟨by rw [← map_mul, (hodd a ha).1, map_one], (hodd a ha).2⟩
  · intro g hg hχ
    obtain ⟨a, rfl⟩ := φ.surjective g
    obtain ⟨r, hr, hconj⟩ := hall a (φ.injective (by rw [map_mul, hg, map_one])) hχ
    exact ⟨φ r, List.mem_map_of_mem hr, φ.toMonoidHom.map_isConj hconj⟩

end LowDimensionalTopology.Refuter

end
