/-
Moves that carry roots along keep them spherical.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.VertexRemoval

/-!
# Spherical roots

A step of rooted gluings keeps the deficit at every root, so the roots are all spherical before it
exactly when they are all spherical after it.

## Main results

* `NormalSurfaces.rootsSpherical_iff`: equivalent rooted gluings.
-/

open Equiv TetrahedralGluing

namespace NormalSurfaces

/-- All roots are spherical. -/
def RootsSpherical (X : Rooted) : Prop :=
  ∀ r ∈ X.2.2, X.2.1.IsSphericalVertex r

/-- A rooted step keeps spherical roots spherical, in both directions. -/
theorem rootsSpherical_iff_of_step {X Y : Rooted} (h : RootedStep X Y)
    (hX : X.2.1.IsRooted X.2.2) : RootsSpherical X ↔ RootsSpherical Y := by
  cases h with
  | @relabel σ σ' K S e π =>
    have : Finite σ := hX.finite
    let := Fintype.ofFinite σ
    let := Fintype.ofEquiv σ e
    simp only [RootsSpherical, Set.forall_mem_image, isSphericalVertex_iff_deficit, deficit_relabel]
  | @move τ C S =>
    have : Finite (τ ⊕ Fin 2) := hX.finite
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 2))
    let := Fintype.ofFinite τ
    simp only [RootsSpherical, Set.forall_mem_image, isSphericalVertex_iff_deficit]
    exact forall₂_congr fun r hr => by
      rw [Patch.bipyramidTally.deficit_oldClass C rfl Patch.bipyramidTally_surplus r
        (hX.isVertex r hr)]
  | @cone τ _ C S =>
    have : Finite (τ ⊕ Fin 1) := hX.finite
    have : Finite τ := Finite.of_injective _ (Sum.inl_injective (β := Fin 1))
    let := Fintype.ofFinite τ
    simp only [RootsSpherical, Set.forall_mem_image, isSphericalVertex_iff_deficit]
    exact forall₂_congr fun r hr => by
      rw [Patch.coneTally.deficit_oldClass C rfl Patch.coneTally_surplus r (hX.isVertex r hr)]

/-- Equivalent rooted gluings have all roots spherical together. -/
theorem rootsSpherical_iff {X Y : Rooted} (h : RootedEquivalent X Y)
    (hX : X.2.1.IsRooted X.2.2) : RootsSpherical X ↔ RootsSpherical Y := by
  induction h with
  | rel X Y h => exact rootsSpherical_iff_of_step h hX
  | refl => rfl
  | symm X Y h ih => exact (ih ((RootedEquivalent.isRooted_iff h).2 hX)).symm
  | trans X Y Z h _ ih ih' => exact (ih hX).trans (ih' ((RootedEquivalent.isRooted_iff h).1 hX))

end NormalSurfaces
