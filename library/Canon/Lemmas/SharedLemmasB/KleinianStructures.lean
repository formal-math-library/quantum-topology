/-
Torsion-free Kleinian groups and oriented complete hyperbolic structures.
-/
import Canon.Hyperbolic.BlochInvariant

/-!
# Kleinian groups of complete hyperbolic structures

A complete hyperbolic structure on a space, `Hyperbolic.CompleteStructure`, has a group of
isometries that may reverse orientation. The structures that are oriented are those whose group is
a torsion-free Kleinian group, `FiniteTypeFoundations.IsTorsionFreeKleinian`.

## Main results

* `SharedLemmasB.KleinianStructures.isOriented_iff`: the group of an oriented structure.
* `SharedLemmasB.KleinianStructures.isTorsionFreeKleinian_iff_exists`: the torsion-free Kleinian
  groups are the groups of the oriented structures on their orbit spaces.
-/

namespace SharedLemmasB.KleinianStructures

open Hyperbolic FiniteTypeFoundations

/-- A complete hyperbolic structure is oriented if and only if its group is torsion-free
Kleinian. -/
theorem isOriented_iff {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) :
    S.IsOriented ↔ IsTorsionFreeKleinian S.Γ :=
  ⟨fun h => ⟨h, S.free, S.properlyDiscontinuous⟩, fun h => h.le_range⟩

/-- A group of isometries is torsion-free Kleinian if and only if it is the group of an oriented
complete hyperbolic structure on its orbit space. -/
theorem isTorsionFreeKleinian_iff_exists (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    IsTorsionFreeKleinian Γ ↔
      ∃ S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace),
        S.Γ = Γ ∧ S.IsOriented :=
  ⟨fun h => ⟨⟨Γ, h.free, h.properlyDiscontinuous, Homeomorph.refl _⟩, rfl, h.le_range⟩,
    fun ⟨S, e, h⟩ => e ▸ (isOriented_iff S).1 h⟩

end SharedLemmasB.KleinianStructures
