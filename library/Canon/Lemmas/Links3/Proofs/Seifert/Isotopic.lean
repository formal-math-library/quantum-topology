/-
Isotopic Seifert fibrations, in the proofs and officially.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Relation
import Canon.Published3.Seifert.Isotopic

/-!
# Isotopic Seifert fibrations

The proofs take the homeomorphism that carries one fibration to the other from the normal subgroup
of the homeomorphisms isotopic to the identity. This is the official relation.

## Main results

* `Published3.Links.isotopicTo_iff`
-/

namespace Published3.Links

open Manifold3

/-- **Isotopic Seifert fibrations.** -/
theorem isotopicTo_iff {M : Type*} [TopologicalSpace M] {S S' : SeifertFibration M} :
    S.IsotopicTo S' ↔ Seifert.IsIsotopic S S' :=
  ⟨fun ⟨h, hh, hS⟩ => ⟨h, (Homeomorph.mem_isotopicToOne.1 hh).symm, hS⟩,
    fun ⟨_, hh, hS⟩ => SeifertFibration.isotopicTo_of_isotopicThrough hh.symm hS⟩

end Published3.Links
