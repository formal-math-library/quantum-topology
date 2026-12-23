/-
The signed length of an arc of a punctured surface depends only on its isotopy class.
-/
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap
import Canon.Teichmuller.IdealArc

/-!
# Signed lengths of isotopy classes of arcs

Equal isotopy classes of arcs are isotopic subsets, and the signed length of an arc depends only
on its class.

## Main results

* `Teichmuller.IsotopyClass.isotopicArcs_of_mk_eq`: equal classes are isotopic subsets.
* `Teichmuller.DecoratedSpace.signedLength_eq_of_mk_eq`: the length of a class.
-/

open Topology Filter Set UpperHalfPlane

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- Equal classes of subsets are isotopic subsets. -/
theorem IsotopyClass.isotopicArcs_of_mk_eq {A B : Set S} (h : IsotopyClass.mk A = IsotopyClass.mk B) :
    IsotopicArcs A B := by
  have hr : Equivalence (IsotopicArcs (S := S)) := by
    refine ⟨fun A => ⟨Homeomorph.refl S, isotopicB_refl, image_id A⟩, ?_, ?_⟩
    · rintro A B ⟨k, hk, rfl⟩
      refine ⟨k.symm, isotopicB_symm_refl hk, ?_⟩
      rw [Set.image_image]
      simp
    · rintro A B C ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
      exact ⟨k.trans k', isotopicB_trans_refl hk hk', image_comp k' k A⟩
  have := Quot.eqvGen_exact h
  rwa [hr.eqvGen_iff] at this

/-- **The signed length of an arc depends only on its isotopy class.** -/
theorem DecoratedSpace.signedLength_eq_of_mk_eq (hS : Surface.IsPuncturedSurface ι g n)
    (x : DecoratedSpace ι) {A B : Set S} (h : IsotopyClass.mk A = IsotopyClass.mk B) :
    signedLength x A = signedLength x B := by
  obtain ⟨k, hk, rfl⟩ := IsotopyClass.isotopicArcs_of_mk_eq h
  conv_rhs => rw [← map_refl hS x, ← map_eq_of_isotopicB hS hk]
  rw [signedLength_map_image hS]

end Teichmuller
