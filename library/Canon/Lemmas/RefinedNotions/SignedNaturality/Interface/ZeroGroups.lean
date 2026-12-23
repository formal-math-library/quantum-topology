/-
The zero objects among groups with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.SignedGroups
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Zero objects

The zero objects of the category of homomorphisms modulo signs are the groups with one element.

## Main result

* `RefinedNotions.SignedNaturality.SignedGroup.isZero_iff_subsingleton`: zero objects.
-/

open CategoryTheory

universe u

namespace RefinedNotions.SignedNaturality.SignedGroup

/-- **The zero objects** are the groups with one element. -/
theorem isZero_iff_subsingleton {A : SignedGroup.{u}} :
    Limits.IsZero A ↔ Subsingleton A.carrier := by
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun x => ?_, fun _ => ?_⟩
  · obtain ⟨δ, hδ, e⟩ := homMk_eq_iff.1 (h.eq_of_src (homMk (AddMonoidHom.id A.carrier)
      A.isSigned_id) (homMk 0 fun _ _ => ⟨1, Submonoid.one_mem _, fun _ => map_zero _⟩))
    rw [← A.apply_apply δ hδ x]
    exact (congrArg δ (e x).symm).trans (map_zero δ)
  · refine ⟨fun B => ⟨⟨⟨homMk 0 fun _ _ => ⟨1, Submonoid.one_mem _, fun _ => map_zero _⟩⟩,
      fun φ => ?_⟩⟩, fun B => ⟨⟨⟨homMk 0 fun _ _ => ⟨1, Submonoid.one_mem _,
        fun _ => Subsingleton.elim (α := A.carrier) _ _⟩⟩, fun φ => ?_⟩⟩⟩
    · obtain ⟨f, hf, rfl⟩ := exists_homMk φ
      exact homMk_eq_iff.2 ⟨1, Submonoid.one_mem _, fun x => by
        rw [Subsingleton.elim x 0]
        exact (map_zero _).trans (map_zero f).symm⟩
    · obtain ⟨f, hf, rfl⟩ := exists_homMk φ
      exact homMk_eq_iff.2 ⟨1, Submonoid.one_mem _, fun _ => Subsingleton.elim _ _⟩

end RefinedNotions.SignedNaturality.SignedGroup
