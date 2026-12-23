import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Universal arrows and shifts

An arrow from a value of a functor is universal if all arrows from values to its target factor
through it by unique morphisms.  If the functor commutes with shifts, universal arrows stay
universal after shifts.  Morphisms out of their sources that have a retraction after the functor
have one.

## Main results

* `SatakeTheory.isSplitMono_of_universal`, `SatakeTheory.bijective_shift_of_universal`
-/

open CategoryTheory

namespace SatakeTheory

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) {x : C} {y : D} {e : L.obj x ⟶ y}

/-- Morphisms with a retraction after the functor have one. -/
theorem isSplitMono_of_universal (he : ∀ z, Function.Bijective fun f : z ⟶ x => L.map f ≫ e)
    {x' : C} (m : x ⟶ x') [IsSplitMono (L.map m)] : IsSplitMono m := by
  obtain ⟨r, hr⟩ := (he x').2 (retraction (L.map m) ≫ e)
  refine ⟨⟨r, (he x).1 ?_⟩⟩
  simp only [L.map_comp, Category.assoc, L.map_id, Category.id_comp] at hr ⊢
  rw [hr, IsSplitMono.id_assoc]

/-- Shifts of universal arrows are universal. -/
theorem bijective_shift_of_universal {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A]
    [L.CommShift A] (he : ∀ z, Function.Bijective fun f : z ⟶ x => L.map f ≫ e) (n : A) (z : C) :
    Function.Bijective fun f : z ⟶ x⟦n⟧ => L.map f ≫ (L.commShiftIso n).hom.app x ≫ e⟦n⟧' := by
  obtain ⟨w, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := shiftFunctor C n) z
  have key : ∀ g : w ⟶ x, L.map (i.inv ≫ g⟦n⟧' ) ≫ (L.commShiftIso n).hom.app x ≫ e⟦n⟧' =
      L.map i.inv ≫ (L.commShiftIso n).hom.app w ≫ (L.map g ≫ e)⟦n⟧' := fun g => by
    simp
  have ha : Function.Bijective fun g : w ⟶ x => i.inv ≫ g⟦n⟧' :=
    i.homFromEquiv.bijective.comp ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective w x)
  refine (Function.Bijective.of_comp_iff _ ha).1 ((congrArg Function.Bijective (funext key)).mpr ?_)
  exact (L.mapIso i).homFromEquiv.bijective.comp
    (((L.commShiftIso n).app w).symm.homFromEquiv.bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).map_bijective _ _).comp (he w)))

end SatakeTheory
