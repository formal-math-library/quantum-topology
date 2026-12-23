import Canon.Lemmas.MainEquivalence.Families.UnitActions
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Direct images along graphs and actions through the unit

Let `P ⊣ Γ` be inverse and direct image along the graph of a map, and let an algebra act on the
sheaves on the product through functions on the first factor. On direct images `Γ X` it acts
through `X`.

## Main results

* `SatakeTheory.CoarseFunctor.unitScalar_rightAdjoint`: the action on direct images.
* `CategoryTheory.Adjunction.exists_iso_of_square`: right adjoints along a square of equivalences.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- **Right adjoints along a square of equivalences**, on an object and its endomorphisms. -/
theorem CategoryTheory.Adjunction.exists_iso_of_square {C C' D D' : Type*} [Category* C]
    [Category* C'] [Category* D] [Category* D'] {E : C ≌ D} {E' : C' ≌ D'} {p : C ⥤ C'} {q : C' ⥤ C}
    (adj : p ⊣ q) {P : D ⥤ D'} {Q : D' ⥤ D} (adj' : P ⊣ Q) (s : p ⋙ E'.functor ≅ E.functor ⋙ P)
    {U : C'} {V : D'} (i : E'.functor.obj U ≅ V) :
    ∃ κ : E.inverse.obj (Q.obj V) ≅ q.obj U, ∀ (f : U ⟶ U) (g : V ⟶ V),
      E'.functor.map f ≫ i.hom = i.hom ≫ g →
        E.inverse.map (Q.map g) ≫ κ.hom = κ.hom ≫ q.map f := by
  let u : Q ⋙ E.inverse ≅ E'.inverse ⋙ q := (E.toAdjunction.comp adj').rightAdjointUniq
    ((adj.comp E'.toAdjunction).ofNatIsoLeft s)
  let j : E'.inverse.obj V ≅ U := E'.inverse.mapIso i.symm ≪≫ (E'.unitIso.app U).symm
  refine ⟨u.app V ≪≫ q.mapIso j, fun f g h => ?_⟩
  have h₁ : g ≫ i.inv = i.inv ≫ E'.functor.map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, i.hom_inv_id, Category.comp_id]
  have hj : E'.inverse.map g ≫ j.hom = j.hom ≫ f := by
    simp [j, ← Functor.map_comp_assoc, h₁]
  have h₃ : E.inverse.map (Q.map g) ≫ u.hom.app V = u.hom.app V ≫ q.map (E'.inverse.map g) :=
    u.hom.naturality g
  simp [reassoc_of% h₃, ← Functor.map_comp, hj]

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [Preadditive C] [Preadditive D]

/-- **Endomorphisms of the unit act on direct images** through the objects. -/
theorem unitScalar_rightAdjoint {P : D ⥤ C} [P.Monoidal] [P.Additive] {Γ : C ⥤ D} (adj : P ⊣ Γ)
    (a : End (𝟙_ D)) (X : C) :
    unitScalar a (Γ.obj X) = Γ.map (unitScalar (mapUnit P a) X) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [adj.homEquiv_counit, adj.homEquiv_counit, map_unitScalar]
  exact (comp_unitScalar _ _).symm.trans (adj.counit.naturality _).symm

/-- An idempotent equivalence keeps the endomorphisms of the unit. -/
theorem mapUnit_eq_self {E : C ⥤ C} [E.Monoidal] [E.Additive] [E.Faithful] (e : E ⋙ E ⟶ E)
    [NatTrans.IsMonoidal e] (a : End (𝟙_ C)) : mapUnit E a = a := by
  have h := mapUnit_mapUnit E e a
  have h₁ : Function.Injective (mapUnit E) := fun x y hxy => by
    rw [mapUnit_apply, mapUnit_apply, cancel_epi, cancel_mono] at hxy
    exact E.map_injective hxy
  exact h₁ h

end SatakeTheory.CoarseFunctor

end
