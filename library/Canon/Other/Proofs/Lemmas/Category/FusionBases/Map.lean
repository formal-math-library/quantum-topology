import Canon.Other.Proofs.Lemmas.Category.FusionBases.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Bases of fusion spaces along monoidal equivalences

A linear monoidal equivalence carries bases of fusion spaces to bases with the same 6j-symbols.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.FusionBases

universe v v' u u' w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {L : Type w} {fusion : L → L → Finset L} {unit : L} (B : FusionBases k C fusion unit)
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.IsEquivalence]

omit [MonoidalCategory D] [F.Monoidal] in
theorem isSplittingFamily_map : IsSplittingFamily k fun x => F.obj (B.obj x) where
  eq_zero i j hij f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    simp [B.isSplittingFamily.eq_zero i j hij g]
  exists_smul i f := by
    obtain ⟨g, rfl⟩ := F.map_surjective f
    obtain ⟨c, rfl⟩ := B.isSplittingFamily.exists_smul i g
    exact ⟨c, by simp⟩
  id_ne_zero i h := B.isSplittingFamily.id_ne_zero i (F.map_injective (by simp [h]))
  id_mem_span Y := by
    refine id_mem_span_of_retract (F.objObjPreimageIso Y).inv (F.objObjPreimageIso Y).hom
      (Iso.inv_hom_id _) ?_
    exact id_mem_span_map F B.obj (X := F.objPreimage Y) ⊥ (by simp)
      (by simpa using B.isSplittingFamily.id_mem_span (F.objPreimage Y))

/-- The bases carried along a linear monoidal equivalence. -/
@[simps obj incl proj unitIso]
def map : FusionBases k D fusion unit where
  obj x := F.obj (B.obj x)
  incl x y z := F.map (B.incl x y z) ≫ δ F (B.obj x) (B.obj y)
  proj x y z := μ F (B.obj x) (B.obj y) ≫ F.map (B.proj x y z)
  isSplittingFamily := B.isSplittingFamily_map F
  incl_proj x y z hz := by
    simp [← F.map_comp, B.incl_proj x y z hz]
  total x y := by
    simp only [Category.assoc, ← F.map_comp_assoc]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← F.map_sum, B.total]
    simp
  unitIso := F.mapIso B.unitIso ≪≫ (Functor.Monoidal.εIso F).symm
  incl_unit_left x := by
    rw [← F.map_id (B.obj x), ← B.incl_unit_left x]
    simp only [F.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.εIso_inv, comp_whiskerRight]
  incl_unit_right x := by
    rw [← F.map_id (B.obj x), ← B.incl_unit_right x]
    simp only [F.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_rightUnitor,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.εIso_inv, whiskerLeft_comp]

variable [MonoidalPreadditive C] [MonoidalPreadditive D]

theorem symbol_map (x y z w p q : L) :
    (B.map F).symbol x y z w p q = B.symbol x y z w p q := by
  by_cases h : q ∈ fusion y z ∧ w ∈ fusion x q
  · refine (B.map F).isSplittingFamily.eq_of_smul_id_eq (i := w) ?_
    refine ((B.map F).inclLeft_projRight h.1 h.2).symm.trans ?_
    have e := congrArg F.map (B.inclLeft_projRight (p := p) h.1 h.2)
    simp only [Functor.map_smul, F.map_id] at e
    refine Eq.trans ?_ e
    simp only [inclLeft, projRight, map, F.map_comp, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator, comp_whiskerRight,
      whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  · rw [B.symbol_eq_zero _ _ _ _ _ _ fun e => h e.2.2,
      (B.map F).symbol_eq_zero _ _ _ _ _ _ fun e => h e.2.2]

end Canon.FusionBases
