import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConeSwap
import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# Cones of maps between functors to complexes

A natural transformation `t` between additive endofunctors of a category sends every complex over
this category to the mapping cone of its values. This operation commutes with the mapping cones of
maps between functors to complexes, and with shifts.

## Main definitions and results

* `WebsterWilliamson.coneFunctorIso`: isomorphic maps of functors have isomorphic cones.
* `WebsterWilliamson.letterFunctor t`: the operation on complexes.
* `WebsterWilliamson.coneLetterIso`, `WebsterWilliamson.shiftLetterIso`: it commutes with cones and
  with shifts.
* `WebsterWilliamson.singleLetterIso`: its value at a complex with one term.
* `WebsterWilliamson.coneShiftIso`: cones commute with shifts.
-/

open CategoryTheory Limits CochainComplex.HomComplex StatementNotions.WebsterWilliamson
open CochainComplex hiding shiftFunctor

noncomputable section

namespace WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] [Preadditive D] [HasBinaryBiproducts D]

section Iso

variable {F G F' G' : C ⥤ CochainComplex D ℤ} {φ : F ⟶ G} {φ' : F' ⟶ G'}

/-- The map between the cones of the rows of a commutative square of functors. -/
def coneFunctorMap (α : F ⟶ F') (β : G ⟶ G') (h : ∀ E, φ.app E ≫ β.app E = α.app E ≫ φ'.app E) :
    coneFunctor φ ⟶ coneFunctor φ' where
  app E := mappingCone.map _ _ (α.app E) (β.app E) (h E)
  naturality E E' f := by
    refine (mappingCone.map_comp _ _ _ _ _ (φ.naturality f).symm _ _ (h E')).symm.trans
      (Eq.trans ?_ (mappingCone.map_comp _ _ _ _ _ (h E) _ _ (φ'.naturality f).symm))
    simp only [NatTrans.naturality]

/-- Isomorphic maps of functors have isomorphic cones. -/
def coneFunctorIso (α : F ≅ F') (β : G ≅ G')
    (h : ∀ E, φ.app E ≫ β.hom.app E = α.hom.app E ≫ φ'.app E) : coneFunctor φ ≅ coneFunctor φ' :=
  have h' (E : C) : φ'.app E ≫ β.inv.app E = α.inv.app E ≫ φ.app E := by
    rw [← cancel_mono (β.hom.app E), Category.assoc, Category.assoc, h]
    simp
  { hom := coneFunctorMap α.hom β.hom h
    inv := coneFunctorMap α.inv β.inv h'
    hom_inv_id := by
      ext1; funext E
      refine (mappingCone.map_comp _ _ _ _ _ (h E) _ _ (h' E)).symm.trans ?_
      simp only [Iso.hom_inv_id_app]
      exact mappingCone.map_id _
    inv_hom_id := by
      ext1; funext E
      refine (mappingCone.map_comp _ _ _ _ _ (h' E) _ _ (h E)).symm.trans ?_
      simp only [Iso.inv_hom_id_app]
      exact mappingCone.map_id _ }

end Iso

set_option backward.isDefEq.respectTransparency false in
theorem map_shiftIso_inv {K L K' L' : CochainComplex D ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L') (f : K ⟶ K')
    (g : L ⟶ L') (h : φ ≫ g = f ≫ φ') (n : ℤ) :
    mappingCone.map _ _ ((shiftFunctor _ n).map f) ((shiftFunctor _ n).map g)
        (by rw [← Functor.map_comp, h, Functor.map_comp]) ≫ (mappingCone.shiftIso φ' n).inv =
      (mappingCone.shiftIso φ n).inv ≫ (shiftFunctor _ n).map (mappingCone.map φ φ' f g h) := by
  ext p
  rw [mappingCone.ext_from_iff _ (p + 1) p rfl]
  simp [mappingCone.shiftIso, mappingCone.map, Cochain.shift_v']

/-- Cones commute with shifts. -/
def coneShiftIso {F G : C ⥤ CochainComplex D ℤ} (φ : F ⟶ G) (n : ℤ) :
    coneFunctor (Functor.whiskerRight φ (shiftFunctor _ n)) ≅ coneFunctor φ ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun E ↦ (mappingCone.shiftIso (φ.app E) n).symm) fun f ↦
    map_shiftIso_inv _ _ _ _ (φ.naturality f).symm n

variable {a b : D ⥤ D}

omit [Preadditive D] [HasBinaryBiproducts D] in
theorem naturality_iso (t : a ⟶ b) {X E Y Z : D} (e : X ⟶ E) (i : Y ≅ a.obj E) (j : b.obj E ⟶ Z) :
    t.app X ≫ b.map e ≫ j = (a.map e ≫ i.inv) ≫ i.hom ≫ t.app E ≫ j := by
  simp

variable [a.Additive] [b.Additive] (t : a ⟶ b)

/-- The operation on complexes that sends `K` to the mapping cone of `t` at `K`. -/
abbrev letterFunctor : CochainComplex D ℤ ⥤ CochainComplex D ℤ :=
  coneFunctor (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ))

/-- The operation of a natural transformation commutes with cones. -/
def coneLetterIso {F G : C ⥤ CochainComplex D ℤ} (φ : F ⟶ G) :
    coneFunctor (Functor.whiskerRight φ (letterFunctor t)) ≅ coneFunctor φ ⋙ letterFunctor t :=
  NatIso.ofComponents (fun E ↦ @asIso _ _ _ _ (swapMap t (φ.app E)) (isIso_swapMap t (φ.app E)))
    (fun f ↦ swapMap_naturality t _ _ _ _ (φ.naturality f).symm)

/-- The operation of a natural transformation commutes with shifts. -/
def shiftLetterIso (n : ℤ) :
    shiftFunctor _ n ⋙ letterFunctor t ≅ letterFunctor t ⋙ shiftFunctor _ n :=
  coneFunctorIso (φ := Functor.whiskerLeft (shiftFunctor _ n)
      (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)))
    ((a.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n)
    ((b.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n) (fun K ↦ by
      ext i
      simp
      exact (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    coneShiftIso (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)) n

/-- The operation of a natural transformation on complexes with one term. -/
def singleLetterIso [HasZeroObject D] :
    coneFunctor (Functor.whiskerRight t (HomologicalComplex.single D (ComplexShape.up ℤ) 0)) ≅
      HomologicalComplex.single D (ComplexShape.up ℤ) 0 ⋙ letterFunctor t :=
  (coneFunctorIso (φ := Functor.whiskerLeft (HomologicalComplex.single D (ComplexShape.up ℤ) 0)
      (NatTrans.mapHomologicalComplex t (ComplexShape.up ℤ)))
    (HomologicalComplex.singleMapHomologicalComplex a (ComplexShape.up ℤ) 0)
    (HomologicalComplex.singleMapHomologicalComplex b (ComplexShape.up ℤ) 0) (fun E ↦ by
      ext i
      by_cases h : i = 0
      · subst h
        simp only [Functor.whiskerLeft_app, HomologicalComplex.comp_f,
          NatTrans.mapHomologicalComplex_app_f, Functor.whiskerRight_app,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.single_map_f_self]
        exact naturality_iso t _ _ _
      · simp [h]
        exact comp_zero)).symm

end WebsterWilliamson
