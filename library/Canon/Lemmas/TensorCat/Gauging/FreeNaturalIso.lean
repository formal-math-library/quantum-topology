/-
Naturality of the free module functor in a functor over the representations of a group.
-/
import Canon.Lemmas.TensorCat.Gauging.FreeNaturalCompare
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariant
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap

/-!
# Free modules and pushing forward

Let `P : AlgebraMap F T T'`.  The comparisons `A' ⊗ F X ≅ F (A ⊗ X)` form an isomorphism of
`F` followed by the free modules over `A'` with the free modules over `A` followed by pushing
forward.  It commutes with the translations, so it lifts to the equivariant modules, and it is
monoidal when pushing forward is monoidal over the projections.

## Main definitions

* `TensorCat.Gauging.AlgebraMap.freeMapIso`: the isomorphism on modules.
* `TensorCat.Gauging.AlgebraMap.freeEquivariantMapIso`: the isomorphism on equivariant modules.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonObj

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] {F : D ⥤ D'} [F.Monoidal]
  {T : CentralFunctor (Rep.FinDim k G) D} {T' : CentralFunctor (Rep.FinDim k G) D'}
  (P : AlgebraMap F T T')

namespace AlgebraMap

/-- The comparison of free modules as a morphism of modules. -/
def freeMapHom (X : D) : (freeModule T').obj (F.obj X) ⟶ P.mapMod.obj ((freeModule T).obj X) :=
  Mod.Hom.mk' (P.freeCompare X).hom (by
    change ((α_ _ _ _).inv ≫ μ[T'.regularAlgebra.X] ▷ F.obj X) ≫ (P.freeCompare X).hom = _
    rw [Category.assoc]
    exact P.freeCompare_smul X)

/-- The comparison of free modules is invertible. -/
instance isIso_freeMapHom (X : D) : IsIso (P.freeMapHom X) :=
  haveI : IsIso (P.freeMapHom X).hom := (P.freeCompare X).isIso_hom
  isIso_of_isIso_hom _

/-- The free modules commute with pushing forward. -/
def freeMapIso : F ⋙ freeModule T' ≅ freeModule T ⋙ P.mapMod :=
  NatIso.ofComponents (fun X => asIso (P.freeMapHom X))
    fun f => Mod.hom_ext _ _ (P.freeCompare_naturality f)

/-- The isomorphism carries the generating object to the generating object. -/
theorem freeUnit_freeMapIso (X : D) :
    freeUnit T'.regularAlgebra.X (F.obj X) ≫ (P.freeMapIso.hom.app X).hom =
      F.map (freeUnit T.regularAlgebra.X X) :=
  (Category.assoc _ _ _).trans (P.freeCompare_unit X)

/-- The isomorphism commutes with the translations. -/
theorem freeMapIso_translation (g : G) (X : D) :
    (T'.translationFunctor g).map (P.freeMapIso.hom.app X) ≫
        (P.mapTranslationIso g).inv.app ((freeModule T).obj X) ≫
          P.mapMod.map (freeTranslate T g X).hom =
      (freeTranslate T' g (F.obj X)).hom ≫ P.freeMapIso.hom.app X := by
  refine freeTranslate_hom_ext T' ?_
  change freeUnit T'.regularAlgebra.X (F.obj X) ≫ (P.freeMapIso.hom.app X).hom ≫ 𝟙 _ ≫
      F.map (freeTranslate T g X).hom.hom =
    freeUnit T'.regularAlgebra.X (F.obj X) ≫ (freeTranslate T' g (F.obj X)).hom.hom ≫
      (P.freeMapIso.hom.app X).hom
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  rw [freeUnit_freeTranslate, freeUnit_freeMapIso]
  erw [Category.id_comp, ← F.map_comp, freeUnit_freeTranslate]
  exact (P.freeUnit_freeMapIso X).symm

section Equivariant

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable [IsIdempotentComplete D] [IsIdempotentComplete D']

/-- The comparison with the translations, between the actions on the two de-equivariantizations. -/
abbrev mapActionIso (g : G) :
    T.deEquivAction.F g ⋙ P.mapMod ≅ P.mapMod ⋙ T'.deEquivAction.F g :=
  P.mapTranslationIso g

/-- The comparisons with the translations respect the compositions of the translations. -/
theorem compatibleWithγ_mapTranslationIso :
    Equivariant.CompatibleWithγ (T := T.deEquivAction) (T' := T'.deEquivAction) P.mapMod
      P.mapActionIso := fun g h M => by
  refine Mod.hom_ext _ _ ?_
  change 𝟙 (F.obj M.X) ≫ 𝟙 (F.obj M.X) ≫ 𝟙 (F.obj M.X) = F.map (𝟙 M.X) ≫ 𝟙 (F.obj M.X)
  simp

/-- The free equivariant modules commute with pushing forward. -/
def freeEquivariantMapIso :
    F ⋙ freeEquivariant T' ≅
      freeEquivariant T ⋙ Equivariant.mapFunctor P.compatibleWithγ_mapTranslationIso :=
  NatIso.ofComponents
    (fun X => Equivariant.isoMk (X := freeEquivariantObj T' (F.obj X))
      (Y := Equivariant.mapObj P.compatibleWithγ_mapTranslationIso (freeEquivariantObj T X))
      (P.freeMapIso.app X) fun g => P.freeMapIso_translation g X)
    fun f => Equivariant.hom_ext (P.freeMapIso.hom.naturality f)

end Equivariant

end AlgebraMap

end TensorCat.Gauging
