/-
Pushing modules forward as a functor of de-equivariantizations.
-/
import Canon.Lemmas.TensorCat.Gauging.ModuleMapCrossed
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage
import Canon.Lemmas.TensorCat.Gauging.FreeNaturalMonoidal
import Canon.Lemmas.TensorCat.Gauging.ModFusion
import Canon.Lemmas.TensorCat.Gauging.SemisimpleExact
import Canon.TensorCat.Gauging.CrossedFunctor

/-!
# Pushing modules forward is a functor of braided G-crossed categories

Let `F : D ⥤ D'` be a braided tensor functor and `P` a compatible isomorphism of the algebras of
two embeddings of the representations of a finite group.  Pushing modules forward is a functor
of the braided `G`-crossed de-equivariantizations.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

section Linear

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] [BraidedCategory D']
  [Preadditive D'] [MonoidalPreadditive D'] [Linear k D'] [MonoidalLinear k D']
  {F : D ⥤ D'} [F.Monoidal] {T : CentralFunctor (Rep.FinDim k G) D}
  {T' : CentralFunctor (Rep.FinDim k G) D'} (P : AlgebraMap F T T')

omit [BraidedCategory D] [BraidedCategory D'] [MonoidalLinear k D] [MonoidalLinear k D']
  [Linear k D] [Linear k D'] in
/-- Pushing modules forward is additive. -/
theorem additive_mapMod [F.Additive] : P.mapMod.Additive :=
  ⟨fun {_ _ _ _} => Mod.hom_ext _ _ F.map_add⟩

omit [BraidedCategory D] [BraidedCategory D'] in
/-- Pushing modules forward is linear. -/
theorem linear_mapMod [F.Additive] [F.Linear k] : P.mapMod.Linear k :=
  ⟨fun f r => Mod.hom_ext _ _ (F.map_smul r f.hom)⟩

omit [BraidedCategory D] [BraidedCategory D'] [MonoidalPreadditive D] [MonoidalPreadditive D']
  [Preadditive D] [Preadditive D'] [Linear k D] [Linear k D'] [MonoidalLinear k D]
  [MonoidalLinear k D'] in
/-- Pushing modules forward is faithful. -/
theorem faithful_mapMod [F.Faithful] : P.mapMod.Faithful :=
  ⟨fun h => Mod.hom_ext _ _ (F.map_injective (congrArg Mod.Hom.hom h))⟩

end Linear

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] [BraidedCategory D']
  {ι : Rep.FinDim k G ⥤ D} [ι.Braided] {ι' : Rep.FinDim k G ⥤ D'} [ι'.Braided]
  {F : D ⥤ D'} [F.Braided]
  (P : AlgebraMap F (centralFunctorOfBraided ι) (centralFunctorOfBraided ι'))

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

/-- Pushing modules forward preserves the degrees. -/
theorem isTwisted_mapMod (g : G) {M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    (hM : IsTwisted (translationEnd (centralFunctorOfBraided ι) g)
      ((centralFunctorOfBraided ι).regularRightAction M)) :
    IsTwisted (translationEnd (centralFunctorOfBraided ι') g)
      ((centralFunctorOfBraided ι').regularRightAction (P.mapMod.obj M)) :=
  P.isTwisted_mapObj (centralFunctorOfBraided_regularBraiding ι)
    (centralFunctorOfBraided_regularBraiding ι') hM

variable [IsIdempotentComplete D] [IsIdempotentComplete D']

/-- The monoidal structure of pushing modules forward between de-equivariantizations. -/
@[instance_reducible]
def deEquivMapMonoidal : P.mapMod.Monoidal :=
  haveI := isCommMonObj_ofBraided ι
  haveI := isCommMonObj_ofBraided ι'
  P.mapModMonoidal (centralFunctorOfBraided_regularBraiding ι)
    (centralFunctorOfBraided_regularBraiding ι')
    (centralFunctorOfBraided ι).tensorCategory_spec.1
    (centralFunctorOfBraided ι').tensorCategory_spec.1

/-- The comparisons with the translations are monoidal. -/
theorem isMonoidal_deEquivMapActionIso (g : G) :
    letI := deEquivMapMonoidal P
    NatTrans.IsMonoidal (P.mapActionIso g).hom :=
  haveI := isCommMonObj_ofBraided ι
  haveI := isCommMonObj_ofBraided ι'
  letI := (centralFunctorOfBraided ι).translationMonoidal
  letI := (centralFunctorOfBraided ι').translationMonoidal
  P.isMonoidal_mapTranslationIso (centralFunctorOfBraided_regularBraiding ι)
    (centralFunctorOfBraided_regularBraiding ι')
    (centralFunctorOfBraided ι).tensorCategory_spec.1
    (centralFunctorOfBraided ι').tensorCategory_spec.1
    (centralFunctorOfBraided ι).tensorCategory_spec.2.1
    (centralFunctorOfBraided ι').tensorCategory_spec.2.1 g

/-- Pushing modules forward carries a map over the braiding to one over the braiding. -/
theorem deEquivMap_braiding (g : G) {M N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    (hM₁ : IsTwisted (translationEnd (centralFunctorOfBraided ι) g)
      ((centralFunctorOfBraided ι).regularRightAction M))
    {c : M ⊗ N ⟶ ((centralFunctorOfBraided ι).translationFunctor g).obj N ⊗ M}
    (hc : proj (centralFunctorOfBraided ι) M N ≫ c.hom =
      (β_ M.X N.X).hom ≫ tproj (centralFunctorOfBraided ι) g N M)
    {c' : P.mapMod.obj M ⊗ P.mapMod.obj N ⟶
      ((centralFunctorOfBraided ι').translationFunctor g).obj (P.mapMod.obj N) ⊗ P.mapMod.obj M}
    (hc' : proj (centralFunctorOfBraided ι') (P.mapMod.obj M) (P.mapMod.obj N) ≫ c'.hom =
      (β_ (P.mapMod.obj M).X (P.mapMod.obj N).X).hom ≫
        tproj (centralFunctorOfBraided ι') g (P.mapMod.obj N) (P.mapMod.obj M)) :
    letI := deEquivMapMonoidal P
    P.mapMod.map c ≫
        δ P.mapMod (((centralFunctorOfBraided ι).translationFunctor g).obj N) M ≫
          (P.mapTranslationIso g).hom.app N ▷ P.mapMod.obj M =
      δ P.mapMod M N ≫ c' := by
  let _ := deEquivMapMonoidal P
  have := isCommMonObj_ofBraided ι
  have := isCommMonObj_ofBraided ι'
  have hM₂ := P.isTwisted_mapObj (centralFunctorOfBraided_regularBraiding ι)
    (centralFunctorOfBraided_regularBraiding ι') hM₁
  have e : c = (crossedBraiding (centralFunctorOfBraided_regularBraiding ι)
      (centralFunctorOfBraided ι).tensorCategory_spec.1 hM₁ N).hom :=
    Mod.hom_ext _ _ (proj_hom_ext (centralFunctorOfBraided ι).tensorCategory_spec.1 M N
      (hc.trans (proj_crossedBraiding _ _ hM₁ N).symm))
  have e' : c' = (crossedBraiding (centralFunctorOfBraided_regularBraiding ι')
      (centralFunctorOfBraided ι').tensorCategory_spec.1 hM₂ (P.mapMod.obj N)).hom :=
    Mod.hom_ext _ _ (proj_hom_ext (centralFunctorOfBraided ι').tensorCategory_spec.1 _ _
      (hc'.trans (proj_crossedBraiding _ _ hM₂ _).symm))
  subst e e'
  exact P.map_crossedBraiding (centralFunctorOfBraided_regularBraiding ι)
    (centralFunctorOfBraided_regularBraiding ι')
    (centralFunctorOfBraided ι).tensorCategory_spec.1
    (centralFunctorOfBraided ι').tensorCategory_spec.1 hM₁ hM₂ N

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [Preadditive D'] [Linear k D'] [MonoidalPreadditive D'] [MonoidalLinear k D']

/-- Pushing modules forward is a tensor functor between de-equivariantizations of fusion
categories. -/
theorem isTensorFunctor_deEquivMap [IsFusion k (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)]
    [IsFusion k (Mod D' (centralFunctorOfBraided ι').regularAlgebra.X)]
    (hF : IsTensorFunctor k F) :
    letI := deEquivMapMonoidal P
    IsTensorFunctor k P.mapMod := by
  let _ := deEquivMapMonoidal P
  have := hF.additive
  have := hF.linear
  have := hF.faithful
  have := additive_mapMod P
  have := linear_mapMod (k := k) P
  obtain ⟨h1, h2⟩ := exact_of_isSemisimple k P.mapMod
  exact ⟨inferInstance, inferInstance, faithful_mapMod P, h1, h2⟩

end TensorCat.Gauging
