import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutPullback

/-!
# Inverse images and localisation, and the cut

For a morphism `g : Z ⟶ X` of smooth schemes and a function `s` on `X` the inverse image of
`K[1/s]` maps to `(g^* K)[1/g^* s]`, naturally and compatibly with the quotients,
as inverse images commute with tensor products over the functions. If `g^*` is exact it carries
the cut to the cut.

## Main definitions

* `LanglandsSatake.tensorPullbackTrans`: the comparison for a fixed second factor.
* `LanglandsSatake.localisationPullback`, `LanglandsSatake.cutTargetPullback`

## Main results

* `LanglandsSatake.isIso_cutTargetPullback`
* `LanglandsSatake.mapExactFunctor_cut`
-/

noncomputable section

universe w w' u v₁ v₂ v₃ u₁ u₂ u₃

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Formal

variable {C : Type*} [Category C] {D : Type*} [Category D] {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D}
  {F : C ⥤ D} (e : ∀ M N, F.obj ((T.obj M).obj N) ≅ (T'.obj (F.obj M)).obj (F.obj N))
  (he : ∀ {M M' N N' : C} (α : M ⟶ M') (β : N ⟶ N'),
    F.map ((T.map α).app N ≫ (T.obj M').map β) ≫ (e M' N').hom =
      (e M N).hom ≫ (T'.map (F.map α)).app _ ≫ (T'.obj _).map (F.map β))

/-- A map out of the image of a second factor, for a functor that commutes with two bifunctors. -/
def flipCompTrans {N : C} {N' : D} (b : F.obj N ⟶ N') :
    T.flip.obj N ⋙ F ⟶ F ⋙ T'.flip.obj N' where
  app M := (e M N).hom ≫ (T'.obj (F.obj M)).map b
  naturality M M' α := by
    have h := he α (𝟙 N)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    change F.map ((T.map α).app N) ≫ _ ≫ _ = (_ ≫ _) ≫ (T'.map (F.map α)).app N'
    rw [← Category.assoc, h, Category.assoc, Category.assoc, NatTrans.naturality]

theorem flipCompTrans_comp {N₁ N₂ : C} {N₁' N₂' : D} {b₁ : F.obj N₁ ⟶ N₁'} {b₂ : F.obj N₂ ⟶ N₂'}
    {ψ : N₁ ⟶ N₂} {ψ' : N₁' ⟶ N₂'} (h : F.map ψ ≫ b₂ = b₁ ≫ ψ') (M : C) :
    F.map ((T.obj M).map ψ) ≫ (flipCompTrans e he b₂).app M =
      (flipCompTrans e he b₁).app M ≫ (T'.obj (F.obj M)).map ψ' := by
  have e' := he (𝟙 M) ψ
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at e'
  change _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  rw [← Category.assoc, e', Category.assoc, Category.assoc, ← Functor.map_comp, h, Functor.map_comp]

theorem isIso_flipCompTrans {N : C} {N' : D} (b : F.obj N ⟶ N') [IsIso b] :
    IsIso (flipCompTrans e he b) := by
  have : ∀ M, IsIso ((flipCompTrans e he b).app M) := fun M =>
    inferInstanceAs (IsIso ((e M N).hom ≫ (T'.obj (F.obj M)).map b))
  exact NatIso.isIso_of_isIso_app _

/-- A functor that applies four functors in turn, on a map, with the last three functors read at
equal categories. -/
theorem map_heq_of_eq_comp {A : Type*} [Category* A] {C C' : Type u₁} {V V' : Type u₂}
    {D D' : Type u₃} {iC : Category.{v₁} C} {iC' : Category.{v₁} C'} {iV : Category.{v₂} V}
    {iV' : Category.{v₂} V'} {iD : Category.{v₃} D} {iD' : Category.{v₃} D'}
    {zV : HasZeroMorphisms V} {zV' : HasZeroMorphisms V'} (hC : C = C') (hV : V = V') (hD : D = D')
    (hiC : iC ≍ iC') (hiV : iV ≍ iV') (hiD : iD ≍ iD') (hzV : zV ≍ zV') {i : ℤ} {P : A ⥤ C}
    {E : C ⥤ CochainComplex V ℤ} {E' : C' ⥤ CochainComplex V' ℤ} (hE : E ≍ E') {S : V ⥤ D}
    {S' : V' ⥤ D'} (hS : S ≍ S') {T : A ⥤ D}
    (hT : T = P ⋙ E ⋙ HomologicalComplex.eval V (ComplexShape.up ℤ) i ⋙ S) {a b : A} (f : a ⟶ b)
    {x y : C'} (hx : P.obj a ≍ x) (hy : P.obj b ≍ y) {q : x ⟶ y} (hq : P.map f ≍ q) :
    T.map f ≍ S'.map ((E'.map q).f i) := by
  subst hC hV hD
  cases hiC
  cases hiV
  cases hiD
  cases hzV
  cases hE
  cases hS
  subst hT
  cases hx
  cases hy
  cases hq
  rfl

end Formal

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X Z : Over (Spec (CommRingCat.of k))}

/-- A map of both factors of a tensor product over the functions. -/
theorem tensorFunctor_map_app_comp {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (α : M ⟶ M') (β : N ⟶ N') :
    ((tensorFunctor X).map α).app N ≫ ((tensorFunctor X).obj M').map β =
      tensorOverFunctionsMap α β := by
  have h (R : (M ⟶ M') → (N ⟶ N') → (tensorOverFunctions M N ⟶ tensorOverFunctions M' N'))
      (hR : R = tensorOverFunctionsMap) :
        (tensorModules X).map ((α, β) : (M, N) ⟶ (M', N')) ≍ R α β := by
    delta tensorOverFunctionsMap at hR
    subst hR
    apply map_heq_of_eq_comp (T := tensorModules X)
    case hT => exact rfl
    all_goals rfl
  exact (curry_map_app_comp_obj_map (tensorModules X) α β).trans (eq_of_heq (h _ rfl))

/-- A map of the second factor of a tensor product over the functions. -/
theorem tensorFunctor_obj_map (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf X)} (β : N ⟶ N') :
    ((tensorFunctor X).obj M).map β = tensorOverFunctionsMap (𝟙 M) β := by
  rw [← tensorFunctor_map_app_comp, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]

/-- Maps of tensor products over the functions, read at equal modules. -/
theorem tensorOverFunctionsMap_heq
    {A A' B B' C C' D D' : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : A = A')
    (hB : B = B') (hC : C = C') (hD : D = D') {α : A ⟶ C} {α' : A' ⟶ C'} (hα : α ≍ α') {β : B ⟶ D}
    {β' : B' ⟶ D'} (hβ : β ≍ β') : tensorOverFunctionsMap α β ≍ tensorOverFunctionsMap α' β' := by
  subst hA hB hC hD
  cases hα
  cases hβ
  rfl

/-- A map into a tensor product over the functions followed by a map of the second factor, on a
section that goes to a tensor. -/
theorem comp_comp_tensorFunctor_map_apply
    {A B M N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : A ⟶ B) (ψ : B ⟶ ((tensorFunctor X).obj M).obj N) (β : N ⟶ N') {U : X.left.Opens}
    {x : DSections A U} {m : DSections M U} {n : DSections N U}
    (h : ψ.val.app (op U) (φ.val.app (op U) x) = sectionTensor M N U m n) :
    (φ ≫ ψ ≫ ((tensorFunctor X).obj M).map β).val.app (op U) x =
      sectionTensor M N' U m (β.val.app (op U) n) := by
  rw [tensorFunctor_obj_map]
  exact (congrArg ((tensorOverFunctionsMap (𝟙 M) β).val.app (op U)) h).trans
    (tensorOverFunctionsMap_sectionTensor _ _ _ _)

variable (g : Z ⟶ X) [CharZero k] [Smooth X.hom] [Smooth Z.hom]

/-- The inverse image of a tensor product over the functions. -/
def tensorPullbackIso (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (modulePullback g).obj (((tensorFunctor X).obj M).obj N) ≅
      ((tensorFunctor Z).obj ((modulePullback g).obj M)).obj ((modulePullback g).obj N) :=
  (exists_tensorPullbackIso g M N).choose

theorem tensorPullbackIso_hom_app (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (U : X.left.Opens) (m : DSections M U) (n : DSections N U) :
    (tensorPullbackIso g M N).hom.val.app (op (g.left ⁻¹ᵁ U))
        (transferUnitOn g _ le_rfl (sectionTensor M N U m n)) =
      sectionTensor _ _ _ (transferUnitOn g M le_rfl m) (transferUnitOn g N le_rfl n) :=
  (exists_tensorPullbackIso g M N).choose_spec U m n

theorem tensorPullbackIso_map {M M' N N' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (α : M ⟶ M') (β : N ⟶ N') :
    (modulePullback g).map (((tensorFunctor X).map α).app N ≫ ((tensorFunctor X).obj M').map β) ≫
        (tensorPullbackIso g M' N').hom =
      (tensorPullbackIso g M N).hom ≫ ((tensorFunctor Z).map ((modulePullback g).map α)).app _ ≫
          ((tensorFunctor Z).obj _).map ((modulePullback g).map β) := by
  rw [tensorFunctor_map_app_comp, tensorFunctor_map_app_comp]
  refine (tensorPullbackIso_naturality g (tensorPullbackIso_hom_app g M N)
    (tensorPullbackIso_hom_app g M' N') α β).trans
      (congrArg (fun f => (tensorPullbackIso g M N).hom ≫ f) (eq_of_heq ?_))
  apply tensorOverFunctionsMap_heq <;> rfl

/-- **The comparison for a fixed second factor**, from a map out of its inverse image. -/
def tensorPullbackTrans {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (b : (modulePullback g).obj N ⟶ N') :
    (tensorFunctor X).flip.obj N ⋙ (modulePullback g) ⟶
      (modulePullback g) ⋙ (tensorFunctor Z).flip.obj N' :=
  flipCompTrans (T := tensorFunctor X) (T' := tensorFunctor Z) (F := modulePullback g)
    (tensorPullbackIso g) (tensorPullbackIso_map g) b

/-- The comparisons for two factors commute with the maps between them. -/
theorem tensorPullbackTrans_comp {N₁ N₂ : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N₁' N₂' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {b₁ : (modulePullback g).obj N₁ ⟶ N₁'} {b₂ : (modulePullback g).obj N₂ ⟶ N₂'} {ψ : N₁ ⟶ N₂}
    {ψ' : N₁' ⟶ N₂'} (h : (modulePullback g).map ψ ≫ b₂ = b₁ ≫ ψ')
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (modulePullback g).map (((tensorFunctor X).obj M).map ψ) ≫
        (tensorPullbackTrans g b₂).app M =
      (tensorPullbackTrans g b₁).app M ≫
        ((tensorFunctor Z).obj ((modulePullback g).obj M)).map ψ' :=
  flipCompTrans_comp (T := tensorFunctor X) (T' := tensorFunctor Z) (F := modulePullback g)
    (tensorPullbackIso g) (tensorPullbackIso_map g) h M

/-- The comparison is invertible if the map of second factors is. -/
theorem isIso_tensorPullbackTrans {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (b : (modulePullback g).obj N ⟶ N')
    [IsIso b] : IsIso (tensorPullbackTrans g b) :=
  isIso_flipCompTrans (T := tensorFunctor X) (T' := tensorFunctor Z) (F := modulePullback g)
    (tensorPullbackIso g) (tensorPullbackIso_map g) b

/-- The comparison takes the unit of the functions to the unit. -/
theorem map_tensorFunctorUnitHom_comp (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (modulePullback g).map (tensorFunctorUnitHom M) ≫
        (tensorPullbackTrans g (transferPullbackEval g)).app M =
      tensorFunctorUnitHom ((modulePullback g).obj M) := by
  have h : (tensorPullbackTrans g (transferPullbackEval g)).app M =
      (tensorPullbackIso g M (structureModule X)).hom ≫
        ((tensorFunctor Z).obj ((modulePullback g).obj M)).map (transferPullbackEval g) := rfl
  rw [h]
  refine transferPullback_hom_ext g fun U m => (comp_comp_tensorFunctor_map_apply
    ((modulePullback g).map (tensorFunctorUnitHom M))
    (tensorPullbackIso g M (structureModule X)).hom
    (transferPullbackEval g) ((congrArg
      ((tensorPullbackIso g M (structureModule X)).hom.val.app (op (g.left ⁻¹ᵁ U)))
      (transferPullback_map_transferUnitOn g (tensorFunctorUnitHom M) le_rfl m)).trans
        (tensorPullbackIso_hom_app g M (structureModule X) U m
          (show DSections (structureModule X) U from (1 : Γ(X.left, U)))))).trans ?_
  refine congrArg (fun n => sectionTensor ((modulePullback g).obj M) (structureModule Z) _
    (transferUnitOn g M le_rfl m) n) ?_
  exact (transferPullbackEval_transferUnitOn g le_rfl (1 : Γ(X.left, U))).trans
    (map_one (pullbackSections g (le_refl (g.left ⁻¹ᵁ U))))

variable (s : Γ(X.left, ⊤))

/-- **The inverse image of `K[1/s]` in `(g^* K)[1/g^* s]`.** -/
def localisationPullback :
    localisation s ⋙ (modulePullback g) ⟶
      (modulePullback g) ⋙ localisation (g.left.appTop s) :=
  tensorPullbackTrans g (localFunctionsPullback g s)

/-- The comparison of the extensions of a module. -/
def localisationExtensionPullback :
    localisationExtension s ⋙ (modulePullback g) ⟶
      (modulePullback g) ⋙ localisationExtension (g.left.appTop s) :=
  tensorPullbackTrans g (localExtensionPullback g s)

/-- It is compatible with the inclusions. -/
theorem localisationExtensionPullback_inclusion
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (modulePullback g).map ((localisationInclusion s).app K) ≫
        (localisationExtensionPullback g s).app K =
      (localisationPullback g s).app K ≫
        (localisationInclusion (g.left.appTop s)).app ((modulePullback g).obj K) :=
  tensorPullbackTrans_comp g (localExtensionPullback_inclusion g s) K

/-- It is compatible with the evaluations. -/
theorem localisationExtensionPullback_evaluation
    (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (localisationExtensionPullback g s).app K ≫
        (localisationEvaluation (g.left.appTop s)).app ((modulePullback g).obj K) =
      (modulePullback g).map ((localisationEvaluation s).app K) := by
  change (tensorPullbackTrans g (localExtensionPullback g s)).app K ≫
      ((tensorFunctor Z).obj ((modulePullback g).obj K)).map
          (localExtensionEvaluation (g.left.appTop s)) ≫
        (tensorFunctorUnit (X := Z)).inv.app ((modulePullback g).obj K) =
    (modulePullback g).map (((tensorFunctor X).obj K).map
      (localExtensionEvaluation s) ≫ (tensorFunctorUnit (X := X)).inv.app K)
  rw [← Category.assoc,
    ← tensorPullbackTrans_comp g (localExtensionPullback_evaluation g s).symm, Category.assoc,
    Functor.map_comp]
  refine congrArg (_ ≫ ·) ((Iso.comp_inv_eq ((tensorFunctorUnit (X := Z)).app
    ((modulePullback g).obj K))).2 ?_)
  change _ = _ ≫ tensorFunctorUnitHom ((modulePullback g).obj K)
  rw [← map_tensorFunctorUnitHom_comp, ← Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun f => (modulePullback g).map f ≫ _)
    ((tensorFunctorUnit (X := X)).inv_hom_id_app K)).trans
      ((congrArg (· ≫ _) ((modulePullback g).map_id _)).trans
        (Category.id_comp _)) |>.symm

/-- The inverse image of `O[1/s]/O` in `O[1/g^* s]/O`. -/
def cutQuotientPullback :
    (modulePullback g).obj (localQuotient s) ⟶
      localQuotient (g.left.appTop s) :=
  haveI : (modulePullback g).IsLeftAdjoint :=
    (transferBimodule g).sheafTensorAdjunction.isLeftAdjoint
  Cofork.IsColimit.desc (isColimitCoforkMapOfIsColimit' (modulePullback g)
    (cokernel.condition (localFunctionsUnit s)) (cokernelIsCokernel (localFunctionsUnit s)))
    (localFunctionsPullback g s ≫ cutQuotient (g.left.appTop s)) (by
      rw [← Category.assoc, localFunctionsPullback_unit, Category.assoc, cutQuotient,
        cokernel.condition, comp_zero, zero_comp])

/-- It is compatible with the quotient maps. -/
theorem cutQuotientPullback_comp :
    (modulePullback g).map (cutQuotient s) ≫ cutQuotientPullback g s =
      localFunctionsPullback g s ≫ cutQuotient (g.left.appTop s) :=
  haveI : (modulePullback g).IsLeftAdjoint :=
    (transferBimodule g).sheafTensorAdjunction.isLeftAdjoint
  Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit'
    (modulePullback g) (cokernel.condition (localFunctionsUnit s))
    (cokernelIsCokernel (localFunctionsUnit s))) _ _

/-- **The inverse image of the target of the cut in the target of the cut.** -/
def cutTargetPullback :
    cutTarget s ⋙ (modulePullback g) ⟶
      (modulePullback g) ⋙ cutTarget (g.left.appTop s) :=
  tensorPullbackTrans g (cutQuotientPullback g s)

/-- It is compatible with the projections. -/
theorem cutTargetPullback_projection (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (modulePullback g).map ((cutProjection s).app K) ≫
        (cutTargetPullback g s).app K =
      (localisationPullback g s).app K ≫
        (cutProjection (g.left.appTop s)).app ((modulePullback g).obj K) :=
  tensorPullbackTrans_comp g (cutQuotientPullback_comp g s) K

/-- The inverse image of `O[1/s]/O` is `O[1/g^* s]/O`. -/
theorem isIso_cutQuotientPullback : IsIso (cutQuotientPullback g s) := by
  let F := (modulePullback g)
  have := isIso_localFunctionsPullback g s
  have := isIso_transferPullbackEval g
  have : F.IsLeftAdjoint := (transferBimodule g).sheafTensorAdjunction.isLeftAdjoint
  let b : localQuotient (g.left.appTop s) ⟶ F.obj (localQuotient s) :=
    cokernel.desc _ (inv (localFunctionsPullback g s) ≫ F.map (cutQuotient s)) (by
      rw [← cancel_epi (transferPullbackEval g), comp_zero, ← Category.assoc,
        ← localFunctionsPullback_unit, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
        cutQuotient, cokernel.condition, Functor.map_zero])
  have hb : cutQuotient (g.left.appTop s) ≫ b =
      inv (localFunctionsPullback g s) ≫ F.map (cutQuotient s) := cokernel.π_desc _ _ _
  have : Epi (cutQuotient s) := inferInstanceAs (Epi (cokernel.π _))
  have : Epi (F.map (cutQuotient s)) := F.map_epi _
  refine ⟨b, (cancel_epi (F.map (cutQuotient s))).1 ?_, (cancel_epi (cokernel.π _)).1 ?_⟩
  · rw [← Category.assoc, cutQuotientPullback_comp, Category.assoc, hb, IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · change cutQuotient _ ≫ b ≫ _ = cutQuotient _ ≫ 𝟙 _
    rw [← Category.assoc, hb, Category.assoc, cutQuotientPullback_comp, IsIso.inv_hom_id_assoc,
      Category.comp_id]

/-- The comparison of the targets of the cuts is invertible. -/
theorem isIso_cutTargetPullback : IsIso (cutTargetPullback g s) :=
  @isIso_tensorPullbackTrans _ _ _ _ g _ _ _ _ _ _ (isIso_cutQuotientPullback g s)

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [(modulePullback g).Additive]
  [PreservesFiniteLimits (modulePullback g)]
  [PreservesFiniteColimits (modulePullback g)]

/-- **An exact inverse image carries the cut to the cut.** -/
theorem mapExactFunctor_cut (K : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((cut s K).mapExactFunctor (modulePullback g)).comp
        (Ext.mk₀ ((cutTargetPullback g s).app K)) (add_zero 1) =
      cut (g.left.appTop s) ((modulePullback g).obj K) :=
  mapExactFunctor_cutClass (shortExact_localisationSequence s) (cutProjection s)
    (shortExact_localisationSequence (g.left.appTop s)) (cutProjection (g.left.appTop s))
    (modulePullback g) K
    ((localisationPullback g s).app K) ((localisationExtensionPullback g s).app K)
    ((cutTargetPullback g s).app K) (localisationExtensionPullback_inclusion g s K)
    (localisationExtensionPullback_evaluation g s K) (cutTargetPullback_projection g s K)

end SatakePackage.LanglandsSatake

end
