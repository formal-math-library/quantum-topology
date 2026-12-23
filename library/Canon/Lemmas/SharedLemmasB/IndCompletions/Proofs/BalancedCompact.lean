/-
The compact objects of a relative product of presentable categories.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Generation
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.BalancedProducts
import Canon.Lemmas.FoamCategories.Indization.Linear
import Canon.Lemmas.PrTensor.IndObjects

/-!
# Compact objects of relative products

Let `B : M × N → Q` be a relative product of presentable categories over a monoidal category `C`,
with `C`, `M` and `N` locally finitely presentable and actions that preserve compact objects.

* `compactClosure`: the objects that the values of `B` at compact objects generate under finite
  colimits.
* `isIndCompletion_compactClosure`: these objects are compact and `Q` is their ind-completion.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat
open HigherFusion.IsInvertibleBraidedCategory BraidedDualizability.TensDual

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB.IndCompletions

variable {k : Type u} [Field k]

section Lift

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- A balanced functor with values in a full subcategory closed under finite colimits, as a balanced
functor to it. -/
def liftBalanced (B : BalancedFunctor k C M N Q) (S : ObjectProperty Q)
    (h : ∀ m n, S ((B.functor.obj m).obj n)) : BalancedFunctor k C M N S.FullSubcategory where
  functor :=
    { obj := fun m => S.lift (B.functor.obj m) (h m)
      map := fun f =>
        { app := fun n => ObjectProperty.homMk ((B.functor.map f).app n)
          naturality := fun _ _ g => ObjectProperty.hom_ext _ ((B.functor.map f).naturality g) } }
  isRightExactBilinear := ⟨fun m => isRightExactLinear_of_comp S.ι (B.isRightExactBilinear.1 m),
    fun n => isRightExactLinear_of_comp S.ι (B.isRightExactBilinear.2 n)⟩
  balancing m c n := ObjectProperty.isoMk _ (B.balancing m c n)
  balancing_naturality f g h := ObjectProperty.hom_ext _ (B.balancing_naturality f g h)
  pentagon m c c' n := ObjectProperty.hom_ext _ (B.pentagon m c c' n)
  triangle m n := ObjectProperty.hom_ext _ (B.triangle m n)

/-- A balanced functor is its lift to a full subcategory followed by the inclusion. -/
def liftBalancedCompIso (B : BalancedFunctor k C M N Q) (S : ObjectProperty Q)
    (h : ∀ m n, S ((B.functor.obj m).obj n)) (hS : IsRightExactLinear k S.ι) :
    (liftBalanced B S h).postcomp S.ι hS ≅ B :=
  BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
    change (B.balancing m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (B.balancing m c n).hom
    rw [Category.comp_id, Category.id_comp]

end Lift

/-- Mathlib's category of ind-objects is an ind-completion. -/
theorem isIndCompletion_indYoneda (E : Type (u + 1)) [Category.{u} E] :
    IsIndCompletion (Ind.yoneda : E ⥤ Ind E) :=
  ⟨inferInstance, inferInstance, PrTensorLemmas.isFinitelyPresentable_indYoneda_obj, inferInstance,
    PrTensorLemmas.exists_isColimit_indYoneda⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- The category of ind-objects of an essentially small category with finite colimits is locally
finitely presentable. -/
theorem isLocallyFinitelyPresentable_ind (E : Type (u + 1)) [Category.{u} E]
    [EssentiallySmall.{u} E] [HasFiniteColimits E] : IsLocallyFinitelyPresentable.{u} (Ind E) := by
  refine { exists_generator := ⟨(Ind.yoneda (C := E)).essImage, inferInstance, ?_, fun Y => ?_⟩ }
  · rintro X ⟨x, ⟨e⟩⟩
    have : IsCardinalPresentable ((Ind.yoneda (C := E)).obj x) Cardinal.aleph0.{u} :=
      PrTensorLemmas.isFinitelyPresentable_indYoneda_obj x
    exact isCardinalPresentable_of_iso e _
  · obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := PrTensorLemmas.exists_isColimit_indYoneda Y
    exact ⟨J, inferInstance, (isCardinalFiltered_aleph0_iff J).2 inferInstance, ⟨{
      toColimitPresentation := ({
        diag := F ⋙ Ind.yoneda
        ι := c.ι
        isColimit := hc } : ColimitPresentation J c.pt).ofIso e
      prop_diag_obj := fun j => Ind.yoneda.obj_mem_essImage (F.obj j) }⟩⟩

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsLocallyFinitelyPresentable.{u} C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [IsCompactRightAction C M] [IsLocallyFinitelyPresentable.{u} M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [IsCompactLeftAction C N] [IsLocallyFinitelyPresentable.{u} N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

attribute [local instance] rightActionOnCompact leftActionOnCompact

/-- The objects that the values of a functor of two variables at compact objects generate under
finite colimits. -/
def compactClosure (U : M ⥤ N ⥤ Q) : ObjectProperty Q :=
  ObjectProperty.colimitsCardinalClosure (Functor.uncurry.obj
    (compactι M ⋙ U ⋙ (Functor.whiskeringLeft _ N Q).obj (compactι N))).essImage Cardinal.aleph0.{u}

variable [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N c)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight C n)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorLeft c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorRight c)]

/-- A relative product is the completion, under filtered colimits, of the objects that the products
of compact objects generate under finite colimits. -/
theorem isIndCompletion_compactClosure {B : BalancedFunctor k C M N Q}
    (hB : PrTensor.IsRelativeDeligneKellyProduct k B) :
    IsIndCompletion (compactClosure B.functor).ι := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsLocallyPresentable.{u} M := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{u} N := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have := hB.isLocallyPresentable
  let S := compactClosure B.functor
  let E := S.FullSubcategory
  have : EssentiallySmall.{u} (Compact M × Compact N) :=
    ⟨_, inferInstance, ⟨(equivSmallModel.{u} (Compact M)).prod (equivSmallModel.{u} (Compact N))⟩⟩
  have : ObjectProperty.EssentiallySmall.{u} S :=
    inferInstanceAs (ObjectProperty.EssentiallySmall.{u}
      (ObjectProperty.colimitsCardinalClosure _ Cardinal.aleph0.{u}))
  have hS (J : Type) [SmallCategory J] [FinCategory J] : S.IsClosedUnderColimitsOfShape J :=
    ObjectProperty.isClosedUnderColimitsOfShape_colimitsCardinalClosure _ _ J
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  have : HasFiniteColimits E := ⟨fun J _ _ => inferInstance⟩
  have : PreservesFiniteColimits S.ι := ⟨fun J _ _ => inferInstance⟩
  have hι : IsRightExactLinear k S.ι := ⟨inferInstance, inferInstance, inferInstance⟩
  let _ := FoamCat.Indization.preadditive (A := E)
  let _ := FoamCat.Indization.linear (k := k) (A := E)
  have := FoamCat.Indization.yoneda_additive (A := E)
  have := FoamCat.Indization.yoneda_linear (k := k) (A := E)
  have hY : IsRightExactLinear k (Ind.yoneda (C := E)) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have := isLocallyFinitelyPresentable_ind E
  have : IsLocallyPresentable.{u} (Ind E) := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let R := (restrictBalanced C M N Q).obj ⟨B, hB.isCocontinuousBilinear⟩
  let B₀ := liftBalanced R S fun m n => ObjectProperty.le_colimitsCardinalClosure _ _ _
    ((Functor.uncurry.obj R.functor).obj_mem_essImage (m, n))
  obtain ⟨B', ⟨e'⟩⟩ := (essSurj_restrictBalanced (k := k) (C := C) (M := M) (N := N)
    (L := Ind E)).mem_essImage (B₀.postcomp Ind.yoneda hY)
  obtain ⟨G, hG, ⟨g⟩⟩ := hB.exists_factorization B'.obj B'.property
  obtain ⟨F, hF, ⟨f⟩⟩ := exists_isCocontinuousLinear (isIndCompletion_indYoneda E) hY hι
  -- the composite is the identity on the product
  obtain ⟨a⟩ : Nonempty (G ⋙ F ≅ 𝟭 Q) := by
    have : (restrictBalanced (k := k) C M N Q).Full := full_restrictBalanced
    have : (restrictBalanced (k := k) C M N Q).Faithful := faithful_restrictBalanced
    refine hB.factorization_unique (hG.comp k hF) (isCocontinuousLinear_id k) ?_
    let i : (restrictBalanced C M N Q).obj ⟨B.postcomp (G ⋙ F) (hG.comp k hF).isRightExactLinear,
          isCocontinuousBilinear_comp hB.isCocontinuousBilinear (hG.comp k hF)⟩ ≅
        (restrictBalanced C M N Q).obj ⟨B.postcomp (𝟭 Q) isRightExactLinear_id,
          isCocontinuousBilinear_comp hB.isCocontinuousBilinear (isCocontinuousLinear_id k)⟩ :=
      postcompCompIso R G hG.isRightExactLinear F hF.isRightExactLinear ≪≫
        BalancedFunctor.postcompIso ((restrictBalanced C M N (Ind E)).mapIso
          (X := ⟨B.postcomp G hG.isRightExactLinear,
            isCocontinuousBilinear_comp hB.isCocontinuousBilinear hG⟩)
          (ObjectProperty.isoMk _ g) ≪≫ e') F hF.isRightExactLinear ≪≫
        (postcompCompIso B₀ Ind.yoneda hY F hF.isRightExactLinear).symm ≪≫
        (B₀.postcompFunctor Q).mapIso (X := ⟨Ind.yoneda ⋙ F, hY.comp hF.isRightExactLinear⟩)
          (Y := ⟨S.ι, hι⟩) (ObjectProperty.isoMk _ f) ≪≫ liftBalancedCompIso R S _ hι ≪≫
        (postcompIdIso R).symm
    exact (cocontinuousBalanced k C M N Q).ι.mapIso ((restrictBalanced C M N Q).preimageIso i)
  have := hG.2.2
  have hS' : S ≤ ((⊤ : ObjectProperty E).map Ind.yoneda).inverseImage G := by
    refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ => ?_) ?_
    · obtain ⟨_⟩ := (Arrow.finite_iff J).1 ((hasCardinalLT_aleph0_iff _).1 hJ)
      have := isClosedUnderColimitsOfShape_map (Ind.yoneda (C := E)) J ⊤
      infer_instance
    · rintro q ⟨⟨m, n⟩, ⟨i⟩⟩
      exact ⟨(B₀.functor.obj m).obj n, trivial,
        ⟨((((BalancedFunctor.functorIso e').app m).app n).symm ≪≫
          (((BalancedFunctor.functorIso g).app m.obj).app n.obj).symm) ≪≫ G.mapIso i⟩⟩
  have hG' (x : E) : (Ind.yoneda (C := E)).essImage (G.obj x.obj) :=
    have ⟨y, _, h⟩ := hS' x.obj x.property
    ⟨y, h⟩
  let H : E ⥤ E := Functor.essImage.liftFunctor (S.ι ⋙ G) Ind.yoneda hG'
  let h : H ⋙ Ind.yoneda ≅ S.ι ⋙ G := Functor.essImage.liftFunctorCompIso _ _ _
  let h' : H ≅ 𝟭 E := ((Functor.whiskeringRight E E Q).obj S.ι).preimageIso
    (Functor.isoWhiskerLeft H f.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h F ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S.ι a ≪≫
        S.ι.rightUnitor ≪≫ S.ι.leftUnitor.symm)
  let b : S.ι ⋙ G ≅ Ind.yoneda := h.symm ≪≫ Functor.isoWhiskerRight h' _ ≪≫ Functor.leftUnitor _
  have := isEquivalence_restrictCocontinuous (L := Ind E) (isIndCompletion_indYoneda E) hY
  let c : F ⋙ G ≅ 𝟭 (Ind E) := (cocontinuousLinear k _ _).ι.mapIso
    ((restrictCocontinuous (Ind E) hY).preimageIso (X := ⟨F ⋙ G, hF.comp k hG⟩)
      (Y := ⟨𝟭 _, isCocontinuousLinear_id k⟩) (ObjectProperty.isoMk _
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight f G ≪≫ b ≪≫
          (Functor.rightUnitor _).symm)))
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := PrTensorLemmas.indCompletion_of_equivalence S.ι Ind.yoneda
    (CategoryTheory.Equivalence.mk G F a.symm c) b
    PrTensorLemmas.isFinitelyPresentable_indYoneda_obj PrTensorLemmas.exists_isColimit_indYoneda
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end SharedLemmasB.IndCompletions
