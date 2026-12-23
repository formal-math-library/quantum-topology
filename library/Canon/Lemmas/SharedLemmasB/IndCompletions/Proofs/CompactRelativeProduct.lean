/-
Relative products of presentable categories and of their compact objects.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.BalancedEmbedding
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.BalancedCompact
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.CompactProduct
import Canon.Lemmas.SharedLemmasB.IndCompletions.RelativeDeligneTargets
import Canon.TensorCat.RelativeDeligneTensorProduct

/-!
# Relative products of compact objects

Let `B : M × N → Q` be a cocontinuous balanced functor over a monoidal category `C`, all four
categories locally finitely presentable, with actions that preserve compact objects.

* `isLocallyFinitelyPresentable_and_preservesCompactPairs_balanced`: a relative product of locally
  finitely presentable categories is locally finitely presentable, and products of compact objects
  are compact.
* `isRelativeDeligneKellyProduct_iff_compact`: `B` is a relative product of presentable categories
  exactly when it preserves compact objects and is on these a relative product of finitely
  cocomplete categories.
* `isRelativeDeligneKellyProduct_iff_isRelativeDeligneTensorProduct`: when the compact objects form
  finite module categories over a finite rigid monoidal category, the latter is a relative Deligne
  tensor product of abelian categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat
open HigherFusion.IsInvertibleBraidedCategory BraidedDualizability BraidedDualizability.TensDual

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB.IndCompletions

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsLocallyFinitelyPresentable.{u} C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [IsCompactRightAction C M] [IsLocallyFinitelyPresentable.{u} M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [IsCompactLeftAction C N] [IsLocallyFinitelyPresentable.{u} N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

attribute [local instance] rightActionOnCompact leftActionOnCompact

variable [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N c)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight C n)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorLeft c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorRight c)]

/-- The relative product of two locally finitely presentable categories is locally finitely
presentable, and products of compact objects are compact. -/
theorem isLocallyFinitelyPresentable_and_preservesCompactPairs_balanced
    {B : BalancedFunctor k C M N Q} (hB : PrTensor.IsRelativeDeligneKellyProduct k B) :
    IsLocallyFinitelyPresentable.{u} Q ∧ PreservesCompactPairs B.functor := by
  have := hB.isLocallyPresentable
  have h := isIndCompletion_compactClosure hB
  exact ⟨(isLocallyFinitelyPresentable_of_isIndCompletion h).2, fun m n =>
    h.isFinitelyPresentable_obj ⟨_, ObjectProperty.le_colimitsCardinalClosure _ _ _
      ((Functor.uncurry.obj (compactι M ⋙ B.functor ⋙
        (Functor.whiskeringLeft _ N Q).obj (compactι N))).obj_mem_essImage (m, n))⟩⟩

omit [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsCompactRightAction C M]
  [IsCompactLeftAction C N] in
variable (k C M N) in
/-- Two module categories have a relative product that is universal for all cocomplete
categories. -/
theorem exists_universalBalanced :
    ∃ (P : Type (u + 1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
      (V : BalancedFunctor k C M N P) (hV : PrTensor.IsRelativeDeligneKellyProduct k V),
      ∀ (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
        [HasColimitsOfSize.{u, u} L],
        (postcompBalanced k L V hV.isCocontinuousBilinear).IsEquivalence := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsLocallyPresentable.{u} C := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{u} M := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{u} N := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  obtain ⟨P, _, _, _, _, T, hT, h⟩ := Canon.exists_isBalancedDeligneKellyProduct k C M N
  refine ⟨P, _, _, _, BalancedFunctor.ofOther T, isRelativeDeligneKellyProduct_ofOther hT,
    fun L _ _ _ _ => ?_⟩
  have := h L
  exact inferInstanceAs ((cocontinuousLinearEquivalence k P L).functor ⋙
    Canon.BalancedFunctor.cocontinuousPostcomp hT.isCocontinuousBilinear L ⋙
      (cocontinuousBalancedEquivalence k M N L C).inverse).IsEquivalence

variable {Q₀ : Type (u + 1)} [Category.{u} Q₀] [Preadditive Q₀] [Linear k Q₀] {K : Q₀ ⥤ Q}
  [HasFiniteColimits Q₀]

/-- A relative product of presentable categories that extends a balanced functor on compact objects
makes it a relative product of finitely cocomplete categories. -/
theorem isRelativeDeligneKellyProduct_of_indCompletion {B : BalancedFunctor k C M N Q}
    (hB : PrTensor.IsRelativeDeligneKellyProduct k B) (hK : IsIndCompletion K)
    (hK' : IsRightExactLinear k K) {B₀ : BalancedFunctor k (Compact C) (Compact M) (Compact N) Q₀}
    (e : (restrictBalanced C M N Q).obj ⟨B, hB.isCocontinuousBilinear⟩ ≅ B₀.postcomp K hK') :
    TensorCat.IsRelativeDeligneKellyProduct k B₀ := by
  have := hB.isLocallyPresentable
  have := hK.full
  have := hK.faithful
  have := hK'.2.2
  obtain ⟨P, _, _, _, V, hV, hL⟩ := exists_universalBalanced k C M N
  have := hV.isLocallyPresentable
  obtain ⟨E, hE, ⟨a⟩⟩ := hB.exists_equivalence hV
  let e' : (restrictBalanced C M N P).obj ⟨V, hV.isCocontinuousBilinear⟩ ≅
      B₀.postcomp (K ⋙ E.functor) (hK'.comp hE.isRightExactLinear) :=
    (restrictBalanced C M N P).mapIso (Y := ⟨B.postcomp E.functor hE.isRightExactLinear,
      isCocontinuousBilinear_comp hB.isCocontinuousBilinear hE⟩) (ObjectProperty.isoMk _ a.symm) ≪≫
      BalancedFunctor.postcompIso e E.functor hE.isRightExactLinear ≪≫
        (postcompCompIso B₀ K hK' E.functor hE.isRightExactLinear).symm
  refine ⟨inferInstance, fun A _ _ _ _ => ?_⟩
  let _ := FoamCat.Indization.preadditive (A := A)
  let _ := FoamCat.Indization.linear (k := k) (A := A)
  have := FoamCat.Indization.yoneda_additive (A := A)
  have := FoamCat.Indization.yoneda_linear (k := k) (A := A)
  have := (isEquivalence_postcompBalanced_iff hV.isCocontinuousBilinear
    (isIndCompletion_comp_equivalence hK E) (hK'.comp hE.isRightExactLinear) e' (Ind A)).1
      (hL (Ind A))
  refine isEquivalence_postcompFunctor_of_embedding (Ind.yoneda (C := A))
    ⟨inferInstance, inferInstance, inferInstance⟩ B₀
    (fun _ => Functor.EssSurj.mem_essImage _ _) fun S _ hS h q => ?_
  have key : compactClosure B.functor ≤ S.map K := by
    refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ => ?_) ?_
    · obtain ⟨_⟩ := (Arrow.finite_iff J).1 ((hasCardinalLT_aleph0_iff _).1 hJ)
      have := hS J
      exact isClosedUnderColimitsOfShape_map K J S
    · rintro x ⟨⟨m, n⟩, ⟨i⟩⟩
      exact ⟨(B₀.functor.obj m).obj n, h m n,
        ⟨(((BalancedFunctor.functorIso e).app m).app n).symm ≪≫ i⟩⟩
  have := hK.isFinitelyPresentable_obj q
  obtain ⟨b, ⟨r⟩⟩ := exists_retract (isIndCompletion_compactClosure hB) (K.obj q)
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : (compactClosure B.functor).IsStableUnderRetracts :=
    ObjectProperty.isStableUnderRetracts_colimitsCardinalClosure _ _
  obtain ⟨x, hx, ⟨i⟩⟩ := (S.prop_map_iff K _).1
    (key _ ((compactClosure B.functor).prop_of_retract r b.property))
  exact S.prop_of_iso (K.preimageIso i) hx

/-- A balanced functor that preserves compact objects, on compact objects. -/
def compactBalanced (B : BalancedFunctor k C M N Q) (hB : IsCocontinuousBilinear k B.functor)
    (h : PreservesCompactPairs B.functor) :
    BalancedFunctor k (Compact C) (Compact M) (Compact N) (Compact Q) :=
  liftBalanced ((restrictBalanced C M N Q).obj ⟨B, hB⟩) _ h

/-- **Relative products of compact objects.** A cocontinuous balanced functor is a relative product
of presentable categories exactly when it preserves compact objects and is on these a relative
product of finitely cocomplete categories. -/
theorem isRelativeDeligneKellyProduct_iff_compact [IsLocallyFinitelyPresentable.{u} Q]
    {B : BalancedFunctor k C M N Q} (hB : IsCocontinuousBilinear k B.functor) :
    PrTensor.IsRelativeDeligneKellyProduct k B ↔ ∃ h : PreservesCompactPairs B.functor,
      TensorCat.IsRelativeDeligneKellyProduct k (compactBalanced B hB h) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsLocallyPresentable.{u} Q := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have hι : IsRightExactLinear k (compactι Q) := ⟨inferInstance, inferInstance, inferInstance⟩
  have hK := Checks.CompactFunctors.isIndCompletion_ι (C := Q)
  exact ⟨fun h => ⟨(isLocallyFinitelyPresentable_and_preservesCompactPairs_balanced h).2,
    isRelativeDeligneKellyProduct_of_indCompletion h hK hι (liftBalancedCompIso _ _ _ hι).symm⟩,
    fun ⟨_, h'⟩ => isRelativeDeligneKellyProduct_of_restriction hB hK hι
      (liftBalancedCompIso _ _ _ hι).symm h'⟩

omit [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N c)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight C n)] in
/-- **Relative products of finite module categories.** When the compact objects form finite module
categories over a finite rigid monoidal category, a cocontinuous balanced functor is a relative
product of presentable categories exactly when it preserves compact objects and is on these a
relative Deligne tensor product of abelian categories. -/
theorem isRelativeDeligneKellyProduct_iff_isRelativeDeligneTensorProduct
    [IsLocallyFinitelyPresentable.{u} Q] [Preadditive C] [Linear k C]
    [IsFiniteAbelian k (Compact C)] [IsFiniteAbelian k (Compact M)] [IsFiniteAbelian k (Compact N)]
    (hC : Nonempty (RigidCategory (Compact C)))
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N))
    {B : BalancedFunctor k C M N Q} (hB : IsCocontinuousBilinear k B.functor) :
    PrTensor.IsRelativeDeligneKellyProduct k B ↔ ∃ h : PreservesCompactPairs B.functor,
      IsRelativeDeligneTensorProduct k (compactBalanced B hB h) := by
  have := fun c => (hM.1 c).2.2
  have := fun m => (hM.2 m).2.2
  have := fun c => (hN.1 c).2.2
  have := fun n => (hN.2 n).2.2
  have ιC : IsRightExactLinear k (compactι C) := ⟨inferInstance, inferInstance, inferInstance⟩
  have ιM : IsRightExactLinear k (compactι M) := ⟨inferInstance, inferInstance, inferInstance⟩
  have ιN : IsRightExactLinear k (compactι N) := ⟨inferInstance, inferInstance, inferInstance⟩
  have hM' : IsRightExactBilinear k (MonoidalRightAction.curriedAction (Compact C) (Compact M)) :=
    ⟨fun c => isRightExactLinear_of_comp (compactι M) (ιM.comp (hM.1 c.obj).isRightExactLinear),
      fun m => isRightExactLinear_of_comp (compactι M) (ιC.comp (hM.2 m.obj).isRightExactLinear)⟩
  have hN' : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (Compact C) (Compact N)) :=
    ⟨fun c => isRightExactLinear_of_comp (compactι N) (ιN.comp (hN.1 c.obj).isRightExactLinear),
      fun n => isRightExactLinear_of_comp (compactι N) (ιC.comp (hN.2 n.obj).isRightExactLinear)⟩
  rw [isRelativeDeligneKellyProduct_iff_compact hB]
  exact exists_congr fun h => (isRelativeDeligneKellyProduct_iff hC hM' hN').trans
    ⟨fun h => ⟨h.abelian, fun L _ _ _ => h.isEquivalence L⟩, fun h => ⟨h.1, fun L _ _ _ => h.2 L⟩⟩

end SharedLemmasB.IndCompletions
