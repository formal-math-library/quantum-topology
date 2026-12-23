/-
Composites of compactly generated bimodule categories are compactly generated.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactObjects
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.CompactRelativeProduct
import Canon.PrTensor.Bimodule

/-!
# Generation of relative products

* `SharedLemmasB.prop_of_isRelativeDeligneKellyProduct`: a property closed under finite colimits holds
  for all objects of a relative product of finitely cocomplete categories when it holds for the
  products of objects.
* `SharedLemmasB.isCompactBimod_of_composite`: a composite of compactly generated bimodule categories
  whose actions preserve compact objects is a bimodule category of this kind.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open HigherFusion.IsInvertibleBraidedCategory

open SharedLemmasB.IndCompletions BraidedDualizability.TensDual

open PrTensor (TensCat BimodCatB postcompCompIso postcompIdIso)

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB

section Cocomplete

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A property of the objects of a relative product of finitely cocomplete categories that is closed
under finite colimits and holds for the products of objects holds for all objects. -/
theorem prop_of_isRelativeDeligneKellyProduct {B : BalancedFunctor k C M N P}
    (h : IsRelativeDeligneKellyProduct k B) (S : ObjectProperty P) [S.IsClosedUnderIsomorphisms]
    (hS : ∀ (J : Type) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J)
    (hB : ∀ m n, S ((B.functor.obj m).obj n)) (X : P) : S X := by
  have := h.hasFiniteColimits
  have hfc : HasFiniteColimits S.FullSubcategory :=
    ⟨fun J _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape S.ι⟩
  have hι : IsRightExactLinear k S.ι := ⟨inferInstance, inferInstance, ⟨fun J _ _ => inferInstance⟩⟩
  have := h.isEquivalence S.FullSubcategory
  have := h.isEquivalence P
  let B₀ := liftBalanced B S hB
  let G := (B.postcompFunctor S.FullSubcategory).objPreimage B₀
  let i := (B.postcompFunctor S.FullSubcategory).objObjPreimageIso B₀
  let e : (B.postcompFunctor P).obj ⟨G.obj ⋙ S.ι, G.property.comp hι⟩ ≅
      (B.postcompFunctor P).obj ⟨𝟭 P, isRightExactLinear_id⟩ :=
    postcompCompIso B G.obj G.property S.ι hι ≪≫ BalancedFunctor.postcompIso i S.ι hι ≪≫
      liftBalancedCompIso B S hB hι ≪≫ (postcompIdIso B).symm
  let e' : G.obj ⋙ S.ι ≅ 𝟭 P :=
    (rightExactLinear k P P).ι.mapIso ((B.postcompFunctor P).preimageIso e)
  exact S.prop_of_iso (e'.app X) (G.obj.obj X).property

end Cocomplete

attribute [local instance] Cardinal.fact_isRegular_aleph0 rightActionOnCompact leftActionOnCompact

variable {k : Type u} [Field k] {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}
  {Q : BimodCatB A C}

/-- A composite of compactly generated bimodule categories whose actions preserve compact objects is
a bimodule category of this kind. -/
theorem isCompactBimod_of_composite (hB : IsTensor B) (hM : IsCompactBimod M)
    (hN : IsCompactBimod N) (T : BimodCatB.Composite M N Q) : IsCompactBimod Q := by
  have := hB.1
  have := hM.isLocallyFinitelyPresentable
  have := hN.isLocallyFinitelyPresentable
  have := isMonoidal_isFinitelyPresentable hB
  have : IsCompactRightAction B.carrier M.carrier := ⟨hM.right⟩
  have : IsCompactLeftAction B.carrier N.carrier := ⟨hN.left⟩
  have := fun b : B.carrier => (M.rightAction_bilinear.1 b).2.2
  have := fun m : M.carrier => (M.rightAction_bilinear.2 m).2.2
  have := fun b : B.carrier => (N.leftAction_bilinear.1 b).2.2
  have := fun n : N.carrier => (N.leftAction_bilinear.2 n).2.2
  have := fun b : B.carrier => (B.isPrTensor.isCocontinuousBilinear_curriedTensor.1 b).2.2
  have := fun b : B.carrier => (B.isPrTensor.isCocontinuousBilinear_curriedTensor.2 b).2.2
  obtain ⟨h, -⟩ := isLocallyFinitelyPresentable_and_preservesCompactPairs_balanced
    T.isRelativeDeligneKellyProduct
  obtain ⟨h', hU⟩ := (isRelativeDeligneKellyProduct_iff_compact
    T.isRelativeDeligneKellyProduct.isCocontinuousBilinear).1 T.isRelativeDeligneKellyProduct
  refine ⟨h, fun a q ha hq => ?_, fun q c hq hc => ?_⟩
  · let F := (MonoidalLeftAction.curriedAction A.carrier Q.carrier).obj a
    have := (Q.leftAction_bilinear.1 a).2.2
    have := PreservesColimitsOfSize.preservesFiniteColimits F
    have := comp_preservesFiniteColimits (compactι Q.carrier) F
    exact prop_of_isRelativeDeligneKellyProduct hU
      ((ObjectProperty.isFinitelyPresentable.{u} Q.carrier).inverseImage (compactι Q.carrier ⋙ F))
      (fun _ _ _ => inferInstance) (fun m n =>
        have : IsFinitelyPresentable.{u} ((T.functor.functor.flip.obj n.obj).obj (a ⊙ₗ m.obj)) :=
          h' ⟨a ⊙ₗ m.obj, hM.left _ _ ha m.property⟩ n
        isCardinalPresentable_of_iso
          (Functor.LeftLinear.μₗIso (T.functor.functor.flip.obj n.obj) a m.obj).symm _) ⟨q, hq⟩
  · let F := (MonoidalRightAction.curriedAction C.carrier Q.carrier).obj c
    have := (Q.rightAction_bilinear.1 c).2.2
    have := PreservesColimitsOfSize.preservesFiniteColimits F
    have := comp_preservesFiniteColimits (compactι Q.carrier) F
    exact prop_of_isRelativeDeligneKellyProduct hU
      ((ObjectProperty.isFinitelyPresentable.{u} Q.carrier).inverseImage (compactι Q.carrier ⋙ F))
      (fun _ _ _ => inferInstance) (fun m n =>
        have : IsFinitelyPresentable.{u} ((T.functor.functor.obj m.obj).obj (n.obj ⊙ᵣ c)) :=
          h' m ⟨n.obj ⊙ᵣ c, hN.right _ _ n.property hc⟩
        isCardinalPresentable_of_iso
          (Functor.RightLinear.μᵣIso (T.functor.functor.obj m.obj) n.obj c).symm _) ⟨q, hq⟩

end SharedLemmasB
