/-
Products of bimodule functors between external products of bimodule categories, in the presentable
setting.
-/
import Canon.Lemmas.BraidedDualizability.Dense.BimoduleHom
import Canon.Lemmas.BraidedDualizability.MopDual.ExternalProductLinear
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.LinearPrecomp
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.LineatorGenerators
import Canon.Lemmas.TensorCat.LineatorExt

/-!
# Products of bimodule functors

* `PrTensor.BimodCatB.existsUnique_isProductVia`: the Deligne–Kelly product of the functors
  underlying two bimodule functors `F` and `G` carries exactly one structure of a bimodule functor
  for which it is a product of `F` and `G`.
* `PrTensor.BimodCatB.exists_isProductVia`: two bimodule functors `F` and `G` have a product
  `F ⊠ G` between any external products of their sources and of their targets.
-/

universe u

namespace PrTensor.BimodCatB

open CategoryTheory MonoidalCategory TensorCat BraidedDualizability BraidedDualizability.TensDual
  FurtherTheorems.CentreMonoidality PrTensorLemmas

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory prodLeftLinear
  prodRightLinear

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {M M' : BimodCatB A₁ B₁}
  {N N' : BimodCatB A₂ B₂} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
  {P P' : BimodCatB A B}

private theorem isCocontinuousLinear {C D : TensCat k} {X Y : BimodCatB C D} (K : X ⟶ Y) :
    IsCocontinuousLinear k K.toBimoduleFunctor.toFunctor :=
  ⟨K.toBimoduleFunctor.isRightExactLinear.1, K.toBimoduleFunctor.isRightExactLinear.2.1,
    K.preservesColimits⟩

/-- A bimodule functor is determined by its underlying functor and by isomorphisms that present it
as a product. -/
private theorem IsProductVia.eq_of_eqToHom {E : ExternalProduct M N TA TB P}
    {E' : ExternalProduct M' N' TA TB P'} {F : M ⟶ M'} {G : N ⟶ N'} {H H' : P ⟶ P'}
    {e : ProductComparison E E' F G H} {e' : ProductComparison E E' F G H'}
    (he : IsProductVia E E' F G H e) (he' : IsProductVia E E' F G H' e')
    (h : H.toBimoduleFunctor.toFunctor = H'.toBimoduleFunctor.toFunctor)
    (hee' : ∀ (m : M.carrier) (n : N.carrier),
      (eqToHom h).app ((E.functor.obj m).obj n) ≫ (e' m n).hom = (e m n).hom) :
    H = H' := by
  have := P'.isLocallyPresentable
  have hl := δₗ_comp_actionHomRight_eq_of_generators TA.isDeligneKellyProduct
    E.isDeligneKellyProduct P.leftAction_bilinear P'.leftAction_bilinear (isCocontinuousLinear H)
    (isCocontinuousLinear H') (eqToHom h) fun a₁ a₂ m n => by
      dsimp only [Functor.curry_obj_obj_obj]
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.leftIso a₁ a₂ m n).hom),
        ← cancel_mono (TA.functor.obj (a₁, a₂) ⊴ₗ (e' m n).hom), Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, hee',
        he.2.1, NatTrans.naturality_assoc, he'.2.1, ← hee', Category.assoc]
  have hr := δᵣ_comp_actionHomLeft_eq_of_generators TB.isDeligneKellyProduct
    E.isDeligneKellyProduct P.rightAction_bilinear P'.rightAction_bilinear (isCocontinuousLinear H)
    (isCocontinuousLinear H') (eqToHom h) fun m n b₁ b₂ => by
      dsimp only [Functor.curry_obj_obj_obj]
      rw [← cancel_epi (H.toBimoduleFunctor.toFunctor.map (E.rightIso m n b₁ b₂).hom),
        ← cancel_mono ((e' m n).hom ⊵ᵣ TB.functor.obj (b₁, b₂)), Category.assoc, Category.assoc,
        Category.assoc, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, hee',
        he.2.2, NatTrans.naturality_assoc, he'.2.2, ← hee', Category.assoc]
  obtain ⟨@⟨Φ, l, r, _, _⟩, _⟩ := H
  obtain ⟨@⟨Φ', l', r', _, _⟩, _⟩ := H'
  obtain rfl : Φ = Φ' := h
  obtain rfl : l = l' := leftLinear_ext l l' fun a p => by simpa using hl a p
  obtain rfl : r = r' := rightLinear_ext r r' fun p b => by simpa using hr p b
  rfl

/-- The Deligne–Kelly product of the functors underlying two bimodule functors `F` and `G`, which is
a cocontinuous linear functor `Φ` with isomorphisms `Φ (m ⊠ n) ≅ F m ⊠ G n` natural in `m` and `n`,
carries exactly one structure of a bimodule functor for which these isomorphisms present it as a
product of `F` and `G`. -/
theorem existsUnique_isProductVia (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M' N' TA TB P') (F : M ⟶ M') (G : N ⟶ N') {Φ : P.carrier ⥤ P'.carrier}
    (hΦ : IsCocontinuousLinear k Φ)
    (ι : Functor.uncurry.obj E.functor ⋙ Φ ≅
      F.toBimoduleFunctor.toFunctor.prod G.toBimoduleFunctor.toFunctor ⋙
        Functor.uncurry.obj E'.functor) :
    ∃! H : {H : P ⟶ P' // H.toBimoduleFunctor.toFunctor = Φ},
      IsProductVia E E' F G H.1 fun m n =>
        (eqToIso H.2).app ((E.functor.obj m).obj n) ≪≫ ι.app (m, n) := by
  let F₀ := F.toBimoduleFunctor
  let G₀ := G.toBimoduleFunctor
  have hK : IsBilinearOver
      (leftLinearPrecomp (F₀.toFunctor.prod G₀.toFunctor) (externalLeftLinearOver E'))
      (rightLinearPrecomp (F₀.toFunctor.prod G₀.toFunctor) (externalRightLinearOver E')) :=
    isBilinearOver_precomp _ (fun x y z => Prod.ext (F₀.middle x.1 y.1 z.1) (G₀.middle x.2 y.2 z.2))
      (isBilinearOver_external E')
  obtain ⟨_, _, hmid, hl, hr⟩ := exists_bimodule_structure (isCocontDense_tensProduct TA)
    (isCocontDense_tensProduct TB) (isCocontDense_product E.isDeligneKellyProduct) hΦ
    (isBilinearOver_external E) (isBilinearOver_ofNatIso hK ι)
  let H : P ⟶ P' :=
    { toBimoduleFunctor :=
        { toFunctor := Φ
          isRightExactLinear := hΦ.isRightExactLinear k
          middle := hmid }
      preservesColimits := hΦ.2.2 }
  have hH : IsProductVia E E' F G H fun m n => ι.app (m, n) :=
    ⟨fun f g => ι.hom.naturality (Prod.mkHom f g), fun a₁ a₂ m n =>
      (Category.assoc _ _ _).symm.trans (((Iso.eq_comp_inv
        ((MonoidalLeftAction.actionLeft P'.carrier (TA.functor.obj (a₁, a₂))).mapIso
          (ι.app (m, n)))).1 ((hl (a₁, a₂) (m, n)).trans (Category.assoc _ _ _).symm)).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))), fun m n b₁ b₂ =>
      (Category.assoc _ _ _).symm.trans (((Iso.eq_comp_inv
        ((MonoidalRightAction.actionRight P'.carrier (TB.functor.obj (b₁, b₂))).mapIso
          (ι.app (m, n)))).1 ((hr (m, n) (b₁, b₂)).trans (Category.assoc _ _ _).symm)).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)))⟩
  refine ⟨⟨H, rfl⟩, ?_, fun H' hH' => Subtype.ext (hH'.eq_of_eqToHom hH H'.2 fun m n => ?_)⟩
  · convert hH
    exact Iso.ext (Category.id_comp _)
  · simp

/-- Two bimodule functors have a product between any external products of their sources and of their
targets. -/
theorem exists_isProductVia (E : ExternalProduct M N TA TB P) (E' : ExternalProduct M' N' TA TB P')
    (F : M ⟶ M') (G : N ⟶ N') :
    ∃ (H : P ⟶ P') (e : ProductComparison E E' F G H), IsProductVia E E' F G H e := by
  have := P'.isLocallyPresentable
  let F₀ := F.toBimoduleFunctor.toFunctor
  let G₀ := G.toBimoduleFunctor.toFunctor
  let T' := Functor.uncurry.obj E'.functor
  let i : F₀ ⋙ E'.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G₀ ≅
      Functor.curry.obj (F₀.prod G₀ ⋙ T') :=
    NatIso.ofComponents (fun m => NatIso.ofComponents (fun n => Iso.refl _) (by simp [T']))
      fun f => by ext n; simp [T']
  obtain ⟨Φ, hΦ, ⟨ι⟩⟩ := exists_linearExtension
    (E.isDeligneKellyProduct.of_iso (Functor.currying.unitIso.app E.functor)) (F₀.prod G₀ ⋙ T')
    ((E'.isDeligneKellyProduct.isCocontinuousBilinear.precomp (isCocontinuousLinear F)
      (isCocontinuousLinear G)).of_iso i)
  obtain ⟨H, hH, -⟩ := existsUnique_isProductVia E E' F G hΦ ι
  exact ⟨H.1, _, hH⟩

end PrTensor.BimodCatB
