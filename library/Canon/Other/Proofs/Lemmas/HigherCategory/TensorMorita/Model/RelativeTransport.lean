import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.UniverseLift
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedCode
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedEquivalence

/-!
# Relative tensor products of coded bimodule categories

A relative tensor product of finite bimodule categories is one of their codes: the universal
property against large test categories gives the one against small test categories, as balanced
functors do not change, up to equivalence, along equivalences of all the categories involved.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Definition 2.2.16.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section Pullback

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {M : Type u₄} [Category.{v₄} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {M' : Type u₅} [Category.{v₅} M'] [Abelian M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {N : Type u₆} [Category.{v₆} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {N' : Type u₇} [Category.{v₇} N'] [Abelian N'] [Linear k N']
  [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BimoduleCategory k D E N']
  {L : Type u₈} [Category.{v₈} L] [Preadditive L] [Linear k L]

/-- Pullback along equivalences of bimodule categories is an equivalence of categories of balanced
functors. -/
theorem BalancedFunctor.isEquivalence_pullbackFunctor {F : BimoduleFunctor k C D M' M}
    (hF : F.IsBimoduleEquivalence) {G : BimoduleFunctor k D E N' N}
    (hG : G.IsBimoduleEquivalence) :
    (BalancedFunctor.pullbackFunctor F.toFunctor G.toFunctor F.rightExactLinear
      G.rightExactLinear :
        BalancedFunctor k D M N L ⥤ BalancedFunctor k D M' N' L).IsEquivalence := by
  obtain ⟨Q, ⟨a⟩, ⟨a'⟩⟩ := hF
  obtain ⟨R, ⟨b⟩, ⟨b'⟩⟩ := hG
  obtain ⟨i⟩ := nonempty_pullbackFunctor_iso (L := L) F.toFunctor Q.toFunctor G.toFunctor
    R.toFunctor F.rightExactLinear Q.rightExactLinear G.rightExactLinear R.rightExactLinear
    { hom := a.hom.toNatTrans
      inv := a.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans a.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans a.inv_hom_id }
    { hom := b.hom.toNatTrans
      inv := b.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans b.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans b.inv_hom_id }
    (fun m d ↦ (Category.assoc _ _ _).symm.trans
      ((a.hom.right_comm m d).trans (Category.comp_id _)))
    (fun d n ↦ (Category.assoc _ _ _).symm.trans
      ((b.hom.left_comm d n).trans (Category.comp_id _)))
  obtain ⟨i'⟩ := nonempty_pullbackFunctor_iso (L := L) Q.toFunctor F.toFunctor R.toFunctor
    G.toFunctor Q.rightExactLinear F.rightExactLinear R.rightExactLinear G.rightExactLinear
    { hom := a'.hom.toNatTrans
      inv := a'.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans a'.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans a'.inv_hom_id }
    { hom := b'.hom.toNatTrans
      inv := b'.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans b'.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans b'.inv_hom_id }
    (fun m d ↦ (Category.assoc _ _ _).symm.trans
      ((a'.hom.right_comm m d).trans (Category.comp_id _)))
    (fun d n ↦ (Category.assoc _ _ _).symm.trans
      ((b'.hom.left_comm d n).trans (Category.comp_id _)))
  exact (CategoryTheory.Equivalence.mk _ _ i'.symm i).isEquivalence_functor

end Pullback

variable {k : Type w} [Field k] {C D E : FiniteTensorCat.{w, w, w + 1} k}
  {M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}
  {N : FiniteBimoduleCat.{w, w, w + 1} k D.carrier E.carrier}
  {R : FiniteBimoduleCat.{w, w, w + 1} k C.carrier E.carrier}

/-- A relative tensor product of finite bimodule categories is a relative tensor product of their
codes. -/
theorem BimoduleBalancedFunctor.isRelativeTensor_coded
    (B : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier R.carrier)
    (hB : B.toBalancedFunctor.IsRelativeTensor) :
    B.coded.toBalancedFunctor.IsRelativeTensor := fun L _ _ _ ↦ by
  let L' := UniverseLift.{w + 1, w} L
  let up : RightExactLinearFunctor k L L' :=
    ⟨UniverseLift.up L, UniverseLift.isRightExactLinear_up L k⟩
  have : up.obj.IsEquivalence := inferInstanceAs (UniverseLift.up.{w + 1, w} L).IsEquivalence
  have : R.encode.toFunctor.IsEquivalence :=
    inferInstanceAs R.codeEquivalence.symm.functor.IsEquivalence
  let W := (Functor.whiskeringRight R.code.Obj L L').obj up.obj ⋙
    (Functor.whiskeringLeft R.carrier R.code.Obj L').obj R.encode.toFunctor
  let pre : RightExactLinearFunctor k R.code.Obj L ⥤ RightExactLinearFunctor k R.carrier L' :=
    ObjectProperty.lift _ ((rightExactLinearFunctors k).ι ⋙ W)
      fun H ↦ R.encode.rightExactLinear.comp (H.property.comp up.property)
  have : pre.EssSurj := ⟨fun K ↦ by
    let down : RightExactLinearFunctor k L' L :=
      ⟨UniverseLift.downFunctor L, inferInstance, ⟨fun _ _ ↦ rfl⟩, inferInstance⟩
    refine ⟨⟨R.codeEquivalence.functor ⋙ K.obj ⋙ down.obj,
      (IsRightExactLinear.comp ⟨inferInstance, inferInstance, inferInstance⟩
        (K.property.comp down.property))⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact NatIso.ofComponents (fun r ↦ K.obj.mapIso (R.codeEquivalence.counitIso.app r))
      fun {r r'} f ↦ (K.obj.map_comp _ _).symm.trans
        ((congrArg K.obj.map (R.codeEquivalence.counitIso.hom.naturality f)).trans
          (K.obj.map_comp _ _))⟩
  have : W.IsEquivalence := inferInstance
  have : pre.Faithful :=
    ⟨fun {_ _} f g h ↦ ObjectProperty.hom_ext _ (W.map_injective (congrArg (fun t ↦ t.hom) h :))⟩
  have : pre.Full :=
    ⟨fun {_ _} f ↦ ⟨ObjectProperty.homMk (W.preimage f.hom),
      ObjectProperty.hom_ext _ (W.map_preimage f.hom)⟩⟩
  have : pre.IsEquivalence := { }
  let Φ := (BalancedFunctor.restrictFunctor D.decode :
    BalancedFunctor k D.carrier M.carrier N.carrier L' ⥤ _)
  have : Φ.IsEquivalence := BalancedFunctor.isEquivalence_restrictFunctor D.decode
  have := BalancedFunctor.isEquivalence_pullbackFunctor (L := L') M.isBimoduleEquivalence_decode
    N.isBimoduleEquivalence_decode
  have := hB L'
  let T := pre ⋙ B.toBalancedFunctor.postcomp L' ⋙ Φ ⋙
    BalancedFunctor.pullbackFunctor M.decode.toFunctor N.decode.toFunctor
      M.decode.rightExactLinear N.decode.rightExactLinear
  let S := B.coded.toBalancedFunctor.postcomp L ⋙ BalancedFunctor.postcompFunctor up
  have i : T ≅ S := NatIso.ofComponents
    (fun H ↦
      { hom :=
          { toNatTrans := 𝟙 (T.obj H).toFunctor
            comm := fun m d n ↦ by
              refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
              exact ((congrArg up.obj.map (congrArg H.obj.map
                ((R.encode.toFunctor.map_comp _ _).trans
                  (congrArg (_ ≫ ·) (R.encode.toFunctor.map_comp _ _))))).trans
                ((congrArg up.obj.map ((H.obj.map_comp _ _).trans
                  (congrArg (_ ≫ ·) (H.obj.map_comp _ _)))).trans
                  ((up.obj.map_comp _ _).trans (congrArg (_ ≫ ·) (up.obj.map_comp _ _))))).symm }
        inv :=
          { toNatTrans := 𝟙 (T.obj H).toFunctor
            comm := fun m d n ↦ by
              refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
              exact (congrArg up.obj.map (congrArg H.obj.map
                ((R.encode.toFunctor.map_comp _ _).trans
                  (congrArg (_ ≫ ·) (R.encode.toFunctor.map_comp _ _))))).trans
                ((congrArg up.obj.map ((H.obj.map_comp _ _).trans
                  (congrArg (_ ≫ ·) (H.obj.map_comp _ _)))).trans
                  ((up.obj.map_comp _ _).trans (congrArg (_ ≫ ·) (up.obj.map_comp _ _)))) }
        hom_inv_id := BalancedFunctor.hom_ext (Category.id_comp _)
        inv_hom_id := BalancedFunctor.hom_ext (Category.id_comp _) })
    fun {H H'} f ↦ BalancedFunctor.hom_ext <| by
      ext m n
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have : S.IsEquivalence := Functor.isEquivalence_of_iso i
  have := Functor.Faithful.of_comp (B.coded.toBalancedFunctor.postcomp L)
    (BalancedFunctor.postcompFunctor up)
  have := Functor.Full.of_comp_faithful (B.coded.toBalancedFunctor.postcomp L)
    (BalancedFunctor.postcompFunctor up)
  have : (B.coded.toBalancedFunctor.postcomp L).EssSurj := ⟨fun F ↦
    ⟨S.objPreimage ((BalancedFunctor.postcompFunctor up).obj F),
      ⟨(BalancedFunctor.postcompFunctor up).preimageIso (S.objObjPreimageIso _)⟩⟩⟩
  exact { }

end Canon

end
