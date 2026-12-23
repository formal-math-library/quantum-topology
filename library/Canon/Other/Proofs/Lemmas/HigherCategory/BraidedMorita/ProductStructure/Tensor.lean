import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.PairBifunctor
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Monoidal

/-!
# The tensor structure on a Deligne–Kelly product of tensor categories

A Deligne–Kelly product of the underlying categories of two tensor categories carries a monoidal
structure, cocontinuous and linear in each variable, for which the functor on pairs is monoidal:
it is a product of the tensor categories.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u₁ u₂ u

variable {k : Type w} [CommRing k]

/-- Cocontinuous linear endofunctors of a product and their transformations form a base for
extending tensor products. -/
theorem IsDeligneKellyProduct.isTensorBase {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] {box : C × D ⥤ P}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    IsTensorBase (fun G : P ⥤ P ↦ IsCocontinuousLinear k G) box fun _ _ _ ↦ False := by
  have := h.isLocallyPresentable
  exact IsTensorBase.of_bijective
    (fun F G hF hG ↦
      ⟨fun α β hαβ ↦ h.natTrans_ext_pairs hF hG fun x ↦ congr_app hαβ x,
        fun θ ↦
          (h.exists_natTrans_pairs hF hG θ).imp fun η hη ↦ NatTrans.ext (funext hη)⟩)
    (fun hF hG ↦ hF.comp hG) ⟨inferInstance, inferInstance, inferInstance⟩

variable {C D : TensorCat.{w, v, u} k} {P : PresentableLinearCategory.{w, v, u} k}
  {box : C.carrier × D.carrier ⥤ P.carrier}
  (h : IsDeligneKellyProduct k (Functor.curry.obj box))
include h

/-- The componentwise tensor product of pairs extends to the product. -/
theorem IsDeligneKellyProduct.nonempty_tensorExtension :
    Nonempty (TensorExtension (fun G : P.carrier ⥤ P.carrier ↦ IsCocontinuousLinear k G) box) := by
  have := P.isLocallyPresentable
  obtain ⟨T, hT, hT', e, he, he'⟩ := h.exists_bifunctor h
    (curriedTensor (C.carrier × D.carrier) ⋙ (Functor.whiskeringRight _ _ _).obj box)
    (fun x ↦ (h.isCocontinuousBilinear.prod_comp (C.isCocontinuousLinear_tensorLeft x.1)
      (D.isCocontinuousLinear_tensorLeft x.2) :))
    (fun y ↦ (h.isCocontinuousBilinear.prod_comp (C.isCocontinuousLinear_tensorRight y.1)
      (D.isCocontinuousLinear_tensorRight y.2) :))
  exact ⟨{ T := T, adm := hT, adm_flip := hT', e := e, e_left := he, e_right := he' }⟩

/-- The tensor product on a product of tensor categories. -/
noncomputable def IsDeligneKellyProduct.tensorExtension :
    TensorExtension (fun G : P.carrier ⥤ P.carrier ↦ IsCocontinuousLinear k G) box :=
  h.nonempty_tensorExtension.some

/-- The product of two tensor categories as a tensor category. -/
@[implicit_reducible]
noncomputable def IsDeligneKellyProduct.tensorCat : TensorCat.{w, v, u} k :=
  letI := h.tensorExtension.monoidalCategory h.isTensorBase h.tensorExtension.respects_none
  { toPresentableLinearCategory := P
    monoidalPreadditive :=
      h.tensorExtension.monoidalPreadditive h.isTensorBase h.tensorExtension.respects_none
        fun _ hG ↦ hG.additive
    monoidalLinear :=
      h.tensorExtension.monoidalLinear h.isTensorBase h.tensorExtension.respects_none
      (fun _ hG ↦ hG.additive) fun _ hG ↦ hG.linear
    preservesColimits_tensorLeft := fun X ↦
      haveI := (h.tensorExtension.adm X).preservesColimits
      preservesColimits_of_natIso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
            (Category.comp_id _).trans (Category.id_comp _).symm :
          h.tensorExtension.T.obj X ≅ tensorLeft X)
    preservesColimits_tensorRight := fun X ↦
      haveI := (h.tensorExtension.adm_flip X).preservesColimits
      preservesColimits_of_natIso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
            (Category.comp_id _).trans (Category.id_comp _).symm :
          h.tensorExtension.T.flip.obj X ≅ tensorRight X) }

/-- The functor on pairs exhibits the product as a product of tensor categories. -/
noncomputable def IsDeligneKellyProduct.tensorCatProduct :
    TensorCatProduct C D h.tensorCat where
  box := box
  monoidal := h.tensorExtension.monoidalFunctor h.isTensorBase h.tensorExtension.respects_none
  isDeligneKellyProduct := h

end Canon
