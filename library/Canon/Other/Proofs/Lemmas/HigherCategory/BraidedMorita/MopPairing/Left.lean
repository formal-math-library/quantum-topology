import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift.Mop
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing

/-!
# The left action of a paired central algebra

When a `B`-`A`-central algebra `D` is paired with an `A`-`B`-central algebra `C`, pairs of `D`
and `C` act on `C` from the left by multiplication from both sides, balanced over `A` by the
half-braidings, so composites of `D` and `C` act on `C` from the left.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebra.MopPairing

variable {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)

/-- Pairs of `D` and `C` act on `C` from the left, by multiplication from both sides. -/
abbrev copairAction :
    D.carrier × C.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ :=
  h.functor.prod (𝟭 C.carrier) ⋙ C.toTensorCat.twoSidedTensorMop

/-- Pairs with unit second component are carried to pairs with unit second component. -/
noncomputable def coinclLeftIso : inclLeft D.carrier C.carrier ⋙ h.functor.prod (𝟭 C.carrier) ≅
    h.functor ⋙ inclLeft C.carrierᴹᵒᵖ C.carrier :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

@[simp] theorem coinclLeftIso_hom_app_fst (d : D.carrier) :
    (h.coinclLeftIso.hom.app d).1 = 𝟙 (h.functor.obj d) := rfl

@[simp] theorem coinclLeftIso_hom_app_snd (d : D.carrier) :
    (h.coinclLeftIso.hom.app d).2 = 𝟙 (𝟙_ C.carrier) := rfl

instance : NatTrans.IsMonoidal h.coinclLeftIso.hom where
  unit := Prod.ext (by simp) (by simp; rfl)
  tensor c c' := Prod.ext (by simp) (by
    simp
    change (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _ =
      (𝟙 (𝟙_ C.carrier) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _
    simp)

/-- Pairs with unit first component are carried to pairs with unit first component. -/
noncomputable def coinclRightIso :
    inclRight D.carrier C.carrier ⋙ h.functor.prod (𝟭 C.carrier) ≅
      inclRight C.carrierᴹᵒᵖ C.carrier :=
  NatIso.ofComponents (fun c ↦ Iso.prod (Functor.Monoidal.εIso h.functor).symm (Iso.refl c))
    fun f ↦ Prod.ext (by simp [constUnit, Iso.prod]) (by simp [Iso.prod])

@[simp] theorem coinclRightIso_hom_app_fst (c : C.carrier) :
    (h.coinclRightIso.hom.app c).1 = η h.functor := rfl

@[simp] theorem coinclRightIso_hom_app_snd (c : C.carrier) :
    (h.coinclRightIso.hom.app c).2 = 𝟙 c := rfl

@[simp] theorem coinclRightIso_inv_app_fst (c : C.carrier) :
    (h.coinclRightIso.inv.app c).1 = ε h.functor := rfl

@[simp] theorem coinclRightIso_inv_app_snd (c : C.carrier) :
    (h.coinclRightIso.inv.app c).2 = 𝟙 c := rfl

instance : NatTrans.IsMonoidal h.coinclRightIso.hom where
  unit := Prod.ext (by
    simp
    change (ε h.functor ≫ h.functor.map (𝟙 _)) ≫ η h.functor = 𝟙 _
    simp) (by simp)
  tensor c c' := Prod.ext (by
    simp
    change (μ h.functor _ _ ≫ h.functor.map (λ_ (𝟙_ D.carrier)).hom) ≫ η h.functor =
      (η h.functor ⊗ₘ η h.functor) ≫ (λ_ (𝟙_ C.carrierᴹᵒᵖ)).hom
    simp [tensorHom_def]) (by simp)

/-- The two actions of `A` on `C` through pairs agree, by the half-braidings. -/
noncomputable def comiddle :
    D.rightFunctor ⋙ inclLeft D.carrier C.carrier ⋙ h.copairAction ≅
      C.leftFunctor ⋙ inclRight D.carrier C.carrier ⋙ h.copairAction :=
  Functor.isoWhiskerLeft D.rightFunctor
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight h.coinclLeftIso C.toTensorCat.twoSidedTensorMop ≪≫
          Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight h.rightIso (inclLeft C.carrierᴹᵒᵖ C.carrier ⋙
      C.toTensorCat.twoSidedTensorMop) ≪≫
    C.toTensorCat.leftShift C.central.left ≪≫
    Functor.isoWhiskerLeft C.leftFunctor
      (Functor.isoWhiskerRight h.coinclRightIso.symm C.toTensorCat.twoSidedTensorMop ≪≫
        Functor.associator _ _ _)

instance : NatTrans.IsMonoidal h.comiddle.hom := by
  unfold comiddle
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_

/-- The middle isomorphism is the shift between the two images. -/
theorem comiddle_hom_app (a : A.carrier) :
    h.comiddle.hom.app a =
      C.toTensorCat.twoSidedTensorMop.map (h.coinclLeftIso.hom.app ((D.central.right.obj a).1) ≫
          (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.rightIso.hom.app a)) ≫
        (C.toTensorCat.leftShift C.central.left).hom.app a ≫
          C.toTensorCat.twoSidedTensorMop.map
            (h.coinclRightIso.inv.app ((C.central.left.obj a).1)) := by
  simp only [comiddle, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Category.comp_id, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (C.toTensorCat.twoSidedTensorMop.map_comp _ _).symm)

/-- The middle isomorphism crosses pairs by the half-braidings. -/
theorem comiddle_crossing (a : A.carrier) (y : D.carrier × C.carrier) :
    δ h.copairAction ((D.central.right.obj a).1, 𝟙_ C.carrier) y ≫
        h.comiddle.hom.app a ▷ h.copairAction.obj y ≫
          μ h.copairAction (𝟙_ D.carrier, (C.central.left.obj a).1) y =
      h.copairAction.map (CentralAlgebraComposition.crossLeft a y) ≫
        whiskeredMiddle (l := fun a ↦ ((D.central.right.obj a).1, 𝟙_ C.carrier))
          (r := fun a ↦ (𝟙_ D.carrier, (C.central.left.obj a).1)) h.copairAction
          (fun a ↦ h.comiddle.hom.app a) y a ≫
            h.copairAction.map (CentralAlgebraComposition.crossRight a y) := by
  refine middle_whiskerRight_comp (h.functor.prod (𝟭 C.carrier)) C.toTensorCat.twoSidedTensorMop
    (fun a ↦ (C.toTensorCat.leftShift C.central.left).hom.app a)
    (fun a ↦ h.coinclLeftIso.hom.app ((D.central.right.obj a).1) ≫
      (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.rightIso.hom.app a))
    (fun a ↦ h.coinclRightIso.inv.app ((C.central.left.obj a).1))
    (fun a ↦ h.comiddle.hom.app a) h.comiddle_hom_app ?_ ?_
    (fun a y ↦ C.toTensorCat.leftShift_crossing C.central.left a y) a y
  · intro a y
    refine Prod.ext ?_ ?_
    · simp [CentralAlgebraComposition.crossLeft]
      exact (h.rightIso_crossing a y.1).symm
    · simp [CentralAlgebraComposition.crossLeft]
      change (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _) ▷ y.2 ≫ (λ_ y.2).hom ≫ (ρ_ y.2).inv =
        ((λ_ y.2).hom ≫ (ρ_ y.2).inv) ≫ y.2 ◁ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _)
      simp
  · intro a y
    refine Prod.ext ?_ ?_
    · simp [CentralAlgebraComposition.crossRight]
      change (_ ≫ _ ≫ _ ≫ _ ≫ δ h.functor (𝟙_ D.carrier) y.1 ≫ η h.functor ▷ _) ≫
          ε h.functor ▷ h.functor.obj y.1 ≫ μ h.functor (𝟙_ D.carrier) y.1 =
        h.functor.obj y.1 ◁ ε h.functor ≫ μ h.functor y.1 (𝟙_ D.carrier) ≫
          h.functor.map ((ρ_ y.1).hom ≫ (λ_ y.1).inv)
      simp
    · simp [CentralAlgebraComposition.crossRight]
      exact Category.comp_id _

/-- The left action of pairs is cocontinuous in each variable at every object. -/
theorem copairAction_isCocontinuousBilinear (m : C.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj (CentralAlgebraComposition.evalAt
      C.toPresentableLinearCategory (h.copairAction ⋙ unmopFunctor _) m)) where
  cocontinuousLinear_left d :=
    ((C.toTensorCat.isCocontinuousLinear_tensorRight m).comp
      (C.toTensorCat.isCocontinuousLinear_tensorRight (h.functor.obj d).unmop)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c c'} f ↦ by
        simp [copairAction, TensorCat.twoSidedTensorMop, TensorCat.twoSidedTensor,
          TensorCat.twoSidedObj]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  cocontinuousLinear_right c :=
    (h.cocontinuous.comp (C.toTensorCat.isCocontinuousLinear_tensorLeft (c ⊗ m))).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {d d'} f ↦ by
        change (c ⊗ m) ◁ (h.functor.map f).unmop ≫ 𝟙 _ =
          𝟙 _ ≫ ((𝟙 c ▷ m) ⊗ₘ (h.functor.map f).unmop)
        simp)

/-- A composite of `D` and `C` acts on `C` from the left, extending the action of pairs by the
half-braidings. -/
theorem exists_leftExtension {Q : CentralAlgebra B B} (γ : CentralAlgebraComposition D C Q) :
    ∃ (G : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) (_ : G.Monoidal)
      (α : γ.proj ⋙ G ≅ h.copairAction), NatTrans.IsMonoidal α.hom ∧
        (∀ m, IsCocontinuousLinear k
          ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m)) ∧
          ∀ a, G.map (γ.middle.hom.app a) ≫
              α.hom.app (𝟙_ D.carrier, (C.central.left.obj a).1) =
            α.hom.app ((D.central.right.obj a).1, 𝟙_ C.carrier) ≫ h.comiddle.hom.app a :=
  γ.exists_endofunctorExtension_mop C.toPresentableLinearCategory h.copairAction h.comiddle
    h.copairAction_isCocontinuousBilinear h.comiddle_crossing

end CentralAlgebra.MopPairing

end Canon
