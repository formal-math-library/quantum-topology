import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Precomp
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeAction

/-!
# Pairing a central algebra with its opposite

A `B`-`A`-central algebra `D` is paired with an `A`-`B`-central algebra `C` by a monoidal functor
to the opposite of `C` that respects the central structures. Pairs of `C` and `D` then act on `C`
from both sides, balanced over `B` by the half-braidings, so composites of `C` and `D` act on `C`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebra

/-- A monoidal functor from `D` to the opposite of `C` that carries the central functors of `D`
to those of the opposite, half-braidings included. -/
structure MopPairing (C : CentralAlgebra A B) (D : CentralAlgebra B A) where
  /-- The functor to the opposite. -/
  functor : D.carrier ⥤ C.carrierᴹᵒᵖ
  [monoidal : functor.Monoidal]
  cocontinuous : IsCocontinuousLinear k (functor ⋙ unmopFunctor C.carrier)
  /-- It carries the central functor of `B`. -/
  leftIso : D.leftFunctor ⋙ functor ≅
    (C.central.right ⋙ DrinfeldCenter.mopFunctor) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ
  leftIso_isMonoidal : NatTrans.IsMonoidal leftIso.hom
  leftIso_crossing (b : B.carrier) (d : D.carrier) :
    functor.map ((D.central.left.obj b).2.β d).hom ≫ δ functor d _ ≫
        functor.obj d ◁ leftIso.hom.app b =
      δ functor _ d ≫ leftIso.hom.app b ▷ functor.obj d ≫
        ((DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)).2.β (functor.obj d)).hom
  /-- It carries the central functor of `A`. -/
  rightIso : D.rightFunctor ⋙ functor ≅
    (C.central.left ⋙ DrinfeldCenter.mopFunctorInv) ⋙ DrinfeldCenter.forget C.carrierᴹᵒᵖ
  rightIso_isMonoidal : NatTrans.IsMonoidal rightIso.hom
  rightIso_crossing (a : A.carrier) (d : D.carrier) :
    functor.map ((D.central.right.obj a).2.β d).hom ≫ δ functor d _ ≫
        functor.obj d ◁ rightIso.hom.app a =
      δ functor _ d ≫ rightIso.hom.app a ▷ functor.obj d ≫
        ((DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a)).2.β (functor.obj d)).hom

namespace MopPairing

variable {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)

instance : h.functor.Monoidal := h.monoidal

instance : NatTrans.IsMonoidal h.leftIso.hom := h.leftIso_isMonoidal

instance : NatTrans.IsMonoidal h.rightIso.hom := h.rightIso_isMonoidal

/-- Pairs of `C` and `D` act on `C` from the right, by multiplication from both sides. -/
abbrev pairAction : C.carrier × D.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier :=
  (𝟭 C.carrier).prod h.functor ⋙ C.toTensorCat.twoSidedTensor

/-- Pairs with unit second component are carried to pairs with unit second component. -/
noncomputable def inclLeftIso : inclLeft C.carrier D.carrier ⋙ (𝟭 C.carrier).prod h.functor ≅
    inclLeft C.carrier C.carrierᴹᵒᵖ :=
  NatIso.ofComponents (fun c ↦ Iso.prod (Iso.refl c) (Functor.Monoidal.εIso h.functor).symm)
    fun f ↦ Prod.ext (by simp [Iso.prod]) (by simp [constUnit, Iso.prod])

@[simp] theorem inclLeftIso_hom_app_fst (c : C.carrier) :
    (h.inclLeftIso.hom.app c).1 = 𝟙 c := rfl

@[simp] theorem inclLeftIso_hom_app_snd (c : C.carrier) :
    (h.inclLeftIso.hom.app c).2 = η h.functor := rfl

instance : NatTrans.IsMonoidal h.inclLeftIso.hom where
  unit := Prod.ext (by simp) (by
    simp
    change (ε h.functor ≫ h.functor.map (𝟙 _)) ≫ η h.functor = 𝟙 _
    simp)
  tensor c c' := Prod.ext (by simp) (by
    simp
    change (μ h.functor _ _ ≫ h.functor.map (λ_ (𝟙_ D.carrier)).hom) ≫ η h.functor =
      (η h.functor ⊗ₘ η h.functor) ≫ (λ_ (𝟙_ C.carrierᴹᵒᵖ)).hom
    simp [tensorHom_def])

/-- Pairs with unit first component are carried to pairs with unit first component. -/
noncomputable def inclRightIso : inclRight C.carrier D.carrier ⋙ (𝟭 C.carrier).prod h.functor ≅
    h.functor ⋙ inclRight C.carrier C.carrierᴹᵒᵖ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

@[simp] theorem inclRightIso_hom_app_fst (d : D.carrier) :
    (h.inclRightIso.hom.app d).1 = 𝟙 (𝟙_ C.carrier) := rfl

@[simp] theorem inclRightIso_hom_app_snd (d : D.carrier) :
    (h.inclRightIso.hom.app d).2 = 𝟙 (h.functor.obj d) := rfl

@[simp] theorem inclRightIso_inv_app_fst (d : D.carrier) :
    (h.inclRightIso.inv.app d).1 = 𝟙 (𝟙_ C.carrier) := rfl

@[simp] theorem inclRightIso_inv_app_snd (d : D.carrier) :
    (h.inclRightIso.inv.app d).2 = 𝟙 (h.functor.obj d) := rfl

instance : NatTrans.IsMonoidal h.inclRightIso.hom where
  unit := Prod.ext (by simp; rfl) (by simp)
  tensor c c' := Prod.ext (by
    simp
    change (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _ =
      (𝟙 (𝟙_ C.carrier) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _
    simp) (by simp)

/-- A pair with unit second component acts by multiplication from the right. -/
noncomputable def pairActionTensorRight (m : C.carrier) :
    (h.pairAction.obj (m, 𝟙_ D.carrier)).obj ≅ tensorRight m :=
  NatIso.ofComponents (fun x ↦ whiskerRightIso
    (whiskerRightIso (Functor.Monoidal.εIso h.functor).symm.unmop x ≪≫ λ_ x) m) fun {x y} g ↦ by
    change ((h.functor.obj (𝟙_ D.carrier)).unmop ◁ g) ▷ m ≫
        ((η h.functor).unmop ▷ y ≫ (λ_ y).hom) ▷ m =
      ((η h.functor).unmop ▷ x ≫ (λ_ x).hom) ▷ m ≫ g ▷ m
    simp only [← comp_whiskerRight, Category.assoc, ← leftUnitor_naturality,
      whisker_exchange_assoc]
    rfl

/-- The two actions of `B` on `C` through pairs agree, by the half-braidings. -/
noncomputable def middle :
    C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ h.pairAction ≅
      D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ h.pairAction :=
  Functor.isoWhiskerLeft C.rightFunctor
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight h.inclLeftIso C.toTensorCat.twoSidedTensor) ≪≫
    C.toTensorCat.rightShift C.central.right ≪≫
    Functor.isoWhiskerRight h.leftIso.symm (inclRight C.carrier C.carrierᴹᵒᵖ ⋙
      C.toTensorCat.twoSidedTensor) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D.leftFunctor ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h.inclRightIso.symm C.toTensorCat.twoSidedTensor ≪≫
        Functor.associator _ _ _)

instance : NatTrans.IsMonoidal h.middle.hom := by
  unfold middle
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact inferInstance
  refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact inferInstance
  refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact inferInstance
  refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  · exact inferInstance
  exact inferInstance

/-- The middle isomorphism is the shift between the two images. -/
theorem middle_hom_app (b : B.carrier) :
    h.middle.hom.app b =
      C.toTensorCat.twoSidedTensor.map (h.inclLeftIso.hom.app ((C.central.right.obj b).1)) ≫
        (C.toTensorCat.rightShift C.central.right).hom.app b ≫
          C.toTensorCat.twoSidedTensor.map ((inclRight C.carrier C.carrierᴹᵒᵖ).map
              (h.leftIso.inv.app b) ≫ h.inclRightIso.inv.app ((D.central.left.obj b).1)) := by
  simp only [middle, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app]
  simp only [Category.comp_id, Category.id_comp]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (C.toTensorCat.twoSidedTensor.map_comp _ _).symm)

/-- The crossing condition on the image of `B`, read backwards. -/
theorem leftIso_crossing_inv (b : B.carrier) (d : D.carrier) :
    ((DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)).2.β (h.functor.obj d)).inv ≫
        h.leftIso.inv.app b ▷ h.functor.obj d ≫ μ h.functor (D.central.left.obj b).1 d =
      h.functor.obj d ◁ h.leftIso.inv.app b ≫ μ h.functor d (D.central.left.obj b).1 ≫
        h.functor.map ((D.central.left.obj b).2.β d).inv := by
  have key : ∀ {L R X : C.carrierᴹᵒᵖ} {Y Z : C.carrierᴹᵒᵖ} (β : R ⊗ X ≅ X ⊗ R) (e : L ≅ R)
      (m₁ : L ⊗ X ≅ Y) (m₂ : X ⊗ L ≅ Z) (g : Y ≅ Z),
      g.hom ≫ m₂.inv ≫ X ◁ e.hom = m₁.inv ≫ e.hom ▷ X ≫ β.hom →
      β.inv ≫ e.inv ▷ X ≫ m₁.hom = X ◁ e.inv ≫ m₂.hom ≫ g.inv := fun {L R X Y Z} β e m₁ m₂ g H ↦ by
    rw [← cancel_mono g.hom, ← cancel_mono m₂.inv, ← cancel_mono (X ◁ e.hom)]
    simp [H]
  exact key _ (h.leftIso.app b) (Functor.Monoidal.μIso h.functor _ d)
    (Functor.Monoidal.μIso h.functor d _) (h.functor.mapIso ((D.central.left.obj b).2.β d))
    (h.leftIso_crossing b d)

/-- The middle isomorphism crosses pairs by the half-braidings. -/
theorem middle_crossing (b : B.carrier) (y : C.carrier × D.carrier) :
    δ h.pairAction ((C.central.right.obj b).1, 𝟙_ D.carrier) y ≫
        h.middle.hom.app b ▷ h.pairAction.obj y ≫
          μ h.pairAction (𝟙_ C.carrier, (D.central.left.obj b).1) y =
      h.pairAction.map (CentralAlgebraComposition.crossLeft b y) ≫
        whiskeredMiddle (l := fun b ↦ ((C.central.right.obj b).1, 𝟙_ D.carrier))
          (r := fun b ↦ (𝟙_ C.carrier, (D.central.left.obj b).1)) h.pairAction
          (fun b ↦ h.middle.hom.app b) y b ≫
            h.pairAction.map (CentralAlgebraComposition.crossRight b y) := by
  refine middle_whiskerRight_comp ((𝟭 C.carrier).prod h.functor) C.toTensorCat.twoSidedTensor
    (fun b ↦ (C.toTensorCat.rightShift C.central.right).hom.app b)
    (fun b ↦ h.inclLeftIso.hom.app ((C.central.right.obj b).1))
    (fun b ↦ (inclRight C.carrier C.carrierᴹᵒᵖ).map (h.leftIso.inv.app b) ≫
      h.inclRightIso.inv.app ((D.central.left.obj b).1))
    (fun b ↦ h.middle.hom.app b) h.middle_hom_app ?_ ?_
    (fun b y ↦ C.toTensorCat.rightShift_crossing C.central.right b y) b y
  · intro b y
    refine Prod.ext ?_ ?_
    · simp [CentralAlgebraComposition.crossLeft]
      exact Category.id_comp _
    · simp [CentralAlgebraComposition.crossLeft]
      change δ h.functor (𝟙_ D.carrier) y.2 ≫ η h.functor ▷ h.functor.obj y.2 ≫
          ε h.functor ▷ h.functor.obj y.2 ≫ μ h.functor (𝟙_ D.carrier) y.2 ≫
            h.functor.map (λ_ y.2).hom ≫ h.functor.map (ρ_ y.2).inv ≫
              δ h.functor y.2 (𝟙_ D.carrier) ≫ h.functor.obj y.2 ◁ η h.functor =
        h.functor.map ((λ_ y.2).hom ≫ (ρ_ y.2).inv) ≫
          δ h.functor y.2 (𝟙_ D.carrier) ≫ h.functor.obj y.2 ◁ η h.functor
      simp
  · intro b y
    refine Prod.ext ?_ ?_
    · simp [CentralAlgebraComposition.crossRight]
      change ((ρ_ y.1).hom ≫ (λ_ y.1).inv) ≫ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _) ▷ y.1 =
        y.1 ◁ (𝟙 (𝟙_ C.carrier) ≫ 𝟙 _) ≫ ((ρ_ y.1).hom ≫ (λ_ y.1).inv)
      simp
    · simp [CentralAlgebraComposition.crossRight]
      exact h.leftIso_crossing_inv b y.2

/-- The action of pairs is cocontinuous in each variable at every object. -/
theorem pairAction_isCocontinuousBilinear (m : C.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj
      (CentralAlgebraComposition.evalAt C.toPresentableLinearCategory h.pairAction m)) where
  cocontinuousLinear_left c :=
    ((h.cocontinuous.comp (C.toTensorCat.isCocontinuousLinear_tensorRight m)).comp
      (C.toTensorCat.isCocontinuousLinear_tensorRight c)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {d d'} f ↦ by
        simp [pairAction, TensorCat.twoSidedTensor, TensorCat.twoSidedObj]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  cocontinuousLinear_right d :=
    (C.toTensorCat.isCocontinuousLinear_tensorLeft ((h.functor.obj d).unmop ⊗ m)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c c'} f ↦ by
        simp [pairAction, TensorCat.twoSidedTensor, TensorCat.twoSidedObj])

/-- A composite of `C` and `D` acts on `C` from the right, extending the action of pairs by the
half-braidings. -/
theorem exists_rightExtension {P : CentralAlgebra A A} (γ : CentralAlgebraComposition C D P) :
    ∃ (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) (_ : G.Monoidal)
      (α : γ.proj ⋙ G ≅ h.pairAction), NatTrans.IsMonoidal α.hom ∧
        (∀ m, IsCocontinuousLinear k ((G ⋙ ObjectProperty.ι _).flip.obj m)) ∧
          ∀ b, G.map (γ.middle.hom.app b) ≫
              α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
            α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b :=
  γ.exists_endofunctorExtension C.toPresentableLinearCategory h.pairAction h.middle
    h.pairAction_isCocontinuousBilinear h.middle_crossing

end MopPairing

end CentralAlgebra

end Canon
