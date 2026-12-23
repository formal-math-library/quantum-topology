import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Crossing
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison.OfEndofunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift.LeftAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Identity

/-!
# The unit of the adjunction with the opposite

For a central algebra `C` paired with `D`, a composite `P` of `C` and `D` acts on `C` from the
right, extending multiplication from both sides. With `A` acting from the left through its
central functor this is a centred bimodule from the identity of `A` to `P`, the unit.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

section

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- Moving a central object past a product from the right and from the left agree. -/
theorem central_pass {v : V} (hv : HalfBraiding v) (e m c : V) :
    (e ◁ ((hv.β m).hom ≫ (λ_ m).inv ▷ v)) ▷ c ≫
        ((α_ e (𝟙_ V ⊗ m) v).inv ≫ (α_ e (𝟙_ V) m).inv ▷ v) ▷ c ≫ (α_ _ v c).hom ≫
          ((((ρ_ e).hom ≫ (λ_ e).inv) ▷ m) ⊗ₘ (hv.β c).hom) ≫
            ((α_ _ c v).inv ≫ ((α_ (𝟙_ V) e m).hom ▷ c ≫ (α_ (𝟙_ V) (e ⊗ m) c).hom) ▷ v) ≫
              (λ_ ((e ⊗ m) ⊗ c)).hom ▷ v ≫ (hv.β ((e ⊗ m) ⊗ c)).inv =
      (e ◁ (ρ_ (v ⊗ m)).inv) ▷ c ≫
        ((α_ e (v ⊗ m) (𝟙_ V)).inv ≫ (α_ e v m).inv ▷ 𝟙_ V) ▷ c ≫ (α_ _ (𝟙_ V) c).hom ≫
          (((hv.β e).inv ▷ m) ⊗ₘ ((λ_ c).hom ≫ (ρ_ c).inv)) ≫
            ((α_ _ c (𝟙_ V)).inv ≫ ((α_ v e m).hom ▷ c ≫ (α_ v (e ⊗ m) c).hom) ▷ 𝟙_ V) ≫
              (ρ_ _).hom := by
  have h : (e ◁ (ρ_ (v ⊗ m)).inv) ▷ c ≫
        ((α_ e (v ⊗ m) (𝟙_ V)).inv ≫ (α_ e v m).inv ▷ 𝟙_ V) ▷ c ≫ (α_ _ (𝟙_ V) c).hom ≫
          (((hv.β e).inv ▷ m) ⊗ₘ ((λ_ c).hom ≫ (ρ_ c).inv)) ≫
            ((α_ _ c (𝟙_ V)).inv ≫ ((α_ v e m).hom ▷ c ≫ (α_ v (e ⊗ m) c).hom) ▷ 𝟙_ V) ≫
              (ρ_ _).hom =
      (α_ e v m).inv ▷ c ≫ (((hv.β e).inv ▷ m) ▷ c ≫ (α_ v e m).hom ▷ c) ≫
        (α_ v (e ⊗ m) c).hom := by
    simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  have h' : (((hv.β e).inv ▷ m) ▷ c ≫ (α_ v e m).hom ▷ c) ≫ (α_ v (e ⊗ m) c).hom ≫
        (hv.β ((e ⊗ m) ⊗ c)).hom =
      (α_ e v m).hom ▷ c ≫ (e ◁ (hv.β m).hom) ▷ c ≫ (α_ e m v).inv ▷ c ≫
        (α_ (e ⊗ m) v c).hom ≫ (e ⊗ m) ◁ (hv.β c).hom ≫ (α_ (e ⊗ m) c v).inv := by
    rw [hv.monoidal (e ⊗ m) c, hv.monoidal e m]
    simp
  rw [h, ← cancel_mono (hv.β ((e ⊗ m) ⊗ c)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h' ⊢
  rw [h']
  simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

end

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebra

variable {C : CentralAlgebra A B}

/-- The braiding of `A` is carried to the inverse half-braiding by the first central functor. -/
theorem μ_left_map_swap (C : CentralAlgebra A B) (a b : A.carrier) :
    μ C.central.left b a ≫ C.central.left.map (β_ a b).inv =
      (β_ (C.central.left.obj a) (C.central.left.obj b)).inv ≫ μ C.central.left a b := by
  have h := Functor.LaxBraided.braided (F := C.central.left) a b
  rw [eq_comm, Iso.inv_comp_eq, ← reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The braiding of the reverse is carried to the inverse half-braiding by the second central
functor. -/
theorem μ_right_map_swap {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)
    (a b : B.carrier) :
    μ C.central.right b a ≫ C.central.right.map (β_ b a).hom =
      (β_ (C.central.right.obj a) (C.central.right.obj b)).inv ≫ μ C.central.right a b := by
  have h := C.central.right_braided a b
  rw [eq_comm, Iso.inv_comp_eq, ← reassoc_of% h, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

namespace MopPairing

variable {D : CentralAlgebra B A} (h : MopPairing C D) {P : CentralAlgebra A A}
  {γ : CentralAlgebraComposition C D P}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ h.pairAction)

/-- The right action of a composite, as endofunctors. -/
abbrev rightEndofunctor : P.carrier ⥤ C.carrier ⥤ C.carrier :=
  G ⋙ ObjectProperty.ι _

/-- The action of the first central functor of a composite is that of `C` from the right. -/
noncomputable def unitLeftIso :
    (P.central.left ⋙ DrinfeldCenter.forget P.carrier) ⋙ rightEndofunctor G ≅
      C.toTensorCat.centralRight C.central.left :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerRight γ.leftIso G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft C.leftFunctor (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (inclLeft C.carrier D.carrier) α ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight h.inclLeftIso C.toTensorCat.twoSidedTensor))
    (ObjectProperty.ι _)

/-- The action of the second central functor of a composite is that of `C` from the left. -/
noncomputable def unitRightIso :
    (P.central.right ⋙ DrinfeldCenter.forget P.carrier) ⋙ rightEndofunctor G ≅
      C.toTensorCat.centralLeft C.central.left :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerRight γ.rightIso G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft D.rightFunctor (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (inclRight C.carrier D.carrier) α ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight h.inclRightIso C.toTensorCat.twoSidedTensor ≪≫
              Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight h.rightIso (inclRight C.carrier C.carrierᴹᵒᵖ ⋙
          C.toTensorCat.twoSidedTensor))
    (ObjectProperty.ι _)

variable [NatTrans.IsMonoidal α.hom]

instance : NatTrans.IsMonoidal (h.unitLeftIso G α).hom := by
  have := γ.leftIso_isMonoidal
  unfold unitLeftIso
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_

instance : NatTrans.IsMonoidal (h.unitRightIso G α).hom := by
  have := γ.rightIso_isMonoidal
  unfold unitRightIso
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ |
    refine @NatTrans.IsMonoidal.whiskerRight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_

/-- `A` acts on `C` from the left through its central functor. -/
@[instance_reducible]
noncomputable def unitLeftAction (C : CentralAlgebra A B) :
    MonoidalLeftAction A.carrier C.carrier :=
  let := MonoidalCategory.selfLeftAction C.carrier
  restrictLeftAction C.leftFunctor C.carrier

attribute [local instance] unitLeftAction

/-- The comparison along the first central functor. -/
noncomputable def unitComparison :
    let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    CentralComparison P.central.left C.carrier :=
  CentralComparison.ofEndofunctor P.central.left (rightEndofunctor G) (h.unitLeftIso G α)
    (fun a b ↦ (β_ a b).inv) P.μ_left_map_swap (C.toTensorCat.toCentralRight C.central.left)
    (C.toTensorCat.toCentralRight_left C.central.left)
    (fun a _ _ g ↦ C.toTensorCat.toCentralRight_right C.central.left a g)
    (C.toTensorCat.toCentralRight_unit C.central.left)
    (C.toTensorCat.toCentralRight_tensor C.central.left _ C.μ_left_map_swap)

/-- The comparison along the second central functor. -/
noncomputable def unitComparisonRight :
    let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    CentralComparison P.central.right C.carrier :=
  CentralComparison.ofEndofunctor P.central.right (rightEndofunctor G) (h.unitRightIso G α)
    (fun a b ↦ (β_ b a).hom) P.μ_right_map_swap (C.toTensorCat.toCentralLeft C.central.left)
    (C.toTensorCat.toCentralLeft_left C.central.left)
    (fun a _ _ g ↦ C.toTensorCat.toCentralLeft_right C.central.left a g)
    (C.toTensorCat.toCentralLeft_unit C.central.left)
    (C.toTensorCat.toCentralLeft_tensor C.central.left _ fun a b ↦
      Functor.LaxBraided.braided (F := C.central.left) b a)

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
theorem unitLeftIso_hom_app (a : A.carrier) :
    (h.unitLeftIso G α).hom.app a = (G.map (γ.leftIso.hom.app a) ≫
      α.hom.app (C.leftFunctor.obj a, 𝟙_ D.carrier) ≫
        C.toTensorCat.twoSidedTensor.map (h.inclLeftIso.hom.app (C.leftFunctor.obj a))).hom := by
  simp [unitLeftIso]
  rfl

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
theorem unitRightIso_hom_app (a : A.carrier) :
    (h.unitRightIso G α).hom.app a = (G.map (γ.rightIso.hom.app a) ≫
      α.hom.app (𝟙_ C.carrier, D.rightFunctor.obj a) ≫
        C.toTensorCat.twoSidedTensor.map (h.inclRightIso.hom.app (D.rightFunctor.obj a) ≫
          (inclRight C.carrier C.carrierᴹᵒᵖ).map (h.rightIso.hom.app a))).hom := by
  simp [unitRightIso]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (congrArg InducedCategory.Hom.hom (C.toTensorCat.twoSidedTensor.map_comp _ _).symm))

/-- The crossing of pairs past an image of `A` on the right. -/
theorem unitLeftIso_crossing (a : A.carrier) (y : C.carrier × D.carrier) :
    μ G (P.central.left.obj a).1 (γ.proj.obj y) ≫
        G.map ((P.central.left.obj a).2.β (γ.proj.obj y)).hom ≫
          δ G (γ.proj.obj y) (P.central.left.obj a).1 ≫
            G.obj (γ.proj.obj y) ◁
                (G.map (γ.leftIso.hom.app a) ≫ α.hom.app (C.leftFunctor.obj a, 𝟙_ D.carrier) ≫
                  C.toTensorCat.twoSidedTensor.map
                    (h.inclLeftIso.hom.app (C.leftFunctor.obj a))) ≫
              α.hom.app y ▷ _ =
      (G.map (γ.leftIso.hom.app a) ≫ α.hom.app (C.leftFunctor.obj a, 𝟙_ D.carrier) ≫
          C.toTensorCat.twoSidedTensor.map (h.inclLeftIso.hom.app (C.leftFunctor.obj a))) ▷
            G.obj (γ.proj.obj y) ≫
        _ ◁ α.hom.app y ≫
          pairCrossing C.toTensorCat.twoSidedTensor (C.central.left.obj a) (𝟙_ _)
            (y.1, h.functor.obj y.2) :=
  crossing_map_comp (j := γ.proj) (G := G) α.hom
    (z := (C.leftFunctor.obj a, 𝟙_ D.carrier))
    (y := y) (((C.central.left.obj a).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter D.carrier)).2.β y.2).hom)
    (γ.leftIso.hom.app a) ((P.central.left.obj a).2.β (γ.proj.obj y)).hom (γ.leftIso_crossing a y)
    (C.toTensorCat.twoSidedTensor.map (h.inclLeftIso.hom.app (C.leftFunctor.obj a)))
    (pairCrossing C.toTensorCat.twoSidedTensor (C.central.left.obj a) (𝟙_ _)
      (y.1, h.functor.obj y.2))
    (pair_crossing_map _ _ _ _ _ (Prod.ext (by
      change (𝟙 _ ≫ ((C.central.left.obj a).2.β y.1).hom ≫ 𝟙 _) ≫ y.1 ◁ 𝟙 _ =
        𝟙 (C.central.left.obj a).1 ▷ y.1 ≫ ((C.central.left.obj a).2.β y.1).hom
      simp) (by
      change (μ h.functor (𝟙_ D.carrier) y.2 ≫ h.functor.map ((λ_ y.2).hom ≫ (ρ_ y.2).inv) ≫
          δ h.functor y.2 (𝟙_ D.carrier)) ≫ h.functor.obj y.2 ◁ η h.functor =
        η h.functor ▷ h.functor.obj y.2 ≫
          ((λ_ (h.functor.obj y.2)).hom ≫ (ρ_ (h.functor.obj y.2)).inv)
      simp)))

/-- The crossing of pairs past an image of `A` on the left. -/
theorem unitRightIso_crossing (a : A.carrier) (y : C.carrier × D.carrier) :
    μ G (P.central.right.obj a).1 (γ.proj.obj y) ≫
        G.map ((P.central.right.obj a).2.β (γ.proj.obj y)).hom ≫
          δ G (γ.proj.obj y) (P.central.right.obj a).1 ≫
            G.obj (γ.proj.obj y) ◁
                (G.map (γ.rightIso.hom.app a) ≫ α.hom.app (𝟙_ C.carrier, D.rightFunctor.obj a) ≫
                  C.toTensorCat.twoSidedTensor.map (h.inclRightIso.hom.app (D.rightFunctor.obj a) ≫
                    (inclRight C.carrier C.carrierᴹᵒᵖ).map (h.rightIso.hom.app a))) ≫
              α.hom.app y ▷ _ =
      (G.map (γ.rightIso.hom.app a) ≫ α.hom.app (𝟙_ C.carrier, D.rightFunctor.obj a) ≫
          C.toTensorCat.twoSidedTensor.map (h.inclRightIso.hom.app (D.rightFunctor.obj a) ≫
            (inclRight C.carrier C.carrierᴹᵒᵖ).map (h.rightIso.hom.app a))) ▷
            G.obj (γ.proj.obj y) ≫
        _ ◁ α.hom.app y ≫
          pairCrossing C.toTensorCat.twoSidedTensor (𝟙_ _)
            (DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a))
            (y.1, h.functor.obj y.2) :=
  crossing_map_comp (j := γ.proj) (G := G) α.hom
    (z := (𝟙_ C.carrier, D.rightFunctor.obj a))
    (y := y)
    (((𝟙_ (DrinfeldCenter C.carrier)).2.β y.1).hom ×ₘ ((D.central.right.obj a).2.β y.2).hom)
    (γ.rightIso.hom.app a) ((P.central.right.obj a).2.β (γ.proj.obj y)).hom
    (γ.rightIso_crossing a y)
    (C.toTensorCat.twoSidedTensor.map (h.inclRightIso.hom.app (D.rightFunctor.obj a) ≫
      (inclRight C.carrier C.carrierᴹᵒᵖ).map (h.rightIso.hom.app a)))
    (pairCrossing C.toTensorCat.twoSidedTensor (𝟙_ _)
      (DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a)) (y.1, h.functor.obj y.2))
    (pair_crossing_map _ _ _ _ _ (Prod.ext (by
      change (𝟙 _ ≫ ((λ_ y.1).hom ≫ (ρ_ y.1).inv) ≫ 𝟙 _) ≫ y.1 ◁ (𝟙 _ ≫ 𝟙 (𝟙_ C.carrier)) =
        (𝟙 _ ≫ 𝟙 (𝟙_ C.carrier)) ▷ y.1 ≫ (λ_ y.1).hom ≫ (ρ_ y.1).inv
      simp) (by
      change (μ h.functor (D.central.right.obj a).1 y.2 ≫
          h.functor.map ((D.central.right.obj a).2.β y.2).hom ≫
            δ h.functor y.2 (D.central.right.obj a).1) ≫
              h.functor.obj y.2 ◁ (𝟙 _ ≫ h.rightIso.hom.app a) =
        (𝟙 _ ≫ h.rightIso.hom.app a) ▷ h.functor.obj y.2 ≫
          ((DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a)).2.β (h.functor.obj y.2)).hom
      erw [Category.id_comp]
      simp only [Category.assoc]
      exact (congrArg (_ ≫ ·) (h.rightIso_crossing a y.2)).trans
        (Functor.Monoidal.μ_δ_assoc h.functor _ _ _))))

/-- The two comparisons give the same commutation of the actions. -/
theorem unitComparisonRight_middle
    (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
    (a : A.carrier) (m : C.carrier) (p : P.carrier) :
    let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    (h.unitComparisonRight G α).middle a m p = (h.unitComparison G α).middle a m p := by
  let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  have := C.toPresentableLinearCategory.isLocallyPresentable
  refine Iso.ext (γ.universal.hom_ext (hG (C.leftFunctor.obj a ⊗ m))
    ((hG m).comp (C.toTensorCat.isCocontinuousLinear_tensorLeft (C.leftFunctor.obj a)))
    (fun p ↦ ((h.unitComparisonRight G α).middle a m p).hom)
    (fun p ↦ ((h.unitComparison G α).middle a m p).hom)
    (fun u ↦ (h.unitComparisonRight G α).middle_naturality_right a m u)
    (fun u ↦ (h.unitComparison G α).middle_naturality_right a m u) ?_ p)
  intro c d
  have hμ : ∀ X Y, μ (ObjectProperty.ι (cocontinuousLinearFunctors k C.carrier C.carrier)) X Y =
      𝟙 _ := fun _ _ ↦ rfl
  have hδ : ∀ X Y, δ (ObjectProperty.ι (cocontinuousLinearFunctors k C.carrier C.carrier)) X Y =
      𝟙 _ := fun _ _ ↦ rfl
  change ((h.unitComparisonRight G α).middle a m (γ.proj.obj (c, d))).hom =
    ((h.unitComparison G α).middle a m (γ.proj.obj (c, d))).hom
  refine (CentralComparison.ofEndofunctor_middle P.central.right (rightEndofunctor G)
    (h.unitRightIso G α) (fun a b ↦ (β_ b a).hom) P.μ_right_map_swap
    (C.toTensorCat.toCentralLeft C.central.left) _ _ _ _ a m (γ.proj.obj (c, d))
    ((ObjectProperty.ι _).mapIso (α.app (c, d))) _
    (by
      rw [h.unitRightIso_hom_app G α a]
      simp only [comp_μ, comp_δ]
      erw [hμ, hδ, Category.id_comp, Category.comp_id]
      exact congrArg InducedCategory.Hom.hom (h.unitRightIso_crossing G α a (c, d)))).trans ?_
  refine Eq.trans ?_ (CentralComparison.ofEndofunctor_middle P.central.left (rightEndofunctor G)
    (h.unitLeftIso G α) (fun a b ↦ (β_ a b).inv) P.μ_left_map_swap
    (C.toTensorCat.toCentralRight C.central.left) _ _ _ _ a m (γ.proj.obj (c, d))
    ((ObjectProperty.ι _).mapIso (α.app (c, d))) _
    (by
      rw [h.unitLeftIso_hom_app G α a]
      simp only [comp_μ, comp_δ]
      erw [hμ, hδ, Category.id_comp, Category.comp_id]
      exact congrArg InducedCategory.Hom.hom (h.unitLeftIso_crossing G α a (c, d)))).symm
  let e := (h.functor.obj d).unmop
  let z := C.central.left.obj a
  have hp := (central_pass z.2 e m c).symm
  refine congrArg (_ ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  change ((e ◁ (ρ_ (z.1 ⊗ m)).inv) ▷ c ≫
      ((((α_ e (z.1 ⊗ m) (𝟙_ C.carrier)).inv ≫ (α_ e z.1 m).inv ▷ 𝟙_ C.carrier) ▷ c ≫
          (α_ _ (𝟙_ C.carrier) c).hom) ≫
        (((z.2.β e).inv ▷ m) ⊗ₘ ((λ_ c).hom ≫ (ρ_ c).inv)) ≫
          (α_ _ c (𝟙_ C.carrier)).inv ≫
            ((α_ z.1 e m).hom ▷ c ≫ (α_ z.1 (e ⊗ m) c).hom) ▷ 𝟙_ C.carrier)) ≫ (ρ_ _).hom =
    ((e ◁ ((z.2.β m).hom ≫ (λ_ m).inv ▷ z.1)) ▷ c ≫
      ((((α_ e (𝟙_ C.carrier ⊗ m) z.1).inv ≫ (α_ e (𝟙_ C.carrier) m).inv ▷ z.1) ▷ c ≫
          (α_ _ z.1 c).hom) ≫
        ((((ρ_ e).hom ≫ (λ_ e).inv) ▷ m) ⊗ₘ (z.2.β c).hom) ≫
          (α_ _ c z.1).inv ≫
            ((α_ (𝟙_ C.carrier) e m).hom ▷ c ≫ (α_ (𝟙_ C.carrier) (e ⊗ m) c).hom) ▷ z.1)) ≫
      (λ_ ((e ⊗ m) ⊗ c)).hom ▷ z.1 ≫ (z.2.β ((e ⊗ m) ⊗ c)).inv
  simp only [Category.assoc] at hp ⊢
  exact hp

/-- The unit of the adjunction of a central algebra with its opposite, for a composite of the two
acting on it: `A` acts from the left through its central functor and the composite from the right
by multiplication from both sides. -/
noncomputable def unit (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m)) :
    CenteredBimodule (CentralAlgebra.id A) P :=
  let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  let h₁ (a : A.carrier) : IsCocontinuousLinear k (MonoidalLeftAction.actionLeft C.carrier a) :=
    C.toTensorCat.isCocontinuousLinear_tensorLeft (C.leftFunctor.obj a)
  let h₂ (m : C.carrier) :
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight A.carrier m) :=
    IsCocontinuousLinear.comp
      (⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩ :
        IsCocontinuousLinear k C.leftFunctor)
      (C.toTensorCat.isCocontinuousLinear_tensorRight m)
  let h₃ (p : P.carrier) :
      IsCocontinuousLinear k (MonoidalRightAction.actionRight C.carrier p) := (G.obj p).property
  let h₄ (m : C.carrier) :
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft P.carrier m) := hG m
  { toPresentableLinearCategory := C.toPresentableLinearCategory
    leftAction := unitLeftAction C
    rightAction := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
    bimodule := (h.unitComparison G α).bimoduleCategory
      (fun a ↦ (h₁ a).isRightExactLinear k) (fun m ↦ (h₂ m).isRightExactLinear k)
      (fun p ↦ (h₃ p).isRightExactLinear k) (fun m ↦ (h₄ m).isRightExactLinear k)
    preservesColimits_left := fun a ↦ (h₁ a).preservesColimits
    preservesColimits_left' := fun m ↦ (h₂ m).preservesColimits
    preservesColimits_right := fun p ↦ (h₃ p).preservesColimits
    preservesColimits_right' := fun m ↦ (h₄ m).preservesColimits
    centeredLeft := (h.unitComparison G α).centeredLeft _ _ _ _
      fun a b ↦ Functor.LaxBraided.braided (F := P.central.left) a b
    centeredRight := (h.unitComparison G α).centeredRight _ _ _ _ (h.unitComparisonRight G α)
      (h.unitComparisonRight_middle G α hG) P.central.right_braided }

end MopPairing

end CentralAlgebra

end Canon
