import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Crossing
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison.LeftEndofunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralShift.RightAction
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Unit

/-!
# The counit of the adjunction with the opposite

For a central algebra `C` paired with `D`, a composite `Q` of `D` and `C` acts on `C` from the
left, extending multiplication from both sides. With `B` acting from the right through its
central functor this is a centred bimodule from `Q` to the identity of `B`, the counit.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] endofunctorMonoidalCategory

section

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- Moving a central object past a product to the right from either side agree. -/
theorem central_pass_right {z : V} (hz : HalfBraiding z) (c m e : V) :
    (λ_ ((c ⊗ m) ⊗ e)).inv ▷ z ≫
        ((((α_ (𝟙_ V) (c ⊗ m) e).inv ≫ (α_ (𝟙_ V) c m).inv ▷ e) ▷ z ≫ (α_ _ e z).hom) ≫
          ((((λ_ c).hom ≫ (ρ_ c).inv) ▷ m) ⊗ₘ (hz.β e).inv) ≫
            (α_ _ z e).inv ≫
              ((α_ c (𝟙_ V) m).hom ▷ z ≫ (α_ c (𝟙_ V ⊗ m) z).hom) ▷ e) ≫
          (c ◁ (λ_ m).hom ▷ z) ▷ e =
      ((hz.β ((c ⊗ m) ⊗ e)).inv ≫ (ρ_ (z ⊗ ((c ⊗ m) ⊗ e))).inv) ≫
        ((((α_ z (c ⊗ m) e).inv ≫ (α_ z c m).inv ▷ e) ▷ 𝟙_ V ≫ (α_ _ e (𝟙_ V)).hom) ≫
          (((hz.β c).hom ▷ m) ⊗ₘ ((ρ_ e).hom ≫ (λ_ e).inv)) ≫
            (α_ _ (𝟙_ V) e).inv ≫
              ((α_ c z m).hom ▷ 𝟙_ V ≫ (α_ c (z ⊗ m) (𝟙_ V)).hom) ▷ e) ≫
          (c ◁ ((ρ_ (z ⊗ m)).hom ≫ (hz.β m).hom)) ▷ e := by
  rw [← cancel_epi (hz.β ((c ⊗ m) ⊗ e)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [hz.monoidal (c ⊗ m) e, hz.monoidal c m]
  simp only [tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  calc _ = ((α_ z (c ⊗ m) e).inv ≫ ((α_ z c m).inv ≫ (hz.β c).hom ▷ m ≫ (α_ c z m).hom ≫
        c ◁ (hz.β m).hom ≫ (α_ c m z).inv) ▷ e) ≫ (α_ (c ⊗ m) z e).hom ≫
          (c ⊗ m) ◁ ((hz.β e).hom ≫ (hz.β e).inv) ≫ (α_ (c ⊗ m) z e).inv ≫
            (α_ c m z).hom ▷ e := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.assoc]
        monoidal

end

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebra

/-- The second central functor carries the inverse braiding to the half-braiding. -/
theorem μ_right_map_swap_inv {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)
    (a b : B.carrier) :
    μ C.central.right a b ≫ C.central.right.map (β_ b a).inv =
      (β_ (C.central.right.obj a) (C.central.right.obj b)).hom ≫ μ C.central.right b a :=
  C.central.right_braided a b

namespace MopPairing

variable {C : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D)
  {Q : CentralAlgebra B B} {γ : CentralAlgebraComposition D C Q}
  (G : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ h.copairAction)

/-- The left action of a composite, as endofunctors. -/
abbrev leftEndofunctor : Q.carrier ⥤ (C.carrier ⥤ C.carrier)ᴹᵒᵖ :=
  G ⋙ cocontinuousMopι

/-- The action of the first central functor of a composite is right multiplication, directly. -/
noncomputable def counitLeftIso :
    (Q.central.left ⋙ DrinfeldCenter.forget Q.carrier) ⋙ leftEndofunctor G ≅
      C.toTensorCat.coCentralRight C.central.right :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerRight γ.leftIso G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft D.leftFunctor (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (inclLeft D.carrier C.carrier) α ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight h.coinclLeftIso C.toTensorCat.twoSidedTensorMop ≪≫
              Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight h.leftIso (inclLeft C.carrierᴹᵒᵖ C.carrier ⋙
          C.toTensorCat.twoSidedTensorMop))
    cocontinuousMopι

/-- The action of the second central functor of a composite is right multiplication, by the
half-braidings. -/
noncomputable def counitRightIso :
    (Q.central.right ⋙ DrinfeldCenter.forget Q.carrier) ⋙ leftEndofunctor G ≅
      C.toTensorCat.coCentralLeft C.central.right :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.isoWhiskerRight γ.rightIso G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft C.rightFunctor (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (inclRight D.carrier C.carrier) α ≪≫
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight h.coinclRightIso C.toTensorCat.twoSidedTensorMop))
    cocontinuousMopι

variable [NatTrans.IsMonoidal α.hom]

instance : NatTrans.IsMonoidal (h.counitLeftIso G α).hom := by
  have := γ.leftIso_isMonoidal
  unfold counitLeftIso
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ |
    refine @NatTrans.IsMonoidal.whiskerRight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_

instance : NatTrans.IsMonoidal (h.counitRightIso G α).hom := by
  have := γ.rightIso_isMonoidal
  unfold counitRightIso
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_

/-- `B` acts on `C` from the right through its central functor. -/
@[instance_reducible]
noncomputable def counitRightAction (C : CentralAlgebra A B) :
    MonoidalRightAction B.carrier C.carrier :=
  letI := MonoidalCategory.selRightfAction C.carrier
  restrictRightAction C.rightFunctor C.carrier

attribute [local instance] counitRightAction

/-- The comparison along the first central functor. -/
noncomputable def counitComparison :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor G)
    LeftCentralComparison Q.central.left C.carrier :=
  LeftCentralComparison.ofEndofunctor Q.central.left (leftEndofunctor G) (h.counitLeftIso G α)
    (fun a b ↦ (β_ a b).inv) Q.μ_left_map_swap (C.toTensorCat.ofCoCentralRight C.central.right)
    (C.toTensorCat.ofCoCentralRight_left C.central.right)
    (fun a _ _ g ↦ C.toTensorCat.ofCoCentralRight_right C.central.right a g)
    (C.toTensorCat.ofCoCentralRight_unit C.central.right)
    (C.toTensorCat.ofCoCentralRight_tensor C.central.right _ C.μ_right_map_swap_inv)

/-- The comparison along the second central functor. -/
noncomputable def counitComparisonRight :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor G)
    LeftCentralComparison Q.central.right C.carrier :=
  LeftCentralComparison.ofEndofunctor Q.central.right (leftEndofunctor G) (h.counitRightIso G α)
    (fun a b ↦ (β_ b a).hom) Q.μ_right_map_swap (C.toTensorCat.ofCoCentralLeft C.central.right)
    (C.toTensorCat.ofCoCentralLeft_left C.central.right)
    (fun a _ _ g ↦ C.toTensorCat.ofCoCentralLeft_right C.central.right a g)
    (C.toTensorCat.ofCoCentralLeft_unit C.central.right)
    (C.toTensorCat.ofCoCentralLeft_tensor C.central.right _ fun a b ↦ C.μ_right_map_swap b a)

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
theorem counitLeftIso_hom_app (b : B.carrier) :
    (h.counitLeftIso G α).hom.app b = cocontinuousMopι.map (G.map (γ.leftIso.hom.app b) ≫
      α.hom.app (D.leftFunctor.obj b, 𝟙_ C.carrier) ≫
        C.toTensorCat.twoSidedTensorMop.map (h.coinclLeftIso.hom.app (D.leftFunctor.obj b) ≫
          (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.leftIso.hom.app b))) := by
  simp [counitLeftIso]
  exact congrArg (_ ≫ ·) (Eq.trans
    (congrArg (_ ≫ ·) ((cocontinuousMopι.map_comp _ _).symm.trans
      (congrArg cocontinuousMopι.map (C.toTensorCat.twoSidedTensorMop.map_comp _ _).symm)))
    (cocontinuousMopι.map_comp _ _).symm)

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
theorem counitRightIso_hom_app (b : B.carrier) :
    (h.counitRightIso G α).hom.app b = cocontinuousMopι.map (G.map (γ.rightIso.hom.app b) ≫
      α.hom.app (𝟙_ D.carrier, C.rightFunctor.obj b) ≫
        C.toTensorCat.twoSidedTensorMop.map (h.coinclRightIso.hom.app (C.rightFunctor.obj b))) := by
  simp [counitRightIso]
  rfl

/-- The crossing of pairs past an image of `B` acting from the right directly. -/
theorem counitLeftIso_crossing (b : B.carrier) (y : D.carrier × C.carrier) :
    μ G (Q.central.left.obj b).1 (γ.proj.obj y) ≫
        G.map ((Q.central.left.obj b).2.β (γ.proj.obj y)).hom ≫
          δ G (γ.proj.obj y) (Q.central.left.obj b).1 ≫
            G.obj (γ.proj.obj y) ◁
                (G.map (γ.leftIso.hom.app b) ≫ α.hom.app (D.leftFunctor.obj b, 𝟙_ C.carrier) ≫
                  C.toTensorCat.twoSidedTensorMop.map
                    (h.coinclLeftIso.hom.app (D.leftFunctor.obj b) ≫
                      (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.leftIso.hom.app b))) ≫
              α.hom.app y ▷ _ =
      (G.map (γ.leftIso.hom.app b) ≫ α.hom.app (D.leftFunctor.obj b, 𝟙_ C.carrier) ≫
          C.toTensorCat.twoSidedTensorMop.map (h.coinclLeftIso.hom.app (D.leftFunctor.obj b) ≫
            (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.leftIso.hom.app b))) ▷
            G.obj (γ.proj.obj y) ≫
        _ ◁ α.hom.app y ≫
          pairCrossing C.toTensorCat.twoSidedTensorMop
            (DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)) (𝟙_ _)
            (h.functor.obj y.1, y.2) :=
  crossing_map_comp (j := γ.proj) (G := G) α.hom (z := (D.leftFunctor.obj b, 𝟙_ C.carrier))
    (y := y)
    (((D.central.left.obj b).2.β y.1).hom ×ₘ ((𝟙_ (DrinfeldCenter C.carrier)).2.β y.2).hom)
    (γ.leftIso.hom.app b) ((Q.central.left.obj b).2.β (γ.proj.obj y)).hom
    (γ.leftIso_crossing b y)
    (C.toTensorCat.twoSidedTensorMop.map (h.coinclLeftIso.hom.app (D.leftFunctor.obj b) ≫
      (inclLeft C.carrierᴹᵒᵖ C.carrier).map (h.leftIso.hom.app b)))
    (pairCrossing C.toTensorCat.twoSidedTensorMop
      (DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)) (𝟙_ _)
      (h.functor.obj y.1, y.2))
    (pair_crossing_map _ _ _ _ _ (Prod.ext (by
      change (μ h.functor (D.central.left.obj b).1 y.1 ≫
          h.functor.map ((D.central.left.obj b).2.β y.1).hom ≫
            δ h.functor y.1 (D.central.left.obj b).1) ≫
              h.functor.obj y.1 ◁ (𝟙 _ ≫ h.leftIso.hom.app b) =
        (𝟙 _ ≫ h.leftIso.hom.app b) ▷ h.functor.obj y.1 ≫
          ((DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)).2.β (h.functor.obj y.1)).hom
      erw [Category.id_comp]
      simp only [Category.assoc]
      exact (congrArg (_ ≫ ·) (h.leftIso_crossing b y.1)).trans
        (Functor.Monoidal.μ_δ_assoc h.functor _ _ _)) (by
      change (𝟙 _ ≫ ((λ_ y.2).hom ≫ (ρ_ y.2).inv) ≫ 𝟙 _) ≫ y.2 ◁ (𝟙 _ ≫ 𝟙 (𝟙_ C.carrier)) =
        (𝟙 _ ≫ 𝟙 (𝟙_ C.carrier)) ▷ y.2 ≫ (λ_ y.2).hom ≫ (ρ_ y.2).inv
      simp)))

/-- The crossing of pairs past an image of `B` acting from the right by the half-braidings. -/
theorem counitRightIso_crossing (b : B.carrier) (y : D.carrier × C.carrier) :
    μ G (Q.central.right.obj b).1 (γ.proj.obj y) ≫
        G.map ((Q.central.right.obj b).2.β (γ.proj.obj y)).hom ≫
          δ G (γ.proj.obj y) (Q.central.right.obj b).1 ≫
            G.obj (γ.proj.obj y) ◁
                (G.map (γ.rightIso.hom.app b) ≫ α.hom.app (𝟙_ D.carrier, C.rightFunctor.obj b) ≫
                  C.toTensorCat.twoSidedTensorMop.map
                    (h.coinclRightIso.hom.app (C.rightFunctor.obj b))) ≫
              α.hom.app y ▷ _ =
      (G.map (γ.rightIso.hom.app b) ≫ α.hom.app (𝟙_ D.carrier, C.rightFunctor.obj b) ≫
          C.toTensorCat.twoSidedTensorMop.map (h.coinclRightIso.hom.app (C.rightFunctor.obj b))) ▷
            G.obj (γ.proj.obj y) ≫
        _ ◁ α.hom.app y ≫
          pairCrossing C.toTensorCat.twoSidedTensorMop (𝟙_ _) (C.central.right.obj b)
            (h.functor.obj y.1, y.2) :=
  crossing_map_comp (j := γ.proj) (G := G) α.hom (z := (𝟙_ D.carrier, C.rightFunctor.obj b))
    (y := y)
    (((𝟙_ (DrinfeldCenter D.carrier)).2.β y.1).hom ×ₘ ((C.central.right.obj b).2.β y.2).hom)
    (γ.rightIso.hom.app b) ((Q.central.right.obj b).2.β (γ.proj.obj y)).hom
    (γ.rightIso_crossing b y)
    (C.toTensorCat.twoSidedTensorMop.map (h.coinclRightIso.hom.app (C.rightFunctor.obj b)))
    (pairCrossing C.toTensorCat.twoSidedTensorMop (𝟙_ _) (C.central.right.obj b)
      (h.functor.obj y.1, y.2))
    (pair_crossing_map _ _ _ _ _ (Prod.ext (by
      change (μ h.functor (𝟙_ D.carrier) y.1 ≫ h.functor.map ((λ_ y.1).hom ≫ (ρ_ y.1).inv) ≫
          δ h.functor y.1 (𝟙_ D.carrier)) ≫ h.functor.obj y.1 ◁ η h.functor =
        η h.functor ▷ h.functor.obj y.1 ≫
          ((λ_ (h.functor.obj y.1)).hom ≫ (ρ_ (h.functor.obj y.1)).inv)
      simp) (by
      change (𝟙 _ ≫ ((C.central.right.obj b).2.β y.2).hom ≫ 𝟙 _) ≫ y.2 ◁ 𝟙 _ =
        𝟙 (C.central.right.obj b).1 ▷ y.2 ≫ ((C.central.right.obj b).2.β y.2).hom
      simp)))

/-- The two comparisons give the same commutation of the actions. -/
theorem counitComparisonRight_middle
    (hG : ∀ m, IsCocontinuousLinear k
      ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))
    (q : Q.carrier) (m : C.carrier) (b : B.carrier) :
    letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor G)
    (h.counitComparisonRight G α).middle q m b = (h.counitComparison G α).middle q m b := by
  let := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor G)
  let := restrictRightAction D.rightFunctor D.carrier
  let := restrictLeftAction C.leftFunctor C.carrier
  have := C.toPresentableLinearCategory.isLocallyPresentable
  refine Iso.ext (γ.universal.hom_ext
    ((hG m).comp (C.toTensorCat.isCocontinuousLinear_tensorRight (C.rightFunctor.obj b)))
    (hG (m ⊗ C.rightFunctor.obj b))
    (fun q ↦ ((h.counitComparisonRight G α).middle q m b).hom)
    (fun q ↦ ((h.counitComparison G α).middle q m b).hom)
    (fun u ↦ (h.counitComparisonRight G α).middle_naturality_left u m b)
    (fun u ↦ (h.counitComparison G α).middle_naturality_left u m b) ?_ q)
  intro d c
  have hμ : ∀ X Y, μ (cocontinuousMopι (k := k) (P := C.carrier)) X Y = 𝟙 _ := fun _ _ ↦ rfl
  have hδ : ∀ X Y, δ (cocontinuousMopι (k := k) (P := C.carrier)) X Y = 𝟙 _ := fun _ _ ↦ rfl
  change ((h.counitComparisonRight G α).middle (γ.proj.obj (d, c)) m b).hom =
    ((h.counitComparison G α).middle (γ.proj.obj (d, c)) m b).hom
  refine (LeftCentralComparison.ofEndofunctor_middle Q.central.right (leftEndofunctor G)
    (h.counitRightIso G α) (fun a b ↦ (β_ b a).hom) Q.μ_right_map_swap
    (C.toTensorCat.ofCoCentralLeft C.central.right) _ _ _ _ (γ.proj.obj (d, c)) m b
    (cocontinuousMopι.mapIso (α.app (d, c))) _ (by
      rw [h.counitRightIso_hom_app G α b]
      simp only [comp_μ, comp_δ]
      erw [hμ, hδ, Category.id_comp, Category.comp_id]
      exact congrArg (cocontinuousMopι (k := k) (P := C.carrier)).map
        (h.counitRightIso_crossing G α b (d, c)))).trans ?_
  refine Eq.trans ?_ (LeftCentralComparison.ofEndofunctor_middle Q.central.left (leftEndofunctor G)
    (h.counitLeftIso G α) (fun a b ↦ (β_ a b).inv) Q.μ_left_map_swap
    (C.toTensorCat.ofCoCentralRight C.central.right) _ _ _ _ (γ.proj.obj (d, c)) m b
    (cocontinuousMopι.mapIso (α.app (d, c))) _ (by
      rw [h.counitLeftIso_hom_app G α b]
      simp only [comp_μ, comp_δ]
      erw [hμ, hδ, Category.id_comp, Category.comp_id]
      exact congrArg (cocontinuousMopι (k := k) (P := C.carrier)).map
        (h.counitLeftIso_crossing G α b (d, c)))).symm
  have hp := (central_pass_right (C.central.right.obj b).2 c m (h.functor.obj d).unmop).symm
  refine congrArg (_ ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  let e := (h.functor.obj d).unmop
  let z := C.central.right.obj b
  change ((z.2.β ((c ⊗ m) ⊗ e)).inv ≫ (ρ_ (z.1 ⊗ ((c ⊗ m) ⊗ e))).inv) ≫
      ((((α_ z.1 (c ⊗ m) e).inv ≫ (α_ z.1 c m).inv ▷ e) ▷ 𝟙_ C.carrier ≫
          (α_ _ e (𝟙_ C.carrier)).hom) ≫
        (((z.2.β c).hom ▷ m) ⊗ₘ ((ρ_ e).hom ≫ (λ_ e).inv)) ≫
          (α_ _ (𝟙_ C.carrier) e).inv ≫
            ((α_ c z.1 m).hom ▷ 𝟙_ C.carrier ≫
              (α_ c (z.1 ⊗ m) (𝟙_ C.carrier)).hom) ▷ e) ≫
        (c ◁ ((ρ_ (z.1 ⊗ m)).hom ≫ (z.2.β m).hom)) ▷ e =
    (λ_ ((c ⊗ m) ⊗ e)).inv ▷ z.1 ≫
      ((((α_ (𝟙_ C.carrier) (c ⊗ m) e).inv ≫ (α_ (𝟙_ C.carrier) c m).inv ▷ e) ▷ z.1 ≫
          (α_ _ e z.1).hom) ≫
        ((((λ_ c).hom ≫ (ρ_ c).inv) ▷ m) ⊗ₘ (z.2.β e).inv) ≫
          (α_ _ z.1 e).inv ≫
            ((α_ c (𝟙_ C.carrier) m).hom ▷ z.1 ≫
              (α_ c (𝟙_ C.carrier ⊗ m) z.1).hom) ▷ e) ≫
        (c ◁ (λ_ m).hom ▷ z.1) ▷ e
  exact hp

/-- The counit of the adjunction of a central algebra with its opposite, for a composite of the
opposite and the algebra acting on it: the composite acts from the left by multiplication from
both sides and `B` from the right through its central functor. -/
noncomputable def counit (hG : ∀ m, IsCocontinuousLinear k
    ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m)) :
    CenteredBimodule Q (CentralAlgebra.id B) :=
  letI := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor G)
  let h₁ (q : Q.carrier) : IsCocontinuousLinear k (MonoidalLeftAction.actionLeft C.carrier q) :=
    (G.obj q).unmop.property
  let h₂ (m : C.carrier) :
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight Q.carrier m) := hG m
  let h₃ (b : B.carrier) : IsCocontinuousLinear k (MonoidalRightAction.actionRight C.carrier b) :=
    C.toTensorCat.isCocontinuousLinear_tensorRight (C.rightFunctor.obj b)
  let h₄ (m : C.carrier) :
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft B.carrier m) :=
    IsCocontinuousLinear.comp
      (⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩ :
        IsCocontinuousLinear k C.rightFunctor)
      (C.toTensorCat.isCocontinuousLinear_tensorLeft m)
  { toPresentableLinearCategory := C.toPresentableLinearCategory
    leftAction := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop (leftEndofunctor G)
    rightAction := counitRightAction C
    bimodule := (h.counitComparison G α).bimoduleCategory
      (fun q ↦ (h₁ q).isRightExactLinear k) (fun m ↦ (h₂ m).isRightExactLinear k)
      (fun b ↦ (h₃ b).isRightExactLinear k) (fun m ↦ (h₄ m).isRightExactLinear k)
    preservesColimits_left := fun q ↦ (h₁ q).preservesColimits
    preservesColimits_left' := fun m ↦ (h₂ m).preservesColimits
    preservesColimits_right := fun b ↦ (h₃ b).preservesColimits
    preservesColimits_right' := fun m ↦ (h₄ m).preservesColimits
    centeredLeft := (h.counitComparison G α).centeredLeft _ _ _ _
      fun a b ↦ Functor.LaxBraided.braided (F := Q.central.left) a b
    centeredRight := (h.counitComparison G α).centeredRight _ _ _ _ (h.counitComparisonRight G α)
      (h.counitComparisonRight_middle G α hG) Q.central.right_braided }

end MopPairing

end CentralAlgebra

end Canon
