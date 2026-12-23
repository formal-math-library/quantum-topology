import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Left.Commutation
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Right.UnitTranslation

/-!
# Central images on the whiskered unit of the first triangle

On the images of the two braided categories, the agreement and the movement of the crossed pairing
of units in the whiskered unit are the middle isomorphisms of the composites and the centred
structures.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory MopPairing.unitLeftAction
  CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction tripleRightAction sndSelfLeftAction tripleLeftAction
  fstSelfRightAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D) [h.functor.IsEquivalence]
  {P : CentralAlgebra A A} {Q : CentralAlgebra B B}
  {γP : CentralAlgebraComposition C D P} {γQ : CentralAlgebraComposition D C Q}
  {γT : CentralAlgebraComposition P C T} {γT' : CentralAlgebraComposition C Q T}
  {l : CentralAlgebraComposition (CentralAlgebra.id A) C C}
  {r : CentralAlgebraComposition C (CentralAlgebra.id B) C}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))
  {β : ∀ (c : C.carrier) (d : D.carrier) (g : C.carrier),
      γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}
  (hβ : CentralAlgebraComposition.IsAssociativity γP γT γQ γT' β)
  (ι : inclRight (CentralAlgebra.id A).carrier C.carrier ⋙ l.proj ≅ 𝟭 C.carrier)
  [NatTrans.IsMonoidal ι.hom]
  (ι' : inclLeft C.carrier (CentralAlgebra.id B).carrier ⋙ r.proj ≅ 𝟭 C.carrier)
  [NatTrans.IsMonoidal ι'.hom]
  {UC : CenteredBimodule C T} {CV : CenteredBimodule T C}
  (nU : HorizontalComposition l γT (h.unit G α hG) C.identityBimodule UC)
  (nV : HorizontalComposition γT' r C.identityBimodule (h.counit G' α' hG') CV)

/-- The pairing of a unit carried by the inverse is the unit. -/
theorem map_ε_inverseIso :
    h.functor.map (ε h.functor.inv) ≫ h.inverseIso.hom.app (𝟙_ C.carrierᴹᵒᵖ) = η h.functor := by
  have u := NatTrans.IsMonoidal.unit (τ := h.inverseIso.hom)
  rw [← cancel_epi (ε h.functor), Functor.Monoidal.ε_η, ← Category.assoc]
  exact u

/-- The pairing of the unit in the inverse. -/
theorem map_η_inverseIso :
    h.functor.map (η h.functor.inv) = h.inverseIso.hom.app (𝟙_ C.carrierᴹᵒᵖ) ≫ ε h.functor := by
  rw [← cancel_epi (h.functor.map (ε h.functor.inv)), reassoc_of% h.map_ε_inverseIso,
    ← Functor.map_comp, Functor.Monoidal.ε_η, Functor.Monoidal.η_ε]
  simp

/-- The inverse image of an image of `A` is paired to it. -/
theorem map_rightInverseImage (a : A.carrier) :
    h.functor.map (h.rightInverseImage a).hom ≫
        h.inverseIso.hom.app (MonoidalOpposite.mop (C.leftFunctor.obj a)) =
      h.rightIso.hom.app a := by
  let e := h.functor.asEquivalence
  refine ((congrArg (· ≫ _) (e.functor.map_comp (e.unitIso.hom.app (D.rightFunctor.obj a))
    (e.inverse.map (h.rightIso.hom.app a)))).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) (e.counitIso.hom.naturality (h.rightIso.hom.app a))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (e.functor_unitIso_comp (D.rightFunctor.obj a))).trans (Category.id_comp _))

/-- The inverse image of an image of `B` is paired to it. -/
theorem map_leftInverseImage (b : B.carrier) :
    h.functor.map (h.leftInverseImage b).hom ≫
        h.inverseIso.hom.app (MonoidalOpposite.mop (C.rightFunctor.obj b)) =
      h.leftIso.hom.app b := by
  let e := h.functor.asEquivalence
  refine ((congrArg (· ≫ _) (e.functor.map_comp (e.unitIso.hom.app (D.leftFunctor.obj b))
    (e.inverse.map (h.leftIso.hom.app b)))).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) (e.counitIso.hom.naturality (h.leftIso.hom.app b))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (e.functor_unitIso_comp (D.leftFunctor.obj b))).trans (Category.id_comp _))

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
/-- Pairs act through the inverse pairing by the action of the composite. -/
theorem pairActionInverse_hom_app (p : C.carrier × C.carrierᴹᵒᵖ) :
    (h.pairActionInverse G α).hom.app p = (α.hom.app (h.pairsInverse.obj p) ≫
      C.toTensorCat.twoSidedTensor.map (𝟙 p.1 ×ₘ h.inverseIso.hom.app p.2)).hom := by
  simp [pairActionInverse, pairsInverseIso]

/-- The unit pair acts on the unit bimodule by unitors. -/
theorem pairActionInverse_unit (m : C.carrier) :
    ((rightEndofunctor G).map (ε (h.pairsInverse ⋙ γP.proj))).app m ≫
        ((h.pairActionInverse G α).hom.app (𝟙_ (C.carrier × C.carrierᴹᵒᵖ))).app m =
      (η (rightEndofunctor G)).app m ≫ (λ_ m).inv ≫ (ρ_ _).inv := by
  have u := congr_app (NatTrans.IsMonoidal.unit (τ := (h.pairActionInverse G α).hom)) m
  have he : (η (rightEndofunctor G)).app m ≫ (ε (rightEndofunctor G)).app m = 𝟙 _ :=
    congr_app (Functor.Monoidal.η_ε (rightEndofunctor G)) m
  refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) he.symm)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  rw [← Category.assoc]
  refine Eq.trans ?_ (u.trans ?_)
  · rw [Functor.LaxMonoidal.comp_ε]
    rfl
  · exact Category.id_comp _

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
/-- An image of `A` acts on the unit bimodule through the second embedding by translation. -/
theorem pairActionInverse_leftImage (a : A.carrier) (m : C.carrier) :
    ((rightEndofunctor G).map (γP.leftIso.hom.app a ≫
        γP.proj.map (𝟙 (C.leftFunctor.obj a) ×ₘ ε h.functor.inv))).app m ≫
          ((h.pairActionInverse G α).hom.app (C.leftFunctor.obj a, 𝟙_ C.carrierᴹᵒᵖ)).app m =
      ((rightEndofunctor G).map (γP.leftIso.hom.app a)).app m ≫
        (h.translateIso G α m (C.leftFunctor.obj a)).hom ≫ (λ_ m).inv ▷ C.leftFunctor.obj a := by
  let L := C.leftFunctor.obj a
  let f : (L, 𝟙_ D.carrier) ⟶ h.pairsInverse.obj (L, 𝟙_ C.carrierᴹᵒᵖ) := 𝟙 L ×ₘ ε h.functor.inv
  have key : G.map (γP.proj.map f) ≫ (α.hom.app (h.pairsInverse.obj (L, 𝟙_ C.carrierᴹᵒᵖ)) ≫
      C.toTensorCat.twoSidedTensor.map (𝟙 L ×ₘ h.inverseIso.hom.app (𝟙_ C.carrierᴹᵒᵖ))) =
      α.hom.app (L, 𝟙_ D.carrier) ≫ C.toTensorCat.twoSidedTensor.map (𝟙 L ×ₘ η h.functor) := by
    rw [← Category.assoc]
    refine ((α.hom.naturality f) =≫ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine (C.toTensorCat.twoSidedTensor.map_comp _ _).symm.trans
      (congrArg C.toTensorCat.twoSidedTensor.map (Prod.ext ?_ h.map_ε_inverseIso))
    exact Category.comp_id _
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, h.pairActionInverse_hom_app]
  refine congrArg (_ ≫ ·) (Eq.trans (congr_app (congrArg InducedCategory.Hom.hom key) m) ?_)
  change (α.hom.app (L, 𝟙_ D.carrier)).hom.app m ≫ ((η h.functor).unmop ▷ m ⊗ₘ 𝟙 L) =
    ((α.hom.app (L, 𝟙_ D.carrier)).hom.app m ≫ ((η h.functor).unmop ▷ m ≫ (λ_ m).hom) ▷ L) ≫
      (λ_ m).inv ▷ L
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact ((congrArg (· ≫ _) (comp_whiskerRight _ _ _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).symm.trans
      ((congrArg (· ▷ L) (λ_ m).hom_inv_id).trans (id_whiskerRight _ _)))).trans
        ((Category.comp_id _).trans (tensorHom_id _ _).symm)))).symm

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
/-- An image of `A` acts on the unit bimodule through the middle embedding by its central
comparison. -/
theorem pairActionInverse_rightImage (a : A.carrier) :
    (rightEndofunctor G).map (γP.rightIso.hom.app a ≫
        γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (h.rightInverseImage a).hom)) ≫
          (h.pairActionInverse G α).hom.app
            (𝟙_ C.carrier, MonoidalOpposite.mop (C.leftFunctor.obj a)) =
      (h.unitRightIso G α).hom.app a := by
  rw [h.pairActionInverse_hom_app, h.unitRightIso_hom_app G α a, Functor.map_comp]
  let f : (𝟙_ C.carrier, D.rightFunctor.obj a) ⟶
      h.pairsInverse.obj (𝟙_ C.carrier, MonoidalOpposite.mop (C.leftFunctor.obj a)) :=
    𝟙 (𝟙_ C.carrier) ×ₘ (h.rightInverseImage a).hom
  let T₂ := C.toTensorCat.twoSidedTensor
  let v : C.carrier × C.carrierᴹᵒᵖ :=
    (𝟙_ C.carrier, MonoidalOpposite.mop (C.leftFunctor.obj a))
  let q := T₂.map (𝟙 v.1 ×ₘ h.inverseIso.hom.app v.2)
  refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
    (congrArg (G.map (γP.rightIso.hom.app a) ≫ ·) ((?_ : G.map (γP.proj.map f) ≫
      α.hom.app (h.pairsInverse.obj v) ≫ q = _))))
  · exact (Category.assoc _ _ _)
  rw [← Category.assoc]
  refine ((α.hom.naturality f) =≫ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine (C.toTensorCat.twoSidedTensor.map_comp _ _).symm.trans
    (congrArg C.toTensorCat.twoSidedTensor.map (Prod.ext ?_ ?_))
  · simp
    rfl
  · exact (h.map_rightInverseImage a).trans (Category.id_comp _).symm

omit [G.Monoidal] [NatTrans.IsMonoidal α.hom] in
/-- On an image of `B` the middle isomorphism acts as the shift. -/
theorem pairActionInverse_middle
    (hmid : ∀ b, G.map (γP.middle.hom.app b) ≫
      α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
        α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b)
    (b : B.carrier) :
    (rightEndofunctor G).map (γP.proj.map (𝟙 (C.rightFunctor.obj b) ×ₘ η h.functor.inv) ≫
        γP.middle.hom.app b ≫
          γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (h.leftInverseImage b).hom)) ≫
          (h.pairActionInverse G α).hom.app
            (𝟙_ C.carrier, MonoidalOpposite.mop (C.rightFunctor.obj b)) =
      (h.pairActionInverse G α).hom.app (C.rightFunctor.obj b, 𝟙_ C.carrierᴹᵒᵖ) ≫
        ((C.toTensorCat.rightShift C.central.right).hom.app b).hom := by
  let R := C.rightFunctor.obj b
  let u : C.carrier × C.carrierᴹᵒᵖ := (R, 𝟙_ _)
  let v : C.carrier × C.carrierᴹᵒᵖ := (𝟙_ C.carrier, MonoidalOpposite.mop R)
  let f : h.pairsInverse.obj u ⟶ (R, 𝟙_ D.carrier) := 𝟙 R ×ₘ η h.functor.inv
  let g : (𝟙_ C.carrier, D.leftFunctor.obj b) ⟶ h.pairsInverse.obj v :=
    𝟙 (𝟙_ C.carrier) ×ₘ (h.leftInverseImage b).hom
  let T₂ := C.toTensorCat.twoSidedTensor
  let s := (C.toTensorCat.rightShift C.central.right).hom.app b
  let m₀ : γP.proj.obj (R, 𝟙_ D.carrier) ⟶ γP.proj.obj (𝟙_ C.carrier, D.leftFunctor.obj b) :=
    γP.middle.hom.app b
  let m₁ : h.pairAction.obj (R, 𝟙_ D.carrier) ⟶
      h.pairAction.obj (𝟙_ C.carrier, D.leftFunctor.obj b) := h.middle.hom.app b
  have hm : G.map m₀ ≫ α.hom.app (𝟙_ C.carrier, D.leftFunctor.obj b) =
      α.hom.app (R, 𝟙_ D.carrier) ≫ m₁ := hmid b
  rw [h.pairActionInverse_hom_app, h.pairActionInverse_hom_app]
  change (G.map (γP.proj.map f ≫ m₀ ≫ γP.proj.map g) ≫
      α.hom.app (h.pairsInverse.obj v) ≫ T₂.map (𝟙 v.1 ×ₘ h.inverseIso.hom.app v.2)).hom =
    ((α.hom.app (h.pairsInverse.obj u) ≫ T₂.map (𝟙 u.1 ×ₘ h.inverseIso.hom.app u.2)) ≫ s).hom
  refine congrArg InducedCategory.Hom.hom ?_
  have hg : G.map (γP.proj.map g) ≫ α.hom.app (h.pairsInverse.obj v) =
      α.hom.app (𝟙_ C.carrier, D.leftFunctor.obj b) ≫ h.pairAction.map g := α.hom.naturality g
  have hf : G.map (γP.proj.map f) ≫ α.hom.app (R, 𝟙_ D.carrier) =
      α.hom.app (h.pairsInverse.obj u) ≫ h.pairAction.map f := α.hom.naturality f
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% hg,
    reassoc_of% hm, reassoc_of% hf]
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  let i₁ := T₂.map (h.inclLeftIso.hom.app R)
  let o₁ := T₂.map ((inclRight C.carrier C.carrierᴹᵒᵖ).map (h.leftIso.inv.app b) ≫
    h.inclRightIso.inv.app (D.leftFunctor.obj b))
  have hmm : m₁ = i₁ ≫ s ≫ o₁ := h.middle_hom_app b
  refine (congrArg (fun t ↦ _ ≫ t ≫ _ ≫ _) hmm).trans ?_
  have h₁ : h.pairAction.map f ≫ i₁ = T₂.map (𝟙 u.1 ×ₘ h.inverseIso.hom.app u.2) := by
    refine (T₂.map_comp _ _).symm.trans (congrArg T₂.map (Prod.ext ?_ ?_))
    · change 𝟙 R ≫ 𝟙 R = 𝟙 R
      simp
    · change h.functor.map (η h.functor.inv) ≫ η h.functor = h.inverseIso.hom.app u.2
      rw [h.map_η_inverseIso, Category.assoc, Functor.Monoidal.ε_η]
      exact Category.comp_id _
  have h₂ : o₁ ≫ h.pairAction.map g ≫ T₂.map (𝟙 v.1 ×ₘ h.inverseIso.hom.app v.2) = 𝟙 _ := by
    refine ((congrArg (_ ≫ ·) (T₂.map_comp _ _).symm).trans (T₂.map_comp _ _).symm).trans
      (Eq.trans (congrArg T₂.map (Prod.ext ?_ ?_)) (T₂.map_id _))
    · change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp
    · change (h.leftIso.inv.app b ≫ 𝟙 _) ≫ h.functor.map (h.leftInverseImage b).hom ≫
        h.inverseIso.hom.app v.2 = 𝟙 _
      erw [Category.comp_id, h.map_leftInverseImage b, Iso.inv_hom_id_app]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (i₁ ≫ ·) (Category.assoc _ _ _)))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ s) h₁)
  refine Eq.trans (congrArg (_ ≫ ·) (congrArg (i₁ ≫ ·) ((congrArg (s ≫ ·) h₂).trans
    (Category.comp_id _)))) (Category.assoc _ _ _).symm

/-- The right comparison of the whiskered unit at the pair of units. -/
theorem unitModel_right_hom (q : TwoSidedTriple C.carrier) :
    ((h.unitModel G α hG ι nU).right ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier) q).hom =
      (nU.rightIso (𝟙_ C.carrier) (𝟙_ C.carrier) (γP.proj.obj (h.pairsInverse.obj q.1), q.2)).hom ≫
        (Functor.uncurry.obj nU.toFunctor).map
          ((((h.pairActionInverse G α).hom.app q.1).app (𝟙_ C.carrier)) ×ₘ
            𝟙 (𝟙_ C.carrier ⊗ q.2)) := by
  change ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)) ⊴ᵣ 𝟙 _ ≫ _ ≫ _ = _
  rw [MonoidalRightAction.actionHomRight_id]
  exact Category.id_comp _

omit [h.functor.IsEquivalence] in
/-- Morphisms of the composite of `C` and `D` act on values at the pair of units through the
first variable. -/
theorem rightIso_map_fst {p p' : P.carrier} (g : p ⟶ p') (y : C.carrier) :
    ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier)) ⊴ᵣ γT.proj.map (g ×ₘ 𝟙 y) ≫
        (nU.rightIso (𝟙_ C.carrier) (𝟙_ C.carrier) (p', y)).hom =
      (nU.rightIso (𝟙_ C.carrier) (𝟙_ C.carrier) (p, y)).hom ≫
        (Functor.uncurry.obj nU.toFunctor).map
          ((((rightEndofunctor G).map g).app (𝟙_ C.carrier)) ×ₘ 𝟙 (𝟙_ C.carrier ⊗ y)) := by
  let : MonoidalRightAction (P.carrier × C.carrier)
      ((h.unit G α hG).carrier × C.identityBimodule.carrier) :=
    prodRightAction P.carrier C.carrier
  let := prodLeftAction (CentralAlgebra.id A).carrier C.carrier (h.unit G α hG).carrier
    C.identityBimodule.carrier
  refine (nU.linearAlong.right_natural_right
    (((𝟙_ C.carrier : C.carrier), (𝟙_ C.carrier : C.carrier))) (g ×ₘ 𝟙 y)).trans ?_
  refine congrArg (_ ≫ ·) (congrArg (Functor.uncurry.obj nU.toFunctor).map (Prod.ext rfl ?_))
  exact MonoidalCategory.whiskerLeft_id _ _

/-- On the first central image, the agreement of the crossed pairing of units is the centred
structure of the unit. -/
theorem unitCrossed_agree_leftImage (a : A.carrier) :
    ((UC.centeredLeft.iso a ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).hom ≫
        _ ⊴ᵣ (h.tripleLeftImageSnd γP γT a).hom ≫
          ((h.unitCrossed G α hG ι nU).agree (C.leftFunctor.obj a)).hom) ≫
        ((h.unitModel G α hG ι nU).right ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier)
          ((𝟙_ C.carrier, MonoidalOpposite.mop (C.leftFunctor.obj a)), 𝟙_ C.carrier)).hom =
      (MonoidalLeftAction.actionRight C.carrier
          ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).map (l.leftIso.hom.app a) ≫
        (nU.leftIso (((CentralAlgebra.id A).central.left.obj a).1, 𝟙_ C.carrier)
          (𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
        (Functor.uncurry.obj nU.toFunctor).map
          ((ρ_ (C.leftFunctor.obj a ⊗ 𝟙_ C.carrier)).inv ×ₘ 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)) := by
  let J := Functor.uncurry.obj nU.toFunctor
  let L := C.leftFunctor.obj a
  let n : C.carrier := 𝟙_ C.carrier
  let w : C.carrier := 𝟙_ C.carrier ⊗ 𝟙_ C.carrier
  let q : TwoSidedTriple C.carrier := ((L, 𝟙_ C.carrierᴹᵒᵖ), 𝟙_ C.carrier)
  let g₀ := ((rightEndofunctor G).map (γP.leftIso.hom.app a ≫
    γP.proj.map (𝟙 L ×ₘ ε h.functor.inv))).app n
  let g₁ := ((h.pairActionInverse G α).hom.app q.1).app n
  let g : (n ⊗ n) ⊗ L ⟶ (L ⊗ n) ⊗ 𝟙_ C.carrier :=
    (λ_ n).hom ▷ L ≫ (λ_ L).hom ≫ (ρ_ L).inv ≫ (ρ_ _).inv
  refine (congrArg (· ≫ _) (congrArg (_ ≫ ·) (congrArg (· ≫ _)
    (MonoidalRightAction.actionHomRight_comp _ _ _)))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) (Eq.trans (Category.assoc _ _ _)
    (Eq.trans (Category.assoc _ _ _) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))))))))) ?_)
  erw [h.unitModel_right_hom G α hG ι nU]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (h.rightIso_map_fst G α hG nU _ _)))).trans
        ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))))).trans ?_
  let := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  let u := ((h.unitComparison G α).iso a n).hom
  let t := ((rightEndofunctor G).map (γP.leftIso.hom.app a)).app n ≫
    (h.translateIso G α n L).hom
  have hu : u ≫ t = ((C.central.left.obj a).2.β n).hom := h.unitComparison_translateIso G α a n
  have hc : (UC.centeredLeft.iso a ((nU.toFunctor.obj n).obj n)).hom ≫
      _ ⊴ᵣ γT.leftIso.hom.app a ≫ (nU.rightIso n n ((P.central.left.obj a).1, 𝟙_ C.carrier)).hom =
      (MonoidalLeftAction.actionRight C.carrier ((nU.toFunctor.obj n).obj n)).map
          (l.leftIso.hom.app a) ≫
        (nU.leftIso (((CentralAlgebra.id A).central.left.obj a).1, 𝟙_ C.carrier) n n).hom ≫
          J.map (u ×ₘ 𝟙 w) := by
    refine (cancel_mono ((nU.toFunctor.obj _).mapIso (MonoidalRightAction.actionUnitIso
      (C := C.carrier) (D := C.identityBimodule.carrier) n)).hom).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
      ((nU.centeredLeft a n n).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm))
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    refine Eq.trans (congr (congrArg _ ?_) ?_) rfl
    · exact ((congrArg (_ ≫ ·) ((nU.toFunctor.obj _).map_id _)).trans (Category.comp_id _)).symm
    · exact congrArg (nU.toFunctor.obj _).map (unitors_equal (C := C.carrier))
  have hk : u ≫ (g₀ ≫ g₁ ≫ g) = (ρ_ (L ⊗ n)).inv := by
    have h₁ : g₀ ≫ g₁ = t ≫ (λ_ n).inv ▷ L :=
      (h.pairActionInverse_leftImage G α a n).trans (Category.assoc _ _ _).symm
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) h₁))).trans ((congrArg (_ ≫ ·)
      (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hu).trans ?_)))
    rw [DrinfeldCenter.halfBraiding_unit]
    exact (show ((ρ_ L).hom ≫ (λ_ L).inv) ≫ (λ_ n).inv ▷ L ≫ (λ_ n).hom ▷ L ≫ (λ_ L).hom ≫
        (ρ_ L).inv ≫ (ρ_ (L ⊗ 𝟙_ C.carrier)).inv = (ρ_ (L ⊗ 𝟙_ C.carrier)).inv by simp [n])
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm.trans ?_
  refine (congrArg (· ≫ _) hc).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  let a' : (n ⊗ n) ⊗ L ⟶ (L ⊗ n) ⊗ 𝟙_ C.carrier := g
  refine (congrArg (J.map (u ×ₘ 𝟙 w) ≫ ·) ((congrArg (_ ≫ ·) (J.map_comp (g₁ ×ₘ 𝟙 w)
    (a' ×ₘ 𝟙 w)).symm).trans (J.map_comp (g₀ ×ₘ 𝟙 w) _).symm)).trans ?_
  refine (J.map_comp _ _).symm.trans (congrArg J.map (Prod.ext hk ?_))
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))

private theorem comp₅_reassoc {E : Type*} [Category E] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : E}
    (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (d' : X₄ ⟶ X₅) (e : X₅ ⟶ X₆)
    (f : X₆ ⟶ X₇) (g : X₇ ⟶ X₈) :
    a ≫ b ≫ c ≫ (d ≫ d' ≫ e ≫ f) ≫ g = (a ≫ b ≫ c ≫ d ≫ d') ≫ e ≫ f ≫ g := by
  simp only [Category.assoc]

private theorem inv_middle {E : Type*} [Category E] {X₀ X₁ X₂ X₃ Y₁ Y₂ : E} {a₁ : X₀ ⟶ X₁}
    {a₂ : X₁ ≅ X₂} {a₃ : X₂ ≅ X₃} {X₄ : E} {a₄ : X₃ ≅ X₄} {m : X₀ ≅ Y₁} {r : Y₁ ≅ Y₂}
    {t : Y₂ ⟶ X₄} (e : a₁ ≫ a₂.hom ≫ a₃.hom ≫ a₄.hom = m.hom ≫ r.hom ≫ t) :
    r.inv ≫ m.inv ≫ a₁ = t ≫ a₄.inv ≫ a₃.inv ≫ a₂.inv := by
  rw [← cancel_mono (a₂.hom ≫ a₃.hom ≫ a₄.hom)]
  simp [e]

private theorem middle_inv {E : Type*} [Category E] {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ : E} {p : X₀ ⟶ X₁}
    {q : X₁ ⟶ X₂} {r : X₂ ⟶ X₃} {b : X₃ ≅ X₄} {m : X₀ ≅ Y₁} {s : Y₁ ⟶ Y₂} {t : Y₂ ⟶ X₄}
    (e : p ≫ q ≫ r ≫ b.hom = m.hom ≫ s ≫ t) : s ≫ t ≫ b.inv = m.inv ≫ p ≫ q ≫ r := by
  rw [← cancel_epi m.hom, Iso.hom_inv_id_assoc]
  simp [← reassoc_of% e]

/-- On the first central image, the movement of the crossed pairing of units is the centred
structure of the unit through the middle isomorphisms. -/
theorem unitCrossed_move_leftImage
    (hl : ∀ a : A.carrier,
      l.middle.hom.app a ≫ ι.hom.app ((C.central.left.obj a).1) = l.leftIso.inv.app a)
    (a : A.carrier) :
    (((h.unitCrossed G α hG ι nU).move (C.leftFunctor.obj a)).hom ≫
        _ ⊴ᵣ (h.tripleLeftImageMid γP γT a).hom) ≫
        ((h.unitModel G α hG ι nU).right ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier)
          ((𝟙_ C.carrier, MonoidalOpposite.mop (C.leftFunctor.obj a)), 𝟙_ C.carrier)).hom =
      (MonoidalLeftAction.actionRight C.carrier
          ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).map (l.leftIso.hom.app a) ≫
        (nU.leftIso (((CentralAlgebra.id A).central.left.obj a).1, 𝟙_ C.carrier)
          (𝟙_ C.carrier) (𝟙_ C.carrier)).hom ≫
        (Functor.uncurry.obj nU.toFunctor).map
          ((ρ_ (C.leftFunctor.obj a ⊗ 𝟙_ C.carrier)).inv ×ₘ 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)) := by
  let J := Functor.uncurry.obj nU.toFunctor
  let L := C.leftFunctor.obj a
  let n : C.carrier := 𝟙_ C.carrier
  let := actionOfMonoidalFunctorToEndofunctor (rightEndofunctor G)
  erw [h.unitModel_right_hom G α hG ι nU]
  refine (Category.assoc _ _ _).trans ?_
  let e := (nU.toFunctor.obj n).obj n
  refine (congrArg (_ ≫ ·) (congrArg (· ≫ _)
    (MonoidalRightAction.actionHomRight_comp e _ _))).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (congrArg (_ ≫ ·)
    (MonoidalRightAction.actionHomRight_comp e _ _))).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (h.rightIso_map_fst G α hG nU _ _)).trans (Category.assoc _ _ _)))))).trans ?_
  let Φ := h.pairsInverse ⋙ γP.proj
  let y : C.carrier := (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier
  let x : y ⟶ ((rightEndofunctor G).obj (𝟙_ P.carrier)).obj n :=
    (ρ_ _).hom ≫ (λ_ n).hom ≫ (ε (rightEndofunctor G)).app n
  let z : C.carrier := n ⊗ L
  let v : C.carrier × C.carrierᴹᵒᵖ := 𝟙_ _
  have hx : ((rightEndofunctor G).map (η Φ)).app n =
      ((h.pairActionInverse G α).hom.app v).app n ≫ x := by
    refine (cancel_epi (((rightEndofunctor G).mapIso (Functor.Monoidal.εIso Φ)).app n).hom).1 ?_
    refine Eq.trans ((NatTrans.comp_app _ _ n).symm.trans (congrArg (fun t ↦ t.app n)
      ((((rightEndofunctor G).map_comp _ _).symm.trans (congrArg (rightEndofunctor G).map
        (Functor.Monoidal.ε_η Φ))).trans ((rightEndofunctor G).map_id _)))) ?_
    refine Eq.trans ?_ ((congrArg (· ≫ x) (h.pairActionInverse_unit G α n)).symm.trans
      (Category.assoc _ _ _))
    refine (congr_app (Functor.Monoidal.η_ε (rightEndofunctor G)) n).symm.trans ?_
    simp [x, n]
  have hb : ((h.unitModel G α hG ι nU).right
        ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier) (v, L)).inv ≫
      e ⊴ᵣ γT.proj.map (η Φ ×ₘ 𝟙 L) =
        J.map (x ×ₘ 𝟙 z) ≫ (nU.rightIso n n (𝟙_ P.carrier, L)).inv := by
    refine (Iso.inv_comp_eq _).2 ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine (Iso.eq_comp_inv _).2 ?_
    refine (h.rightIso_map_fst G α hG nU (η Φ) L).trans (Eq.trans ?_
      (congrArg (· ≫ _) (h.unitModel_right_hom G α hG ι nU (v, L))).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ((congrArg J.map (Prod.ext hx ?_)).trans (J.map_comp _ (x ×ₘ 𝟙 z)))
    exact (Category.comp_id _).symm
  have hm : (nU.rightIso n n (𝟙_ P.carrier, L)).inv ≫ e ⊴ᵣ γT.middle.inv.app a ≫
      (nU.rightIso n n ((P.central.right.obj a).1, 𝟙_ C.carrier)).hom =
        (nU.toFunctor.map (MonoidalRightAction.actionUnitIso (C := P.carrier)
            (D := (h.unit G α hG).carrier) n).hom).app z ≫
          (nU.toFunctor.obj n).map ((C.central.left.obj a).2.β n).inv ≫
            (nU.balance n a n).inv ≫
              (nU.toFunctor.obj _).map (MonoidalRightAction.actionUnitIso (C := C.carrier)
                (D := C.identityBimodule.carrier) n).inv := by
    exact inv_middle
      (a₂ := (nU.toFunctor.obj _).mapIso (MonoidalRightAction.actionUnitIso (C := C.carrier)
        (D := C.identityBimodule.carrier) n))
      (a₄ := (nU.toFunctor.obj n).mapIso ((C.central.left.obj a).2.β n))
      (m := (MonoidalRightAction.actionLeft T.carrier e).mapIso (γT.middle.app a))
      (nU.rightIso_middle a n n)
  let w : C.carrier := 𝟙_ C.carrier ⊗ 𝟙_ C.carrier
  let g₀ := ((rightEndofunctor G).map (γP.rightIso.hom.app a ≫
    γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ (h.rightInverseImage a).hom))).app n
  let g₁ := ((h.pairActionInverse G α).hom.app (𝟙_ C.carrier, MonoidalOpposite.mop L)).app n
  let u := ((h.unitRightIso G α).hom.app a).app n
  have hu : J.map (g₀ ×ₘ 𝟙 w) ≫ J.map (g₁ ×ₘ 𝟙 w) = J.map (u ×ₘ 𝟙 w) := by
    refine (J.map_comp _ _).symm.trans (congrArg J.map (Prod.ext
      (congr_app (h.pairActionInverse_rightImage G α a) n) ?_))
    exact Category.id_comp (𝟙 w)
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hu)))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hb)))).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)))).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ≫ _) hm)))).trans ?_
  let d₁ := (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
    (D := (h.unit G α hG).carrier) n).hom
  let d₂ : n ⟶ y := (ρ_ _).inv ≫ (λ_ n).inv ▷ _
  let d₃ := (MonoidalRightAction.actionUnitIso (C := P.carrier)
    (D := (h.unit G α hG).carrier) n).hom
  let k₁ : C.carrier := L ⊗ n
  let f : k₁ ⟶ z := (ρ_ L).hom ≫ (λ_ L).inv
  let f' : z ⟶ k₁ := ((C.central.left.obj a).2.β n).inv
  have hd : J.map (d₁ ×ₘ 𝟙 k₁) ≫ J.map (d₂ ×ₘ f) ≫ J.map (x ×ₘ 𝟙 z) ≫
      (nU.toFunctor.map d₃).app z ≫ (nU.toFunctor.obj n).map f' =
        (nU.toFunctor.map d₁).app k₁ := by
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) ((nU.toFunctor.obj _).map_id _)).trans
      (Category.comp_id _))
    refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (J.map_comp (x ×ₘ 𝟙 z) (d₃ ×ₘ f')).symm).trans
      (J.map_comp (d₂ ×ₘ f) _).symm)).trans ((J.map_comp _ _).symm.trans
        (congrArg J.map (show _ = (d₁ ×ₘ 𝟙 k₁) from Prod.ext ?_ ?_)))
    · refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
      change d₂ ≫ ((ρ_ _).hom ≫ (λ_ n).hom ≫ (ε (rightEndofunctor G)).app n) ≫
        (η (rightEndofunctor G)).app n = 𝟙 n
      have hη : (ε (rightEndofunctor G)).app n ≫ (η (rightEndofunctor G)).app n = 𝟙 _ :=
        congr_app (Functor.Monoidal.ε_η (rightEndofunctor G)) n
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hη).trans
          (Category.comp_id _)))))).trans ?_
      simp [d₂, n]
    · refine (Category.id_comp _).trans ((congrArg (f ≫ ·) (Category.id_comp f')).trans ?_)
      exact (congrArg (· ≫ f') (DrinfeldCenter.halfBraiding_unit _).symm).trans
        (Iso.hom_inv_id _)
  have hl₂ : (nU.leftIso (𝟙_ (CentralAlgebra.id A).carrier, L) n n).hom ≫
      (nU.toFunctor.map d₁).app k₁ ≫ (nU.balance n a n).inv =
        (MonoidalLeftAction.actionRight C.carrier e).map (l.middle.inv.app a) ≫
          (nU.leftIso (((CentralAlgebra.id A).central.right.obj a).1, 𝟙_ C.carrier) n n).hom ≫
            (nU.toFunctor.map ((h.unit G α hG).centeredRight.iso a n).hom).app w ≫
              (nU.toFunctor.obj _).map (MonoidalLeftAction.actionUnitIso (C := C.carrier)
                (D := C.identityBimodule.carrier) n).hom := by
    exact middle_inv
      (m := (MonoidalLeftAction.actionRight C.carrier e).mapIso (l.middle.app a))
      (nU.leftIso_middle a n n)
  have hι : ι.inv.app L ≫ l.middle.inv.app a = l.leftIso.hom.app a := by
    refine (Iso.inv_comp_eq (ι.app L)).2 ((cancel_epi (l.middle.app a).hom).1 ?_)
    refine (l.middle.hom_inv_id_app a).trans ?_
    exact ((congrArg (· ≫ _) (hl a)).trans (l.leftIso.inv_hom_id_app a)).symm.trans
      (Category.assoc _ _ _)
  have hρ : (nU.toFunctor.map ((h.unit G α hG).centeredRight.iso a n).hom).app w ≫
      J.map (u ×ₘ 𝟙 w) = J.map ((ρ_ (L ⊗ 𝟙_ C.carrier)).inv ×ₘ 𝟙 w) := by
    let g := ((h.unit G α hG).centeredRight.iso a n).hom
    refine Eq.trans (congrArg (· ≫ _) ((congrArg (_ ≫ ·) ((nU.toFunctor.obj _).map_id _)).trans
      (Category.comp_id _)).symm) ((J.map_comp (g ×ₘ 𝟙 w) (u ×ₘ 𝟙 w)).symm.trans
        (congrArg J.map (Prod.ext ?_ (Category.comp_id _))))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact congr_app ((h.unitRightIso G α).inv_hom_id_app a) n
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t ↦ (MonoidalLeftAction.actionRight C.carrier e).map t ≫ _) hι)
  refine Eq.trans ?_ (congrArg (· ≫ _)
    ((MonoidalLeftAction.actionRight C.carrier e).map_comp (ι.inv.app L)
      (l.middle.inv.app a))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  let c := (nU.toFunctor.obj (n ⊙ᵣ (P.central.right.obj a).1)).map
    (MonoidalRightAction.actionUnitIso (C := C.carrier) (D := C.identityBimodule.carrier) n).inv
  have hdc : (nU.leftIso (𝟙_ (CentralAlgebra.id A).carrier, L) n n).hom ≫
      J.map (d₁ ×ₘ 𝟙 k₁) ≫ J.map (d₂ ×ₘ f) ≫ J.map (x ×ₘ 𝟙 z) ≫
        ((nU.toFunctor.map d₃).app z ≫ (nU.toFunctor.obj n).map f' ≫ (nU.balance n a n).inv ≫ c) ≫
          J.map (u ×ₘ 𝟙 w) =
      (nU.leftIso (𝟙_ (CentralAlgebra.id A).carrier, L) n n).hom ≫
        (nU.toFunctor.map d₁).app k₁ ≫ (nU.balance n a n).inv ≫ c ≫ J.map (u ×ₘ 𝟙 w) := by
    refine congrArg (_ ≫ ·) (Eq.trans ?_ (congrArg (· ≫ _) hd))
    exact comp₅_reassoc _ _ _ _ _ _ _ _
  refine hdc.trans ?_
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ _) hl₂).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  refine Eq.trans ?_ hρ
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans (Category.id_comp _)
  refine ((nU.toFunctor.obj _).map_comp _ _).symm.trans
    ((congrArg (nU.toFunctor.obj _).map ?_).trans
    ((nU.toFunctor.obj _).map_id _))
  change (λ_ n).hom ≫ (ρ_ n).inv = 𝟙 (n ⊗ n)
  simp [n, unitors_equal]

/-- On the first central image, the movement and the agreement of the crossed pairing of units
are the centred structure and the middle isomorphisms. -/
theorem unitCrossed_leftImage
    (hl : ∀ a : A.carrier,
      l.middle.hom.app a ≫ ι.hom.app ((C.central.left.obj a).1) = l.leftIso.inv.app a)
    (a : A.carrier) :
    (UC.centeredLeft.iso a ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).hom ≫
        _ ⊴ᵣ (h.tripleLeftImageSnd γP γT a).hom ≫
          ((h.unitCrossed G α hG ι nU).agree (C.leftFunctor.obj a)).hom =
      ((h.unitCrossed G α hG ι nU).move (C.leftFunctor.obj a)).hom ≫
        _ ⊴ᵣ (h.tripleLeftImageMid γP γT a).hom :=
  (cancel_mono ((h.unitModel G α hG ι nU).right
    ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier)
      ((𝟙_ C.carrier, MonoidalOpposite.mop (C.leftFunctor.obj a)), 𝟙_ C.carrier)).hom).1
    ((h.unitCrossed_agree_leftImage G α hG ι nU a).trans
      (h.unitCrossed_move_leftImage G α hG ι nU hl a).symm)

/-- On the second central image, the movement of the crossed pairing of units is the centred
structure. -/
theorem unitCrossed_move_rightImage
    (hl' : ∀ b : B.carrier, l.rightIso.hom.app b ≫ ι.hom.app ((C.central.right.obj b).1) = 𝟙 _)
    (b : B.carrier) :
    (UC.centeredRight.iso b ((nU.toFunctor.obj (𝟙_ C.carrier)).obj (𝟙_ C.carrier))).hom ≫
        _ ⊴ᵣ (h.tripleRightImageFst γP γT b).hom =
      ((h.unitCrossed G α hG ι nU).move (C.rightFunctor.obj b)).hom := by
  let J := Functor.uncurry.obj nU.toFunctor
  let R := C.rightFunctor.obj b
  let M := h.unitModel G α hG ι nU
  let q : TwoSidedTriple C.carrier := (𝟙_ (C.carrier × C.carrierᴹᵒᵖ), R)
  refine (cancel_mono (M.right ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier) q).hom).1 ?_
  refine Eq.trans ?_ (Eq.symm ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))))))
  erw [h.unitModel_right_hom G α hG ι nU]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    (MonoidalRightAction.actionHomRight_comp _ _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (h.rightIso_map_fst G α hG nU _ _)).trans
          (Category.assoc _ _ _))))))).trans ?_
  let n : C.carrier := 𝟙_ C.carrier
  let w : C.carrier := 𝟙_ C.carrier ⊗ R
  let z : C.carrier := (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier
  let g₀ := ((rightEndofunctor G).map (ε (h.pairsInverse ⋙ γP.proj))).app n
  let g₁ := ((h.pairActionInverse G α).hom.app q.1).app n
  let g₂ : n ⟶ z := (λ_ (𝟙_ C.carrier)).inv ≫ (ρ_ _).inv
  have hn : J.map (g₀ ×ₘ 𝟙 w) ≫ J.map (g₁ ×ₘ 𝟙 w) =
      (nU.toFunctor.map (MonoidalRightAction.actionUnitIso (C := P.carrier)
        (D := (h.unit G α hG).carrier) n).hom).app w ≫ J.map (g₂ ×ₘ 𝟙 w) := by
    let g₃ := (η (rightEndofunctor G)).app n
    have h₁ : (g₀ ×ₘ 𝟙 w) ≫ (g₁ ×ₘ 𝟙 w) = (g₃ ×ₘ 𝟙 w) ≫ (g₂ ×ₘ 𝟙 w) :=
      Prod.ext (h.pairActionInverse_unit G α n) rfl
    refine (J.map_comp _ _).symm.trans ((congrArg J.map h₁).trans ((J.map_comp _ _).trans
      (congrArg (· ≫ _) ?_)))
    exact (congrArg (_ ≫ ·) ((nU.toFunctor.obj _).map_id _)).trans (Category.comp_id _)
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hn))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm.trans ?_
  refine (congrArg (· ≫ _) (nU.centeredRight b n (𝟙_ C.carrier))).trans ?_
  have hι : l.rightIso.hom.app b = ι.inv.app R := by
    refine Eq.trans ?_ (Category.id_comp _)
    rw [← cancel_mono (ι.hom.app R), Category.assoc, Iso.inv_hom_id_app]
    exact (hl' b).trans (Category.id_comp _).symm
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _)).symm
  let e := (nU.toFunctor.obj n).obj (𝟙_ C.carrier)
  refine (congrArg (fun t ↦ (MonoidalLeftAction.actionRight C.carrier e).map t ≫ _) hι).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  let f : R ⊗ 𝟙_ C.carrier ⟶ 𝟙_ C.carrier ⊗ R :=
    ((C.central.right.obj b).2.β (𝟙_ C.carrier)).hom
  refine (congrArg (· ≫ _) (((nU.toFunctor.map (MonoidalLeftAction.actionUnitIso
    (C := (CentralAlgebra.id A).carrier) (D := (h.unit G α hG).carrier)
      n).hom).naturality f))).trans ?_
  refine (J.map_comp ((MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
    (D := (h.unit G α hG).carrier) n).hom ×ₘ f) (g₂ ×ₘ 𝟙 w)).symm.trans
      (Eq.trans (congrArg J.map (Prod.ext ?_ ?_)) (J.map_comp _ _))
  · refine congrArg (_ ≫ ·) ?_
    change (λ_ (𝟙_ C.carrier)).inv ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (λ_ (𝟙_ C.carrier)).inv ▷ _
    monoidal
  · change f ≫ 𝟙 _ = 𝟙 _ ≫ (ρ_ R).hom ≫ (λ_ R).inv
    rw [Category.comp_id, Category.id_comp]
    exact DrinfeldCenter.halfBraiding_unit _

/-- On the second central image, the agreement of the crossed pairing of units is the middle
isomorphism. -/
theorem unitCrossed_agree_rightImage
    (hmid : ∀ b, G.map (γP.middle.hom.app b) ≫
      α.hom.app (𝟙_ C.carrier, (D.central.left.obj b).1) =
        α.hom.app ((C.central.right.obj b).1, 𝟙_ D.carrier) ≫ h.middle.hom.app b)
    (b : B.carrier) :
    ((h.unitCrossed G α hG ι nU).agree (C.rightFunctor.obj b)).hom =
      _ ⊴ᵣ (h.tripleRightImageMid γP γT b).hom := by
  let J := Functor.uncurry.obj nU.toFunctor
  let u : C.carrier × C.carrierᴹᵒᵖ := (C.rightFunctor.obj b, 𝟙_ _)
  let v : C.carrier × C.carrierᴹᵒᵖ :=
    (𝟙_ C.carrier, MonoidalOpposite.mop (C.rightFunctor.obj b))
  let M := h.unitModel G α hG ι nU
  refine (cancel_mono (M.right ((𝟙_ C.carrier, 𝟙_ C.carrier) : C.carrier × C.carrier)
    (v, 𝟙_ C.carrier)).hom).1 ?_
  refine Eq.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))) ?_
  erw [h.unitModel_right_hom G α hG ι nU, h.unitModel_right_hom G α hG ι nU]
  refine Eq.trans ?_ ((congrArg (· ≫ _) (h.rightIso_map_fst G α hG nU _ _)).symm.trans
    (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (J.map_comp _ _).symm.trans (Eq.trans (congrArg J.map (Prod.ext ?_ ?_)) (J.map_comp _ _))
  · refine Eq.trans ?_ (congr_app (h.pairActionInverse_middle G α hmid b) (𝟙_ C.carrier)).symm
    refine congrArg (((h.pairActionInverse G α).hom.app u).app _ ≫ ·) ?_
    change _ = (λ_ (𝟙_ C.carrier)).hom ▷ (C.central.right.obj b).1 ≫
      ((C.central.right.obj b).2.β (𝟙_ C.carrier)).inv ≫ (ρ_ _).inv
    have hb : ((C.central.right.obj b).2.β (𝟙_ C.carrier)).inv =
        (λ_ _).hom ≫ (ρ_ (C.central.right.obj b).1).inv := by
      rw [← cancel_epi ((C.central.right.obj b).2.β (𝟙_ C.carrier)).hom, Iso.hom_inv_id,
        DrinfeldCenter.halfBraiding_unit]
      simp
    rw [hb, Category.assoc]
    rfl
  · change 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) =
      𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier) ≫ 𝟙 (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)
    rfl

end Canon.CentralAlgebra.MopPairing
