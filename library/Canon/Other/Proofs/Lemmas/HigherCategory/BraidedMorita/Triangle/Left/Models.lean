import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.Linear
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.TwoSidedFrame

/-!
# Triples in the whiskerings of the first triangle

For a pairing of `C` with `D` by an equivalence, triples from `C`, its opposite and `C` map to the
triple composite `T` through either order of composition. The whiskered unit and counit, restricted
along this map, receive pairs of `C` linearly, triples acting by multiplication.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u₁ u₂ u₃

section

variable (X : Type u₁) [Category.{v} X] [MonoidalCategory X]
  (Y : Type u₂) [Category.{v} Y] [MonoidalCategory Y]
  (Z : Type u₃) [Category.{v} Z] [MonoidalCategory Z]

/-- Regrouping triples to the right is monoidal. -/
@[implicit_reducible]
def prodAssociatorMonoidal : (CategoryTheory.prod.associator X Y Z).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun p q r ↦ by ext <;> simp [CategoryTheory.prod.associator]
      left_unitality := fun p ↦ by ext <;> simp [CategoryTheory.prod.associator]
      right_unitality := fun p ↦ by ext <;> simp [CategoryTheory.prod.associator] }

end

namespace CentralAlgebra.MopPairing

attribute [local instance] endofunctorMonoidalCategory CenteredBimodule.outerRightAction
  CenteredBimodule.outerLeftAction prodAssociatorMonoidal

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C T : CentralAlgebra A B} {D : CentralAlgebra B A} (h : MopPairing C D) [h.functor.IsEquivalence]

/-- The inverse of the pairing is monoidal. -/
noncomputable instance : h.functor.inv.Monoidal :=
  letI : h.functor.asEquivalence.functor.Monoidal := h.monoidal
  h.functor.asEquivalence.inverseMonoidal

/-- The pairing undoes its inverse. -/
noncomputable def inverseIso : h.functor.inv ⋙ h.functor ≅ 𝟭 C.carrierᴹᵒᵖ :=
  h.functor.asEquivalence.counitIso

set_option backward.isDefEq.respectTransparency false in
instance : NatTrans.IsMonoidal h.inverseIso.hom :=
  letI : h.functor.asEquivalence.functor.Monoidal := h.monoidal
  letI : h.functor.asEquivalence.inverse.Monoidal :=
    h.functor.asEquivalence.inverseMonoidal
  haveI : h.functor.asEquivalence.IsMonoidal := inferInstance
  inferInstanceAs (NatTrans.IsMonoidal h.functor.asEquivalence.counit)

/-- Pairs from `C` and its opposite as pairs from `C` and `D`. -/
noncomputable abbrev pairsInverse : C.carrier × C.carrierᴹᵒᵖ ⥤ C.carrier × D.carrier :=
  (𝟭 C.carrier).prod h.functor.inv

/-- The pairing undoes its inverse on pairs. -/
noncomputable def pairsInverseIso :
    h.pairsInverse ⋙ (𝟭 C.carrier).prod h.functor ≅ 𝟭 (C.carrier × C.carrierᴹᵒᵖ) :=
  NatIso.ofComponents (fun p ↦ Iso.prod (Iso.refl p.1) (h.inverseIso.app p.2)) fun f ↦
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        (h.inverseIso.hom.naturality f.2)

instance : NatTrans.IsMonoidal h.pairsInverseIso.hom where
  unit := Prod.ext (by simp [pairsInverseIso]) (NatTrans.IsMonoidal.unit (τ := h.inverseIso.hom))
  tensor p q := Prod.ext (by simp [pairsInverseIso])
    (NatTrans.IsMonoidal.tensor (τ := h.inverseIso.hom) p.2 q.2)

/-- Pairs from the opposite of `C` and `C` as pairs from `D` and `C`. -/
noncomputable abbrev copairsInverse : C.carrierᴹᵒᵖ × C.carrier ⥤ D.carrier × C.carrier :=
  h.functor.inv.prod (𝟭 C.carrier)

/-- The pairing undoes its inverse on pairs in the other order. -/
noncomputable def copairsInverseIso :
    h.copairsInverse ⋙ h.functor.prod (𝟭 C.carrier) ≅ 𝟭 (C.carrierᴹᵒᵖ × C.carrier) :=
  NatIso.ofComponents (fun p ↦ Iso.prod (h.inverseIso.app p.1) (Iso.refl p.2)) fun f ↦
    Prod.ext (h.inverseIso.hom.naturality f.1) ((Category.comp_id _).trans
        (Category.id_comp _).symm)

instance : NatTrans.IsMonoidal h.copairsInverseIso.hom where
  unit := Prod.ext (NatTrans.IsMonoidal.unit (τ := h.inverseIso.hom))
    (by simp [copairsInverseIso])
  tensor p q := Prod.ext (NatTrans.IsMonoidal.tensor (τ := h.inverseIso.hom) p.1 q.1)
    (by simp [copairsInverseIso])

variable {P : CentralAlgebra A A} {Q : CentralAlgebra B B}

/-- Pairs from the opposite of `C` and `C` act through the composite by multiplication from both
sides. -/
noncomputable def copairActionInverse {γQ : CentralAlgebraComposition D C Q}
    (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ)
    (α' : γQ.proj ⋙ G' ≅ h.copairAction) :
    (h.copairsInverse ⋙ γQ.proj) ⋙ leftEndofunctor G' ≅
      C.toTensorCat.twoSidedTensorMop ⋙ cocontinuousMopι :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft h.copairsInverse
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α' cocontinuousMopι ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h.copairsInverseIso
          (C.toTensorCat.twoSidedTensorMop ⋙ cocontinuousMopι) ≪≫
        Functor.leftUnitor _

instance {γQ : CentralAlgebraComposition D C Q}
    (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
    (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom] :
    NatTrans.IsMonoidal (h.copairActionInverse G' α').hom := by
  unfold copairActionInverse
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_

/-- Pairs from `C` and its opposite act through the composite by multiplication from both
sides. -/
noncomputable def pairActionInverse {γP : CentralAlgebraComposition C D P}
    (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier)
    (α : γP.proj ⋙ G ≅ h.pairAction) :
    (h.pairsInverse ⋙ γP.proj) ⋙ rightEndofunctor G ≅
      C.toTensorCat.twoSidedTensor ⋙ ObjectProperty.ι _ :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft h.pairsInverse
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α (ObjectProperty.ι _) ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight h.pairsInverseIso
          (C.toTensorCat.twoSidedTensor ⋙ ObjectProperty.ι _) ≪≫
        Functor.leftUnitor _

instance {γP : CentralAlgebraComposition C D P}
    (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
    (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom] :
    NatTrans.IsMonoidal (h.pairActionInverse G α).hom := by
  unfold pairActionInverse
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
  repeat' first | exact inferInstance |
    refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_

/-- Triples from `C`, its opposite and `C` in the first order of composition. -/
noncomputable abbrev tripleProj (γP : CentralAlgebraComposition C D P)
    (γT : CentralAlgebraComposition P C T) : TwoSidedTriple C.carrier ⥤ T.carrier :=
  (h.pairsInverse ⋙ γP.proj).prod (𝟭 C.carrier) ⋙ γT.proj

/-- Triples from `C`, its opposite and `C` as pairs from `C` and the second composite. -/
noncomputable abbrev cotripleMap (γQ : CentralAlgebraComposition D C Q) :
    TwoSidedTriple C.carrier ⥤ C.carrier × Q.carrier :=
  CategoryTheory.prod.associator C.carrier C.carrierᴹᵒᵖ C.carrier ⋙
    (𝟭 C.carrier).prod (h.copairsInverse ⋙ γQ.proj)

section

variable {γP : CentralAlgebraComposition C D P} {γT : CentralAlgebraComposition P C T}
  {γQ : CentralAlgebraComposition D C Q} {γT' : CentralAlgebraComposition C Q T}
  {β : ∀ (c : C.carrier) (d : D.carrier) (g : C.carrier),
      γT.proj.obj (γP.proj.obj (c, d), g) ≅ γT'.proj.obj (c, γQ.proj.obj (d, g))}
  (hβ : CentralAlgebraComposition.IsAssociativity γP γT γQ γT' β)

/-- Associativity matches the two maps of triples to the composite. -/
noncomputable def tripleAssoc : h.tripleProj γP γT ≅ h.cotripleMap γQ ⋙ γT'.proj :=
  NatIso.ofComponents (fun q ↦ β q.1.1 (h.functor.inv.obj q.1.2) q.2)
    fun f ↦ hβ.naturality f.1.1 (h.functor.inv.map f.1.2) f.2

instance : NatTrans.IsMonoidal (h.tripleAssoc hβ).hom where
  unit := by
    have e₁ : ε ((h.pairsInverse ⋙ γP.proj).prod (𝟭 C.carrier)) =
        (ε γP.proj ≫ γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε h.functor.inv)) ×ₘ 𝟙 (𝟙_ C.carrier) := by
      simp
      rfl
    have e₂ : ε (h.cotripleMap γQ) = 𝟙 (𝟙_ C.carrier) ×ₘ
        (ε γQ.proj ≫ γQ.proj.map (ε h.functor.inv ×ₘ 𝟙 (𝟙_ C.carrier))) := by
      have hA : ε (CategoryTheory.prod.associator C.carrier C.carrierᴹᵒᵖ C.carrier) = 𝟙 _ := rfl
      refine Prod.ext ?_ ?_ <;> simp [hA]
      all_goals try rfl
      refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
        (congrArg Prod.snd (CategoryTheory.Functor.map_id _ _))).trans ?_)
      exact Category.comp_id _
    have n := hβ.naturality (𝟙 (𝟙_ C.carrier)) (ε h.functor.inv) (𝟙 (𝟙_ C.carrier))
    change ε (h.tripleProj γP γT) ≫ (β _ _ _).hom = ε (h.cotripleMap γQ ⋙ γT'.proj)
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, e₁, e₂]
    simp only [Category.assoc]
    rw [show ((ε γP.proj ≫ γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε h.functor.inv)) ×ₘ
        𝟙 (𝟙_ C.carrier)) = (ε γP.proj ×ₘ 𝟙 (𝟙_ C.carrier)) ≫
          (γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε h.functor.inv) ×ₘ 𝟙 (𝟙_ C.carrier)) by simp,
      Functor.map_comp, Category.assoc]
    refine (congrArg (fun t ↦ ε γT.proj ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 _) ≫ t) n).trans ?_
    erw [reassoc_of% hβ.unit]
    refine congrArg (_ ≫ ·) ((γT'.proj.map_comp _ _).symm.trans (congrArg γT'.proj.map ?_))
    simp
  tensor p q := by
    have e₁ : μ ((h.pairsInverse ⋙ γP.proj).prod (𝟭 C.carrier)) p q =
        (μ γP.proj (h.pairsInverse.obj p.1) (h.pairsInverse.obj q.1) ≫
          γP.proj.map (𝟙 (p.1.1 ⊗ q.1.1) ×ₘ μ h.functor.inv p.1.2 q.1.2)) ×ₘ
            𝟙 (p.2 ⊗ q.2) := by
      simp
      rfl
    have e₂ : μ (h.cotripleMap γQ) p q = 𝟙 (p.1.1 ⊗ q.1.1) ×ₘ
        (μ γQ.proj (h.functor.inv.obj p.1.2, p.2) (h.functor.inv.obj q.1.2, q.2) ≫
          γQ.proj.map (μ h.functor.inv p.1.2 q.1.2 ×ₘ 𝟙 (p.2 ⊗ q.2))) := by
      have hA : μ (CategoryTheory.prod.associator C.carrier C.carrierᴹᵒᵖ C.carrier) p q = 𝟙 _ :=
        rfl
      refine Prod.ext ?_ ?_ <;> simp [hA]
      all_goals try rfl
      refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
        (congrArg Prod.snd (CategoryTheory.Functor.map_id _ _))).trans ?_)
      exact Category.comp_id _
    have n := hβ.naturality (𝟙 (p.1.1 ⊗ q.1.1)) (μ h.functor.inv p.1.2 q.1.2) (𝟙 (p.2 ⊗ q.2))
    change μ (h.tripleProj γP γT) p q ≫ (β _ _ _).hom =
      ((β _ _ _).hom ⊗ₘ (β _ _ _).hom) ≫ μ (h.cotripleMap γQ ⋙ γT'.proj) p q
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, e₁, e₂]
    simp only [Category.assoc]
    rw [show ((μ γP.proj (h.pairsInverse.obj p.1) (h.pairsInverse.obj q.1) ≫
          γP.proj.map (𝟙 (p.1.1 ⊗ q.1.1) ×ₘ μ h.functor.inv p.1.2 q.1.2)) ×ₘ 𝟙 (p.2 ⊗ q.2)) =
        (μ γP.proj (h.pairsInverse.obj p.1) (h.pairsInverse.obj q.1) ×ₘ 𝟙 (p.2 ⊗ q.2)) ≫
          (γP.proj.map (𝟙 (p.1.1 ⊗ q.1.1) ×ₘ μ h.functor.inv p.1.2 q.1.2) ×ₘ
            𝟙 (p.2 ⊗ q.2)) by simp,
      Functor.map_comp, Category.assoc]
    erw [n]
    erw [reassoc_of% (hβ.tensor p.1.1 q.1.1 (h.functor.inv.obj p.1.2) (h.functor.inv.obj q.1.2)
      p.2 q.2)]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((γT'.proj.map_comp _ _).symm.trans (congrArg γT'.proj.map ?_)))
    simp

end

section

variable {γP : CentralAlgebraComposition C D P} {γT : CentralAlgebraComposition P C T}
  (G : P.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γP.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))

attribute [local instance] tripleRightAction sndSelfLeftAction tripleLeftAction fstSelfRightAction

/-- Pairs of `C` as pairs from the unit and `C`. -/
noncomputable def unitPairs :
    C.carrier × C.carrier ⥤ (h.unit G α hG).carrier × C.identityBimodule.carrier :=
  𝟭 _

/-- Pairs of `C` map linearly to those of the unit and `C`. -/
noncomputable def unitPairsLinear :
    letI := prodLeftAction (CentralAlgebra.id A).carrier C.carrier (h.unit G α hG).carrier
      C.identityBimodule.carrier
    letI : MonoidalRightAction (P.carrier × C.carrier)
        ((h.unit G α hG).carrier × C.identityBimodule.carrier) :=
      prodRightAction P.carrier C.carrier
    BimoduleMapAlong (inclRight (CentralAlgebra.id A).carrier C.carrier)
      ((h.pairsInverse ⋙ γP.proj).prod (𝟭 C.carrier))
      (h.unitPairs G α hG)
      tripleRightMiddle
      (fun p m q ↦ Iso.prod (BimoduleCategory.middle k p.1 m.1 q.1)
        (BimoduleCategory.middle k p.2 m.2 q.2)) :=
  letI := prodLeftAction (CentralAlgebra.id A).carrier C.carrier (h.unit G α hG).carrier
    C.identityBimodule.carrier
  letI : MonoidalRightAction (P.carrier × C.carrier)
      ((h.unit G α hG).carrier × C.identityBimodule.carrier) :=
    prodRightAction P.carrier C.carrier
  { left := fun x m ↦ Iso.prod
      (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
        (D := (h.unit G α hG).carrier) m.1) (Iso.refl _)
    right := fun m q ↦ Iso.prod (((h.pairActionInverse G α).app q.1).app m.1) (Iso.refl _)
    left_natural_left := fun {x x'} f m ↦ by
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (Category.comp_id _).symm
        exact (congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft
            (C := (CentralAlgebra.id A).carrier)
          (D := (h.unit G α hG).carrier) _ _)).trans (Category.id_comp _)
      · change f ▷ m.2 ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ m.2
        simp
    left_natural_right := fun x {m m'} g ↦ by
      refine Prod.ext ?_ ?_
      · exact (MonoidalLeftAction.actionUnitIso_hom_naturality (C := (CentralAlgebra.id A).carrier)
          (D := (h.unit G α hG).carrier) g.1).symm
      · change x ◁ g.2 ≫ 𝟙 _ = 𝟙 _ ≫ x ◁ g.2
        simp
    right_natural_right := fun m {q q'} f ↦ by
      refine Prod.ext ?_ ?_
      · exact NatTrans.congr_app ((h.pairActionInverse G α).hom.naturality f.1) m.1
      · change m.2 ◁ f.2 ≫ 𝟙 _ = 𝟙 _ ≫ m.2 ◁ f.2
        simp
    right_natural_left := fun {m m'} g q ↦ by
      refine Prod.ext ?_ ?_
      · exact ((h.pairActionInverse G α).hom.app q.1).naturality g.1
      · change g.2 ▷ q.2 ≫ 𝟙 _ = 𝟙 _ ≫ g.2 ▷ q.2
        simp
    left_assoc := fun x x' m ↦ by
      rw [show δ (inclRight (CentralAlgebra.id A).carrier C.carrier) x x' =
          (λ_ (𝟙_ (CentralAlgebra.id A).carrier)).inv ×ₘ 𝟙 (x ⊗ x') from
        Prod.ext (by simp; rfl) (by simp)]
      let n : (h.unit G α hG).carrier := m.1
      let u := MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier) n
      refine Prod.ext ?_ ?_
      · change u.hom ≫ 𝟙 _ = ((λ_ (𝟙_ (CentralAlgebra.id A).carrier)).inv ⊵ₗ
            n) ≫ (αₗ (𝟙_ (CentralAlgebra.id A).carrier) (𝟙_ (CentralAlgebra.id A).carrier) n).hom ≫
              𝟙_ (CentralAlgebra.id A).carrier ⊴ₗ u.hom ≫ u.hom
        rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, Category.comp_id,
          ← cancel_epi ((λ_ (𝟙_ (CentralAlgebra.id A).carrier)).hom ⊵ₗ
            n), MonoidalLeftAction.hom_inv_actionHomLeft_assoc,
          MonoidalLeftAction.leftUnitor_actionHom, Category.assoc]
      · change 𝟙 _ ≫ (α_ x x' m.2).hom =
          𝟙 (x ⊗ x') ▷ m.2 ≫ (α_ x x' m.2).hom ≫ x ◁ 𝟙 _ ≫ 𝟙 _
        simp
    right_assoc := fun m q q' ↦ by
      let σ := h.pairActionInverse G α
      refine Prod.ext ?_ ?_
      · have key := NatTrans.congr_app (monoidalIso_δ σ q.1 q'.1) m.1
        let e := q.1.2.unmop
        let e' := q'.1.2.unmop
        refine Eq.trans ?_ (key.trans ?_)
        · refine congrArg (_ ≫ ·) ?_
          change ((α_ e' e m.1).hom ▷ (q.1.1 ⊗ q'.1.1) ≫ (α_ _ q.1.1 q'.1.1).inv ≫
              (α_ e' (e ⊗ m.1) q.1.1).hom ▷ q'.1.1) = _
          rw [Functor.OplaxMonoidal.comp_δ]
          change _ = (δ C.toTensorCat.twoSidedTensor q.1 q'.1).hom.app m.1 ≫ _
          erw [Category.comp_id]
          change _ = (α_ ((e' ⊗ e) ⊗ m.1) q.1.1 q'.1.1).inv ≫
            ((α_ e' e m.1).hom ▷ q.1.1 ≫ (α_ e' (e ⊗ m.1) q.1.1).hom) ▷ q'.1.1
          rw [comp_whiskerRight]
          monoidal
        · let R := rightEndofunctor G
          let x := (h.pairsInverse ⋙ γP.proj).obj q.1
          let x' := (h.pairsInverse ⋙ γP.proj).obj q'.1
          rw [show δ ((h.pairsInverse ⋙ γP.proj).prod (𝟭 C.carrier)) q q' =
            δ (h.pairsInverse ⋙ γP.proj) q.1 q'.1 ×ₘ 𝟙 (q.2 ⊗ q'.2) from
              Prod.ext (by simp) (by simp)]
          change ((R.map (δ (h.pairsInverse ⋙ γP.proj) q.1 q'.1)).app m.1 ≫
              (δ R x x').app m.1) ≫ (σ.hom.app q'.1).app ((R.obj x).obj m.1) ≫
                ((C.toTensorCat.twoSidedTensor ⋙ ObjectProperty.ι _).obj q'.1).map
                  ((σ.hom.app q.1).app m.1) =
            (R.map (δ (h.pairsInverse ⋙ γP.proj) q.1 q'.1)).app m.1 ≫ (δ R x x').app m.1 ≫
              (R.obj x').map ((σ.hom.app q.1).app m.1) ≫ (σ.hom.app q'.1).app _
          rw [Category.assoc]
          exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
            ((σ.hom.app q'.1).naturality ((σ.hom.app q.1).app m.1)).symm)
      · change 𝟙 _ ≫ (α_ m.2 q.2 q'.2).inv =
          m.2 ◁ 𝟙 (q.2 ⊗ q'.2) ≫ (α_ m.2 q.2 q'.2).inv ≫ 𝟙 _ ▷ q'.2 ≫ 𝟙 _
        simp
    left_right := fun x m q ↦ by
      refine Prod.ext ?_ ?_
      · let σ := ((h.pairActionInverse G α).hom.app q.1).app m.1
        let n : (h.unit G α hG).carrier := m.1
        change (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
              (D := (h.unit G α hG).carrier) n).hom ⊵ᵣ γP.proj.obj (h.pairsInverse.obj q.1) ≫
            σ ≫ 𝟙 _ =
          (BimoduleCategory.middle k (𝟙_ (CentralAlgebra.id A).carrier) n
              (γP.proj.obj (h.pairsInverse.obj q.1))).hom ≫
            𝟙_ (CentralAlgebra.id A).carrier ⊴ₗ σ ≫
              (MonoidalLeftAction.actionUnitIso (C := (CentralAlgebra.id A).carrier)
                (D := (h.unit G α hG).carrier) _).hom
        erw [← MonoidalLeftAction.actionUnitIso_hom_naturality,
          ← reassoc_of% (BimoduleCategory.triangle_left (k := k)
              (C := (CentralAlgebra.id A).carrier)
            n (γP.proj.obj (h.pairsInverse.obj q.1)))]
        exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
      · change 𝟙 _ ▷ q.2 ≫ 𝟙 _ ≫ (α_ x m.2 q.2).hom =
          (α_ x m.2 q.2).hom ≫ x ◁ 𝟙 _ ≫ 𝟙 _
        simp }

end

section

variable {γQ : CentralAlgebraComposition D C Q} {γT' : CentralAlgebraComposition C Q T}
  (G' : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G'.Monoidal]
  (α' : γQ.proj ⋙ G' ≅ h.copairAction) [NatTrans.IsMonoidal α'.hom]
  (hG' : ∀ m, IsCocontinuousLinear k
    ((G' ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

attribute [local instance] tripleRightAction sndSelfLeftAction tripleLeftAction fstSelfRightAction

/-- Pairs of `C` as pairs from `C` and the counit. -/
noncomputable def counitPairs :
    C.carrier × C.carrier ⥤ C.identityBimodule.carrier × (h.counit G' α' hG').carrier :=
  𝟭 _

/-- Pairs of `C` map linearly to those of `C` and the counit. -/
noncomputable def counitPairsLinear :
    letI := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
      (h.counit G' α' hG').carrier
    letI : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
        (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
      prodRightAction C.carrier (CentralAlgebra.id B).carrier
    BimoduleMapAlong (h.cotripleMap γQ) (inclLeft C.carrier (CentralAlgebra.id B).carrier)
      (h.counitPairs G' α' hG')
      tripleLeftMiddle
      (fun p m q ↦ Iso.prod (BimoduleCategory.middle k p.1 m.1 q.1)
        (BimoduleCategory.middle k p.2 m.2 q.2)) :=
  letI := prodLeftAction C.carrier Q.carrier C.identityBimodule.carrier
    (h.counit G' α' hG').carrier
  letI : MonoidalRightAction (C.carrier × (CentralAlgebra.id B).carrier)
      (C.identityBimodule.carrier × (h.counit G' α' hG').carrier) :=
    prodRightAction C.carrier (CentralAlgebra.id B).carrier
  { left := fun q m ↦ Iso.prod (Iso.refl _)
      (((h.copairActionInverse G' α').app (q.1.2, q.2)).unmop.app m.2)
    right := fun m x ↦ Iso.prod (Iso.refl _)
      (MonoidalRightAction.actionUnitIso (C := (CentralAlgebra.id B).carrier)
        (D := (h.counit G' α' hG').carrier) m.2)
    left_natural_left := fun {q q'} f m ↦ by
      refine Prod.ext ?_ ?_
      · change f.1.1 ▷ m.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1.1 ▷ m.1
        simp
      · exact NatTrans.congr_app (congrArg (fun t ↦ t.unmop)
          ((h.copairActionInverse G' α').hom.naturality (X := (q.1.2, q.2)) (Y := (q'.1.2, q'.2))
            (f.1.2 ×ₘ f.2))) m.2
    left_natural_right := fun q {m m'} g ↦ by
      refine Prod.ext ?_ ?_
      · change q.1.1 ◁ g.1 ≫ 𝟙 _ = 𝟙 _ ≫ q.1.1 ◁ g.1
        simp
      · exact ((h.copairActionInverse G' α').hom.app (q.1.2, q.2)).unmop.naturality g.2
    right_natural_right := fun m {x x'} f ↦ by
      refine Prod.ext ?_ ?_
      · change m.1 ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ m.1 ◁ f
        simp
      · refine Eq.trans ?_ (Category.comp_id _).symm
        exact (congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_id
          (C := (CentralAlgebra.id B).carrier) (D := (h.counit G' α' hG').carrier) _ _)).trans
            (Category.id_comp _)
    right_natural_left := fun {m m'} g x ↦ by
      refine Prod.ext ?_ ?_
      · change g.1 ▷ x ≫ 𝟙 _ = 𝟙 _ ≫ g.1 ▷ x
        simp
      · exact (MonoidalRightAction.actionUnitIso_hom_naturality
          (C := (CentralAlgebra.id B).carrier) (D := (h.counit G' α' hG').carrier) g.2).symm
    left_assoc := fun q q' m ↦ by
      let σ := h.copairActionInverse G' α'
      let e := q.1.2.unmop
      let e' := q'.1.2.unmop
      let u : C.carrierᴹᵒᵖ × C.carrier := (q.1.2, q.2)
      let u' : C.carrierᴹᵒᵖ × C.carrier := (q'.1.2, q'.2)
      let R := leftEndofunctor G'
      let x := (h.copairsInverse ⋙ γQ.proj).obj u
      let x' := (h.copairsInverse ⋙ γQ.proj).obj u'
      rw [show δ (h.cotripleMap γQ) q q' =
        𝟙 (q.1.1 ⊗ q'.1.1) ×ₘ δ (h.copairsInverse ⋙ γQ.proj) u u' from by
          have hA : δ (CategoryTheory.prod.associator C.carrier C.carrierᴹᵒᵖ C.carrier) q q' =
            𝟙 _ := rfl
          rw [Functor.OplaxMonoidal.comp_δ, hA]
          erw [CategoryTheory.Functor.map_id, Category.id_comp]
          exact Prod.ext (by simp; rfl) (by simp; rfl)]
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (α_ q.1.1 q'.1.1 m.1).hom =
          𝟙 (q.1.1 ⊗ q'.1.1) ▷ m.1 ≫ (α_ _ _ m.1).hom ≫ q.1.1 ◁ 𝟙 _ ≫ 𝟙 _
        simp
      · have key := NatTrans.congr_app (congrArg (fun t ↦ t.unmop)
          (monoidalIso_δ σ u u')) m.2
        refine Eq.trans ?_ (key.trans ?_)
        · refine congrArg (_ ≫ ·) ?_
          rw [Functor.OplaxMonoidal.comp_δ]
          change _ = (δ C.toTensorCat.twoSidedTensorMop u u').unmop.hom.app m.2 ≫ 𝟙 _
          rw [Category.comp_id]
          change (α_ _ e' e).inv ≫
            ((α_ q.2 q'.2 m.2).hom ▷ e' ≫ (α_ q.2 (q'.2 ⊗ m.2) e').hom) ▷ e = _
          rfl
        · change ((R.map (δ (h.copairsInverse ⋙ γQ.proj) u u')).unmop.app m.2 ≫
              (δ R x x').unmop.app m.2) ≫ (σ.hom.app u).unmop.app ((R.obj x').unmop.obj m.2) ≫
                ((C.toTensorCat.twoSidedTensorMop ⋙ cocontinuousMopι).obj u).unmop.map
                  ((σ.hom.app u').unmop.app m.2) =
            (R.map (δ (h.copairsInverse ⋙ γQ.proj) u u')).unmop.app m.2 ≫
              (δ R x x').unmop.app m.2 ≫ (R.obj x).unmop.map ((σ.hom.app u').unmop.app m.2) ≫
                (σ.hom.app u).unmop.app _
          rw [Category.assoc]
          exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
            ((σ.hom.app u).unmop.naturality ((σ.hom.app u').unmop.app m.2)).symm)
    right_assoc := fun m x x' ↦ by
      rw [show δ (inclLeft C.carrier (CentralAlgebra.id B).carrier) x x' =
          𝟙 (x ⊗ x') ×ₘ (λ_ (𝟙_ (CentralAlgebra.id B).carrier)).inv from
        Prod.ext (by simp) (by simp; rfl)]
      let n : (h.counit G' α' hG').carrier := m.2
      let u := MonoidalRightAction.actionUnitIso (C := (CentralAlgebra.id B).carrier) n
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (α_ m.1 x x').inv =
          m.1 ◁ 𝟙 (x ⊗ x') ≫ (α_ m.1 x x').inv ≫ 𝟙 _ ▷ x' ≫ 𝟙 _
        simp
      · change u.hom ≫ 𝟙 _ = (n ⊴ᵣ (λ_ (𝟙_ (CentralAlgebra.id B).carrier)).inv) ≫
            (αᵣ n (𝟙_ (CentralAlgebra.id B).carrier) (𝟙_ (CentralAlgebra.id B).carrier)).hom ≫
              u.hom ⊵ᵣ 𝟙_ (CentralAlgebra.id B).carrier ≫ u.hom
        rw [← cancel_epi (n ⊴ᵣ (λ_ (𝟙_ (CentralAlgebra.id B).carrier)).hom),
          MonoidalRightAction.actionHomRight_hom_inv_assoc, Category.comp_id,
          MonoidalRightAction.actionHom_leftUnitor, Category.assoc]
    left_right := fun q m x ↦ by
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ▷ x ≫ 𝟙 _ ≫ (α_ q.1.1 m.1 x).hom =
          (α_ q.1.1 m.1 x).hom ≫ q.1.1 ◁ 𝟙 _ ≫ 𝟙 _
        simp
      · let n : (h.counit G' α' hG').carrier := m.2
        let σ := ((h.copairActionInverse G' α').hom.app (q.1.2, q.2)).unmop.app m.2
        let t := γQ.proj.obj (h.copairsInverse.obj (q.1.2, q.2))
        let n' : (h.counit G' α' hG').carrier :=
          ((C.toTensorCat.twoSidedTensorMop ⋙ cocontinuousMopι).obj (q.1.2, q.2)).unmop.obj m.2
        let σ' : t ⊙ₗ n ⟶ n' := σ
        change σ' ⊵ᵣ 𝟙_ (CentralAlgebra.id B).carrier ≫
            (MonoidalRightAction.actionUnitIso (C := (CentralAlgebra.id B).carrier)
              n').hom ≫ 𝟙 n' =
          (BimoduleCategory.middle k t n (𝟙_ (CentralAlgebra.id B).carrier)).hom ≫
            t ⊴ₗ (MonoidalRightAction.actionUnitIso (C := (CentralAlgebra.id B).carrier) n).hom ≫
              σ'
        erw [Category.comp_id, ← MonoidalRightAction.actionUnitIso_hom_naturality,
          reassoc_of% (BimoduleCategory.triangle_right (k := k) (D := (CentralAlgebra.id B).carrier)
            t n)] }

end

end CentralAlgebra.MopPairing

end Canon
