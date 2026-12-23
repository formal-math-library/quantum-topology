import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.MopPairing

/-!
# The standard pairings of a central algebra

A central algebra `C` is paired with its opposite `C.mop` by the identity, and its other opposite
`C.mopInv` is paired with `C` by passing to the opposite twice. These pairings give the two
adjoints of `C`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon.CentralAlgebra

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

/-- Forgetting the opposite is cocontinuous linear. -/
theorem isCocontinuousLinear_id_unmop :
    IsCocontinuousLinear k (𝟭 C.carrierᴹᵒᵖ ⋙ unmopFunctor C.carrier) := by
  have : (unmopFunctor C.carrier).Additive := ⟨rfl⟩
  have : (unmopFunctor C.carrier).Linear k := { map_smul := fun _ _ ↦ rfl }
  exact ⟨inferInstanceAs (unmopFunctor C.carrier).Additive,
    inferInstanceAs ((unmopFunctor C.carrier).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (unmopEquiv C.carrier).functor)⟩

/-- Passing to the opposite twice, then back once, is cocontinuous linear. -/
theorem isCocontinuousLinear_mopMop_unmop : IsCocontinuousLinear k
    ((mopMopEquivalence C.carrier).inverse ⋙ unmopFunctor C.carrierᴹᵒᵖ) := by
  have : (CategoryTheory.mopFunctor C.carrier).Additive := ⟨rfl⟩
  have : (CategoryTheory.mopFunctor C.carrier).Linear k := { map_smul := fun _ _ ↦ rfl }
  exact ⟨inferInstanceAs (CategoryTheory.mopFunctor C.carrier).Additive,
    inferInstanceAs ((CategoryTheory.mopFunctor C.carrier).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{v, v} (mopEquiv C.carrier).functor)⟩

/-- A central algebra is paired with its opposite by the identity. -/
noncomputable def mopPairing : MopPairing C C.mop where
  functor := 𝟭 C.carrierᴹᵒᵖ
  monoidal := (inferInstance : (𝟭 C.carrierᴹᵒᵖ).Monoidal)
  cocontinuous := isCocontinuousLinear_id_unmop C
  leftIso := Iso.refl _
  leftIso_isMonoidal := by
    refine @NatTrans.IsMonoidal.mk _ (_) (_) _ (_) (_) _ _ (_) (_) _ ?_ fun x y ↦ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
      refine Eq.symm ((congrArg (· ≫ _)
        (MonoidalCategory.id_tensorHom_id (C := C.carrierᴹᵒᵖ) _ _)).trans ?_)
      exact Category.id_comp _
  leftIso_crossing b d := by
    change ((DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)).2.β d).hom ≫ 𝟙 _ ≫
        d ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ d ≫
          ((DrinfeldCenter.mopFunctor.obj (C.central.right.obj b)).2.β d).hom
    exact ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
        (MonoidalCategory.whiskerLeft_id _ _))).trans
      (Category.comp_id _)).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))).symm
  rightIso := Iso.refl _
  rightIso_isMonoidal := by
    refine @NatTrans.IsMonoidal.mk _ (_) (_) _ (_) (_) _ _ (_) (_) _ ?_ fun x y ↦ ?_
    · exact (Category.comp_id _).trans (Category.id_comp _)
    · refine ((Category.comp_id _).trans (Category.id_comp _)).trans ?_
      refine Eq.symm ((congrArg (· ≫ _)
        (MonoidalCategory.id_tensorHom_id (C := C.carrierᴹᵒᵖ) _ _)).trans ?_)
      exact Category.id_comp _
  rightIso_crossing a d := by
    change ((DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a)).2.β d).hom ≫ 𝟙 _ ≫
        d ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ d ≫
          ((DrinfeldCenter.mopFunctorInv.obj (C.central.left.obj a)).2.β d).hom
    exact ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
        (MonoidalCategory.whiskerLeft_id _ _))).trans
      (Category.comp_id _)).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))).symm

/-- The second opposite of a central algebra is paired with it by passing to the opposite
twice. -/
noncomputable def mopInvPairing : MopPairing C.mopInv C where
  functor := (mopMopEquivalence C.carrier).inverse
  monoidal := (inferInstance : (mopMopEquivalence C.carrier).inverse.Monoidal)
  cocontinuous := isCocontinuousLinear_mopMop_unmop C
  leftIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  leftIso_isMonoidal := by
    refine @NatTrans.IsMonoidal.mk _ (_) (_) _ (_) (_) _ _ (_) (_) _ ?_ fun x y ↦ ?_
    · refine MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext ?_)
      change (𝟙 _ ≫ 𝟙 _ ≫ (ε C.central.left).f) ≫ 𝟙 _ =
        𝟙 (𝟙_ C.carrier) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (ε C.central.left).f
      simp
    · refine MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext ?_)
      change (𝟙 _ ≫ 𝟙 _ ≫ (μ C.central.left x y).f) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ ((C.central.left.obj y).2.β (C.central.left.obj x).1).inv ≫
          ((C.central.left.obj y).2.β (C.central.left.obj x).1).hom ≫ (μ C.central.left x y).f
      refine ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _))).trans ?_
      refine Eq.symm ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans ?_)
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Iso.inv_hom_id_assoc _ _))
  leftIso_crossing b d := by
    refine MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext ?_)
    change ((C.central.left.obj b).2.β d).hom ≫ 𝟙 _ ≫ d ◁ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ▷ d ≫ ((C.central.left.obj b).2.β d).hom
    exact ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
        (MonoidalCategory.whiskerLeft_id _ _))).trans
      (Category.comp_id _)).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))).symm
  rightIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  rightIso_isMonoidal := by
    refine @NatTrans.IsMonoidal.mk _ (_) (_) _ (_) (_) _ _ (_) (_) _ ?_ fun x y ↦ ?_
    · refine MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext ?_)
      change (𝟙 _ ≫ 𝟙 _ ≫ (ε C.central.right).f) ≫ 𝟙 _ =
        𝟙 (𝟙_ C.carrier) ≫ 𝟙 _ ≫ 𝟙 _ ≫ (ε C.central.right).f
      simp
    · refine MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext ?_)
      have h : ((DrinfeldCenter.mopμInvIso
          (DrinfeldCenter.mopFunctorInv.obj (C.central.right.obj x))
          (DrinfeldCenter.mopFunctorInv.obj (C.central.right.obj y))).hom.f.unmop).unmop =
        ((C.central.right.obj x).2.β (C.central.right.obj y).1).hom := by
        rw [DrinfeldCenter.mopμInvIso_hom]
        rfl
      change (𝟙 _ ≫ 𝟙 _ ≫ (μ C.central.right x y).f) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ ((DrinfeldCenter.mopμInvIso
            (DrinfeldCenter.mopFunctorInv.obj (C.central.right.obj x))
            (DrinfeldCenter.mopFunctorInv.obj (C.central.right.obj y))).hom.f.unmop).unmop ≫
          (DrinfeldCenter.mopμInvIso (C.central.right.obj x) (C.central.right.obj y)).hom.f.unmop ≫
            (μ C.central.right x y).f
      rw [h, DrinfeldCenter.mopμInvIso_hom]
      refine ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _))).trans ?_
      refine Eq.symm ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans ?_)
      exact (Category.id_comp _).trans ((Category.id_comp _).trans (Iso.hom_inv_id_assoc _ _))
  rightIso_crossing a d := by
    refine MonoidalOpposite.hom_ext (MonoidalOpposite.hom_ext ?_)
    change ((C.central.right.obj a).2.β d).hom ≫ 𝟙 _ ≫ d ◁ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ▷ d ≫ ((C.central.right.obj a).2.β d).hom
    exact ((congrArg (_ ≫ ·) ((Category.id_comp _).trans
        (MonoidalCategory.whiskerLeft_id _ _))).trans
      (Category.comp_id _)).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _))).symm

/-- The identity pairing is by an equivalence. -/
theorem isEquivalence_mopPairing : C.mopPairing.functor.IsEquivalence :=
  (CategoryTheory.Equivalence.refl (C := C.carrierᴹᵒᵖ)).isEquivalence_functor

/-- The pairing by passing to the opposite twice is by an equivalence. -/
theorem isEquivalence_mopInvPairing : C.mopInvPairing.functor.IsEquivalence :=
  (mopMopEquivalence C.carrier).isEquivalence_inverse

end Canon.CentralAlgebra
