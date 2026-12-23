import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.CenteringLift
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Translations

/-!
# Translations by composites as extensions of componentwise translations

An action of a composite of the sources, or of the targets, that translates balanced pairs
componentwise restricts to the extension of the componentwise translations, with its morphisms,
tensor products and commutation.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

namespace CenteredBimodule

open BalancedPair BalancedPair.ComponentwiseData

attribute [local instance] outerRightAction outerLeftAction fstLeftAction sndLeftAction
  fstRightAction sndRightAction MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂}
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalRightAction.actionRight M.carrier b).Linear k]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Additive]
  [∀ b : A₂.carrier, (MonoidalLeftAction.actionLeft N.carrier b).Linear k]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {B : BalancedFunctor k A₂.carrier M.carrier N.carrier P}

section Sources

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [MonoidalLeftAction X.carrier P] (s : SourceTranslations γ M N B)

/-- Translations by the values on pairs of the sources extend the componentwise ones. -/
def SourceTranslations.extension :
    letI := (sourcePairData M N).action k
    ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P)
      (C₁.carrier × C₂.carrier) :=
  letI := (sourcePairData M N).action k
  { functor := fun p ↦ MonoidalLeftAction.actionLeft P (γ.proj.obj p)
    mem := fun _ ↦ s.cocontinuous _
    iso := fun p y ↦ s.iso p y
    iso_naturality := fun p _ _ f ↦ s.iso_naturality p f }

variable (h : B.IsBalancedDeligneKellyProduct)

/-- The extension sends a morphism of pairs to the action of its image. -/
theorem SourceTranslations.extension_actMap_app {p q : C₁.carrier × C₂.carrier} (φ : p ⟶ q)
    (z : P) :
    letI := (sourcePairData M N).action k
    (s.extension.actMap h.restrictsUniquely φ).app z = γ.proj.map φ ⊵ₗ z := by
  let _ := (sourcePairData M N).action k
  refine congr_app (h.restrictsUniquely.ext (θ := (MonoidalLeftAction.curriedAction X.carrier P).map
    (γ.proj.map φ)) (s.extension.mem p) (s.extension.mem q) fun y ↦ ?_) z
  rw [ActionExtension.actMap_app, ← Category.assoc]
  exact ((Iso.eq_comp_inv _).2 (s.iso_naturality_left φ y)).symm

/-- The extension at a tensor product of pairs acts by the multiplication of the composite. -/
theorem SourceTranslations.extension_actAssoc_hom_app (p q : C₁.carrier × C₂.carrier) (z : P) :
    letI := (sourcePairData M N).action k
    (s.extension.actAssoc h.restrictsUniquely p q).hom.app z =
      δ γ.proj p q ⊵ₗ z ≫ (αₗ (γ.proj.obj p) (γ.proj.obj q) z).hom := by
  let _ := (sourcePairData M N).action k
  let θ : s.extension.functor (p ⊗ q) ⟶ s.extension.functor q ⋙ s.extension.functor p :=
    { app := fun z ↦ δ γ.proj p q ⊵ₗ z ≫ (αₗ (γ.proj.obj p) (γ.proj.obj q) z).hom
      naturality := fun z z' f ↦ by
        change γ.proj.obj (p ⊗ q) ⊴ₗ f ≫ _ ≫ _ = (_ ≫ _) ≫ γ.proj.obj p ⊴ₗ γ.proj.obj q ⊴ₗ f
        simp [MonoidalLeftAction.action_exchange_assoc] }
  refine congr_app (h.restrictsUniquely.ext (θ := θ) (s.extension.mem _)
    (h.restrictsUniquely.comp_mem (s.extension.mem q) (s.extension.mem p)) fun y ↦ ?_) z
  refine ((cancel_mono (γ.proj.obj p ⊴ₗ (s.iso q y).hom ≫
    (s.iso p (act q y)).hom)).1 ?_)
  refine (s.extension.actAssoc_hom_app_comp h.restrictsUniquely p q y).trans ?_
  exact ((Category.assoc _ _ _).trans (s.iso_tensor p q y)).symm

/-- A crossing of pairs, transported to the extension. -/
theorem SourceTranslations.extension_crossing {p q p' q' : C₁.carrier × C₂.carrier}
    (β : p ⊗ q ⟶ q' ⊗ p') (z : P) :
    letI := (sourcePairData M N).action k
    (s.extension.actAssoc h.restrictsUniquely p q).inv.app z ≫
        (s.extension.actMap h.restrictsUniquely β).app z ≫
          (s.extension.actAssoc h.restrictsUniquely q' p').hom.app z =
      (αₗ (γ.proj.obj p) (γ.proj.obj q) z).inv ≫
        (μ γ.proj p q ≫ γ.proj.map β ≫ δ γ.proj q' p') ⊵ₗ z ≫
          (αₗ (γ.proj.obj q') (γ.proj.obj p') z).hom := by
  let _ := (sourcePairData M N).action k
  refine (cancel_epi ((s.extension.actAssoc h.restrictsUniquely p q).hom.app z)).1 ?_
  refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (s.extension_actMap_app h β z)
    (s.extension_actAssoc_hom_app h q' p' z)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (s.extension_actAssoc_hom_app h p q z)).symm)
  refine Eq.symm ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_))
  refine (MonoidalLeftAction.comp_actionHomLeft_assoc _ _ _ _).symm.trans ?_
  rw [Functor.Monoidal.δ_μ_assoc, MonoidalLeftAction.comp_actionHomLeft]
  exact Category.assoc _ _ _

end Sources

section Targets

variable [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ,
    (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  [MonoidalRightAction Y.carrier P] (t : TargetTranslations γ' M N B)

/-- Translations by the values on pairs of the targets extend the componentwise ones. -/
def TargetTranslations.extension :
    letI := (targetPairData M N).action k
    ActionExtension (BalancedPair.extend B) (cocontinuousLinearFunctors k P P)
      (D₁.carrier × D₂.carrier)ᴹᵒᵖ :=
  letI := (targetPairData M N).action k
  { functor := fun q ↦ MonoidalRightAction.actionRight P (γ'.proj.obj q.unmop)
    mem := fun _ ↦ t.cocontinuous _
    iso := fun q y ↦ t.iso q.unmop y
    iso_naturality := fun q _ _ f ↦ t.iso_naturality q.unmop f }

variable (h : B.IsBalancedDeligneKellyProduct)

/-- The extension sends a morphism of pairs to the action of its image. -/
theorem TargetTranslations.extension_actMap_app {p q : D₁.carrier × D₂.carrier} (φ : p ⟶ q)
    (z : P) :
    letI := (targetPairData M N).action k
    (t.extension.actMap h.restrictsUniquely φ.mop).app z = z ⊴ᵣ γ'.proj.map φ := by
  let _ := (targetPairData M N).action k
  refine congr_app (h.restrictsUniquely.ext
    (θ := (MonoidalRightAction.curriedAction Y.carrier P).map (γ'.proj.map φ))
    (t.extension.mem (mop p)) (t.extension.mem (mop q)) fun y ↦ ?_) z
  rw [ActionExtension.actMap_app, ← Category.assoc]
  exact ((Iso.eq_comp_inv _).2 (t.iso_naturality_right φ y)).symm

/-- The extension at a tensor product of pairs acts by the multiplication of the composite. -/
theorem TargetTranslations.extension_actAssoc_hom_app (p q : D₁.carrier × D₂.carrier) (z : P) :
    letI := (targetPairData M N).action k
    (t.extension.actAssoc h.restrictsUniquely (mop q) (mop p)).hom.app z =
      z ⊴ᵣ δ γ'.proj p q ≫ (αᵣ z (γ'.proj.obj p) (γ'.proj.obj q)).hom := by
  let _ := (targetPairData M N).action k
  let θ : t.extension.functor (mop q ⊗ mop p) ⟶
      t.extension.functor (mop p) ⋙ t.extension.functor (mop q) :=
    { app := fun z ↦ z ⊴ᵣ δ γ'.proj p q ≫ (αᵣ z (γ'.proj.obj p) (γ'.proj.obj q)).hom
      naturality := fun z z' f ↦ by
        change f ⊵ᵣ γ'.proj.obj (p ⊗ q) ≫ _ ≫ _ = (_ ≫ _) ≫ (f ⊵ᵣ γ'.proj.obj p) ⊵ᵣ γ'.proj.obj q
        simp [← MonoidalRightAction.action_exchange_assoc] }
  refine congr_app (h.restrictsUniquely.ext (θ := θ) (t.extension.mem _)
    (h.restrictsUniquely.comp_mem (t.extension.mem (mop p)) (t.extension.mem (mop q)))
      fun y ↦ ?_) z
  refine ((cancel_mono ((t.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫
    (t.iso q (act (mop p) y)).hom)).1 ?_)
  refine (t.extension.actAssoc_hom_app_comp h.restrictsUniquely (mop q) (mop p) y).trans ?_
  exact ((Category.assoc _ _ _).trans (t.iso_tensor p q y)).symm

/-- A crossing of pairs, transported to the extension. -/
theorem TargetTranslations.extension_crossing {p q p' q' : D₁.carrier × D₂.carrier}
    (β : p ⊗ q ⟶ q' ⊗ p') (z : P) :
    letI := (targetPairData M N).action k
    (t.extension.actAssoc h.restrictsUniquely (mop q) (mop p)).inv.app z ≫
        (t.extension.actMap h.restrictsUniquely (a := mop q ⊗ mop p) (a' := mop p' ⊗ mop q')
            β.mop).app z ≫
          (t.extension.actAssoc h.restrictsUniquely (mop p') (mop q')).hom.app z =
      (αᵣ z (γ'.proj.obj p) (γ'.proj.obj q)).inv ≫
        z ⊴ᵣ (μ γ'.proj p q ≫ γ'.proj.map β ≫ δ γ'.proj q' p') ≫
          (αᵣ z (γ'.proj.obj q') (γ'.proj.obj p')).hom := by
  let _ := (targetPairData M N).action k
  refine (cancel_epi ((t.extension.actAssoc h.restrictsUniquely (mop q) (mop p)).hom.app z)).1 ?_
  refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (t.extension_actMap_app h β z)
    (t.extension_actAssoc_hom_app h q' p' z)).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (t.extension_actAssoc_hom_app h p q z)).symm)
  refine Eq.symm ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_))
  refine (MonoidalRightAction.actionHomRight_comp_assoc _ _ _ _).symm.trans ?_
  rw [Functor.Monoidal.δ_μ_assoc, MonoidalRightAction.actionHomRight_comp]
  exact Category.assoc _ _ _

end Targets

section Commutation

variable [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft M.carrier p).Linear k]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Additive]
  [∀ p : C₁.carrier × C₂.carrier, (MonoidalLeftAction.actionLeft N.carrier p).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft M.carrier q).Linear k]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Additive]
  [∀ q : (D₁.carrier × D₂.carrier)ᴹᵒᵖ, (MonoidalLeftAction.actionLeft N.carrier q).Linear k]
  [MonoidalLeftAction X.carrier P] [MonoidalRightAction Y.carrier P]
  [BimoduleCategory k X.carrier Y.carrier P]
  (s : SourceTranslations γ M N B) (t : TargetTranslations γ' M N B)
  (h : B.IsBalancedDeligneKellyProduct)
  (hmid : ∀ p q y,
    (BimoduleCategory.middle k (γ.proj.obj p) ((BalancedPair.extend B).obj y)
        (γ'.proj.obj q)).hom ≫
      γ.proj.obj p ⊴ₗ (t.iso q y).hom ≫ (s.iso p _).hom =
    (s.iso p y).hom ⊵ᵣ γ'.proj.obj q ≫ (t.iso q _).hom ≫
      (BalancedPair.extend B).map (pairCommHom M N p (mop q) y))

include hmid in
/-- The extensions commute by the middle isomorphism. -/
theorem productComm_inv_app (p : C₁.carrier × C₂.carrier) (q : D₁.carrier × D₂.carrier) (z : P) :
    (productComm M N h s.extension t.extension p (mop q)).inv.app z =
      (BimoduleCategory.middle k (γ.proj.obj p) z (γ'.proj.obj q)).inv := by
  let _ := (sourcePairData M N).action k
  let _ := (targetPairData M N).action k
  let L := s.extension
  let R := t.extension
  let θ : L.functor p ⋙ R.functor (mop q) ≅ R.functor (mop q) ⋙ L.functor p :=
    NatIso.ofComponents (fun z ↦ BimoduleCategory.middle k (γ.proj.obj p) z (γ'.proj.obj q))
      fun g ↦ BimoduleCategory.middle_naturality _ g _
  suffices H : productComm M N h s.extension t.extension p (mop q) = θ by
    rw [H]
    rfl
  refine Iso.ext (h.restrictsUniquely.ext (h.restrictsUniquely.comp_mem (L.mem p) (R.mem _))
    (h.restrictsUniquely.comp_mem (R.mem _) (L.mem p)) fun y ↦ ?_)
  refine (cancel_mono ((L.functor p).map (R.iso (mop q) y).hom ≫ (L.iso p _).hom)).1 ?_
  exact (L.commIso_hom_app_comp h.restrictsUniquely R _ _ p (mop q) y).trans (hmid p q y).symm

end Commutation

end CenteredBimodule

end Canon
