import Canon.Other.Proofs.Category.IndFiniteSemisimple
import Canon.Other.Proofs.Lemmas.Category.Center.TwoSidedModule
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CompositeModuleHom
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Retract

/-!
# Bimodules on which a composite of algebras acts from both sides

Let a composite of central algebras act on a tensor category from both sides along pairs, and let
a braided category act from the right through a functor to the centre, its middle isomorphisms on
pairs being the half-braidings. Then the module endomorphisms of the right translations are the
morphisms of the centre between images, and the compact-preserving module endofunctors are direct
summands of right translations once the objects of the centre compatible with the action are
direct summands of images.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace Canon.TwoSidedAction

universe w v u u₁

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [IsLocallyPresentable.{v} M] [MonoidalLeftAction T.carrier M]
  {P : Type u₁} [Category.{v} P] [MonoidalCategory P] [Preadditive P] [Linear k P]
  [MonoidalRightAction P M] [BimoduleCategory k T.carrier P M]
  [∀ d : P, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M d)]
  {J : Mᴹᵒᵖ × M ⥤ T.carrier} [J.Monoidal] (S : TwoSidedAction J)
  {R : P ⥤ DrinfeldCenter M}
  (ρ : ∀ d : P, tensorRight (R.obj d).1 ≅
    (d ⊙ₗ CocontinuousModuleFunctor.idObj k T.carrier M).obj.functor)
  (hρn : ∀ {d d' : P} (g : d ⟶ d') (x : M),
    x ◁ (R.map g).f ≫ (ρ d').hom.app x = (ρ d).hom.app x ≫ x ⊴ᵣ g)
  (hρ : ∀ (d : P) (p : Mᴹᵒᵖ × M) (x : M),
    (p.2 ◁ (ρ d).hom.app x) ▷ p.1.unmop ≫
        (S.comparison (d ⊙ₗ CocontinuousModuleFunctor.idObj k T.carrier M).obj.functor p x).hom =
      DrinfeldCenter.throughPair (R.obj d) p.2 x p.1.unmop ≫
        (ρ d).hom.app ((p.2 ⊗ x) ⊗ p.1.unmop))

omit [IsLocallyPresentable.{v} M] in
include hρn hρ in
/-- When the functor to the centre is bijective on morphisms between two objects, so is acting
from the right, onto the module transformations between their translations. -/
theorem existsUnique_actionHomRight {d d' : P}
    (hR : Function.Bijective fun g : d ⟶ d' ↦ R.map g)
    (α : d ⊙ₗ CocontinuousModuleFunctor.idObj k T.carrier M ⟶
      d' ⊙ₗ CocontinuousModuleFunctor.idObj k T.carrier M) :
    ∃! g : d ⟶ d', ∀ x : M, CocontinuousModuleFunctor.app α x = x ⊴ᵣ g := by
  obtain ⟨f, hf⟩ := S.exists_hom_of_comm (ρ d) (ρ d') (hρ d) (hρ d') α.hom.natTrans
    fun p x ↦ CocontinuousModuleFunctor.app_μₗ α (J.obj p) x
  obtain ⟨g, rfl⟩ := hR.2 f
  refine ⟨g, fun x ↦ ((cancel_epi ((ρ d).hom.app x)).1 ((hρn g x).symm.trans (hf x))).symm,
    fun g' hg' ↦ hR.1 (DrinfeldCenter.hom_ext ((cancel_mono (λ_ (R.obj d').1).inv).1 ?_))⟩
  have h : 𝟙_ M ◁ (R.map g').f = 𝟙_ M ◁ (R.map g).f :=
    (cancel_mono ((ρ d').hom.app (𝟙_ M))).1 ((hρn g' (𝟙_ M)).trans
      ((congrArg (_ ≫ ·) (hg' (𝟙_ M)).symm).trans (hf (𝟙_ M)).symm))
  rw [leftUnitor_inv_naturality, leftUnitor_inv_naturality]
  exact congrArg (_ ≫ ·) h

variable (γ : CentralAlgebraComposition C D T)

include hρ γ in
/-- If the compact objects of the centre compatible with the action are direct summands of images,
the compact-preserving module endofunctors are direct summands of right translations. -/
theorem exists_retract_actionObj
    (hgen : ∀ q, ∃ p, Nonempty (J.obj p ≅ γ.proj.obj q))
    (hQ : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier m))
    [IsFinitelyPresentable.{v} (𝟙_ M)]
    (hZ : ∀ Z : DrinfeldCenter M, IsFinitelyPresentable.{v} Z.1 →
      (∀ {p q : Mᴹᵒᵖ × M} (m : J.obj p ⟶ J.obj q) (x : M),
        S.action m (x ⊗ Z.1) ≫ DrinfeldCenter.throughPair Z q.2 x q.1.unmop =
          DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫ S.action m x ▷ Z.1) →
      ∃ d : P, Nonempty (Retract Z (R.obj d)))
    (F : CocontinuousModuleFunctor k T.carrier M M) (hF : IsCompactPreserving F.obj.functor) :
    ∃ d : P, Nonempty (Retract F (d ⊙ₗ CocontinuousModuleFunctor.idObj k T.carrier M)) := by
  obtain ⟨Z, σ, ⟨e⟩, hσ⟩ := S.exists_center F.obj.functor
  have : IsFinitelyPresentable.{v} Z.1 :=
    have := hF (𝟙_ M) inferInstance
    isCardinalPresentable_of_iso e.symm _
  obtain ⟨d, ⟨r⟩⟩ := hZ Z this fun m x ↦ S.action_throughPair σ hσ m x
  let G := d ⊙ₗ CocontinuousModuleFunctor.idObj k T.carrier M
  have ext : ∀ {F F' : CocontinuousModuleFunctor k T.carrier M M} {Z W : DrinfeldCenter M}
      (σ : tensorRight Z.1 ≅ F.obj.functor) (τ : tensorRight W.1 ≅ F'.obj.functor)
      (_ : ∀ (p : Mᴹᵒᵖ × M) (x : M),
        (p.2 ◁ σ.hom.app x) ▷ p.1.unmop ≫ (S.comparison F.obj.functor p x).hom =
          DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫ σ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop))
      (_ : ∀ (p : Mᴹᵒᵖ × M) (x : M),
        (p.2 ◁ τ.hom.app x) ▷ p.1.unmop ≫ (S.comparison F'.obj.functor p x).hom =
          DrinfeldCenter.throughPair W p.2 x p.1.unmop ≫ τ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop))
      (f : Z ⟶ W), ∃ φ : F ⟶ F', ∀ x,
        x ◁ f.f ≫ τ.hom.app x = σ.hom.app x ≫ CocontinuousModuleFunctor.app φ x := by
    intro F F' Z W σ τ hσ hτ f
    let φ := σ.inv ≫ ((curriedTensor M).flip.map f.f) ≫ τ.hom
    have hφ : ∀ x, x ◁ f.f ≫ τ.hom.app x = σ.hom.app x ≫ φ.app x := fun x ↦ by simp [φ]
    refine ⟨CocontinuousModuleFunctor.homMk φ fun q m ↦ γ.comm_μₗ_of_proj hQ hQ F F' φ
      (fun p x ↦ ?_) q m, hφ⟩
    obtain ⟨p', ⟨i⟩⟩ := hgen p
    exact comm_μₗ_of_iso φ i (S.comm_of_hom σ τ hσ hτ f φ hφ p' x)
  obtain ⟨φ, hφ⟩ := ext σ (ρ d) hσ (hρ d) r.i
  obtain ⟨ψ, hψ⟩ := ext (ρ d) σ (hρ d) hσ r.r
  refine ⟨d, ⟨⟨φ, ψ, CocontinuousModuleFunctor.hom_ext fun x ↦
    (cancel_epi (σ.hom.app x)).1 ?_⟩⟩⟩
  change σ.hom.app x ≫ CocontinuousModuleFunctor.app φ x ≫ CocontinuousModuleFunctor.app ψ x =
    σ.hom.app x ≫ 𝟙 _
  rw [← reassoc_of% hφ x, ← hψ x, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have h : r.i.f ≫ r.r.f = 𝟙 Z.1 := congrArg (fun m ↦ m.f) r.retract
  rw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

end Canon.TwoSidedAction
