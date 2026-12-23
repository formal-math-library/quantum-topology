import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparisons with actions given by endofunctors

When a right action is given by a monoidal functor to endofunctors, a comparison along a central
functor is a comparison of the left action with any monoidal functor isomorphic to the composite,
multiplicative up to the swap that the central functor carries to the half-braiding.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P]
  (F : A ⥤ DrinfeldCenter P) [F.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction A M]
  (G : P ⥤ M ⥤ M) [G.Monoidal] {Ψ : A ⥤ M ⥤ M} [Ψ.Monoidal]
  (χ : (F ⋙ DrinfeldCenter.forget P) ⋙ G ≅ Ψ) [NatTrans.IsMonoidal χ.hom]

/-- A comparison of the left action with a functor isomorphic to the action along the central
functor gives one with the right action. -/
noncomputable def CentralComparison.ofEndofunctor (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F b a ≫ F.map (s a b) = (β_ (F.obj a) (F.obj b)).inv ≫ μ F a b)
    (e : ∀ a m, a ⊙ₗ m ≅ (Ψ.obj a).obj m)
    (e_left : ∀ {a a' : A} (f : a ⟶ a') m,
      f ⊵ₗ m ≫ (e a' m).hom = (e a m).hom ≫ (Ψ.map f).app m)
    (e_right : ∀ a {m m' : M} (g : m ⟶ m'),
      a ⊴ₗ g ≫ (e a m').hom = (e a m).hom ≫ (Ψ.obj a).map g)
    (e_unit : ∀ m, (e (𝟙_ A) m).hom ≫ (η Ψ).app m = (λₗ m).hom)
    (e_tensor : ∀ a b m, (e (a ⊗ b) m).hom = (αₗ a b m).hom ≫ a ⊴ₗ (e b m).hom ≫
      (e a ((Ψ.obj b).obj m)).hom ≫ (μ Ψ b a).app m ≫ (Ψ.map (s a b)).app m) :
    letI := actionOfMonoidalFunctorToEndofunctor G
    CentralComparison F M :=
  letI := actionOfMonoidalFunctorToEndofunctor G
  { iso := fun a m ↦ e a m ≪≫ ((χ.app a).app m).symm
    naturality_left := fun {a a'} f m ↦ by
      change f ⊵ₗ m ≫ (e a' m).hom ≫ (χ.inv.app a').app m =
        ((e a m).hom ≫ (χ.inv.app a).app m) ≫ (G.map (F.map f).f).app m
      rw [reassoc_of% (e_left f m)]
      exact (congrArg (_ ≫ ·) (congr_app (χ.inv.naturality f) m)).trans
        (Category.assoc _ _ _).symm
    naturality_right := fun a {m m'} g ↦ by
      change a ⊴ₗ g ≫ (e a m').hom ≫ (χ.inv.app a).app m' =
        ((e a m).hom ≫ (χ.inv.app a).app m) ≫ (G.obj (F.obj a).1).map g
      rw [reassoc_of% (e_right a g)]
      exact (congrArg (_ ≫ ·) ((χ.inv.app a).naturality g)).trans (Category.assoc _ _ _).symm
    iso_unit := fun m ↦ by
      have h : χ.inv.app (𝟙_ A) ≫ G.map (η F).f ≫ η G = η Ψ := by
        have h₁ := NatTrans.IsMonoidal.unit (τ := χ.inv)
        have h₂ : χ.inv.app (𝟙_ A) ≫ η ((F ⋙ DrinfeldCenter.forget P) ⋙ G) = η Ψ := by
          rw [← cancel_epi (Functor.Monoidal.εIso Ψ).hom]
          change ε Ψ ≫ _ = ε Ψ ≫ _
          rw [reassoc_of% h₁, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
        rw [← h₂]
        simp only [comp_η, Functor.map_comp, Category.assoc]
        have e₁ : η (DrinfeldCenter.forget P) = 𝟙 _ := rfl
        rw [e₁]
        simp
      change ((e (𝟙_ A) m).hom ≫ (χ.inv.app _).app m) ≫ (G.map (η F).f).app m ≫ (η G).app m =
        (λₗ m).hom
      refine ((Category.assoc _ _ _).trans ?_).trans (e_unit m)
      exact congrArg (_ ≫ ·) (congr_app h m)
    iso_tensor := fun a b m ↦ by
      let x : P := (F.obj a).1
      let y : P := (F.obj b).1
      have h : (χ.inv.app b ⊗ₘ χ.inv.app a) ≫ μ G y x ≫
          G.map ((F.obj a).2.β y).inv ≫ δ G x y =
            μ Ψ b a ≫ Ψ.map (s a b) ≫ χ.inv.app (a ⊗ b) ≫
              G.map (δ F a b).f ≫ δ G x y := by
        rw [χ.inv.naturality_assoc, reassoc_of% (NatTrans.IsMonoidal.tensor (τ := χ.inv) b a)]
        simp only [comp_μ, Functor.comp_map, Functor.map_comp, Category.assoc]
        have e₁ : μ (DrinfeldCenter.forget P) (F.obj b) (F.obj a) = 𝟙 _ := rfl
        have e₂ : ((F.obj a).2.β y).inv =
            (μ F b a).f ≫ (F.map (s a b)).f ≫ (δ F a b).f := by
          have h₁ : (β_ (F.obj a) (F.obj b)).inv = μ F b a ≫ F.map (s a b) ≫ δ F a b := by
            rw [reassoc_of% hs a b, Functor.Monoidal.μ_δ, Category.comp_id]
          have h₂ : (β_ (F.obj a) (F.obj b)).inv.f = ((F.obj a).2.β y).inv := by
            refine (cancel_epi ((F.obj a).2.β y).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
            exact congrArg Center.Hom.f (β_ (F.obj a) (F.obj b)).hom_inv_id
          exact h₂.symm.trans (congrArg Center.Hom.f h₁)
        have e₃ := (congrArg G.map e₂).trans
          ((G.map_comp _ _).trans (congrArg (_ ≫ ·) (G.map_comp _ _)))
        erw [e₁, CategoryTheory.Functor.map_id, Category.id_comp]
        rw [e₃]
        simp only [Category.assoc]
        rfl
      change ((e (a ⊗ b) m).hom ≫ (χ.inv.app (a ⊗ b)).app m) ≫
          (G.map (δ F a b).f).app m ≫ (δ G x y).app m =
        (αₗ a b m).hom ≫ a ⊴ₗ ((e b m).hom ≫ (χ.inv.app b).app m) ≫
          ((e a ((G.obj y).obj m)).hom ≫ (χ.inv.app a).app ((G.obj y).obj m)) ≫
            (μ G y x).app m ≫ (G.map ((F.obj a).2.β y).inv).app m ≫ (δ G x y).app m
      simp only [e_tensor, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((e_right a ((χ.inv.app b).app m) =≫ _).trans
          (Category.assoc _ _ _)))).symm
      refine congrArg (_ ≫ ·) ?_
      have h' := congr_app h m
      simp only [NatTrans.comp_app] at h'
      refine h'.symm.trans ?_
      change ((χ.inv.app a).app _ ≫ (G.obj x).map ((χ.inv.app b).app m)) ≫ _ = _
      exact ((congrArg (· ≫ _) ((χ.inv.app a).naturality ((χ.inv.app b).app m)).symm)).trans
        (Category.assoc _ _ _) }

/-- The commutation that comes with such a comparison, at an object whose action is given. -/
theorem CentralComparison.ofEndofunctor_middle (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F b a ≫ F.map (s a b) = (β_ (F.obj a) (F.obj b)).inv ≫ μ F a b)
    (e : ∀ a m, a ⊙ₗ m ≅ (Ψ.obj a).obj m) (e_left) (e_right : ∀ a {m m' : M} (g : m ⟶ m'),
      a ⊴ₗ g ≫ (e a m').hom = (e a m).hom ≫ (Ψ.obj a).map g) (e_unit) (e_tensor)
    (a : A) (m : M) (p : P) {N : M ⥤ M} (α : G.obj p ≅ N) (T : Ψ.obj a ⊗ N ⟶ N ⊗ Ψ.obj a)
    (hT : μ G (F.obj a).1 p ≫ G.map ((F.obj a).2.β p).hom ≫ δ G p (F.obj a).1 ≫
        G.obj p ◁ χ.hom.app a ≫ α.hom ▷ Ψ.obj a =
      χ.hom.app a ▷ G.obj p ≫ Ψ.obj a ◁ α.hom ≫ T) :
    letI := actionOfMonoidalFunctorToEndofunctor G
    ((CentralComparison.ofEndofunctor F G χ s hs e e_left e_right e_unit e_tensor).middle
        a m p).hom =
      α.hom.app (a ⊙ₗ m) ≫ N.map (e a m).hom ≫ T.app m ≫ (e a (N.obj m)).inv ≫
        a ⊴ₗ α.inv.app m := by
  let X := (μ G (F.obj a).1 p ≫ G.map ((F.obj a).2.β p).hom ≫ δ G p (F.obj a).1).app m
  have hχ : (χ.inv.app a).app m ≫ (χ.hom.app a).app m = 𝟙 _ :=
    congr_app (χ.inv_hom_id_app a) m
  have h₁ : X ≫ (χ.hom.app a).app ((G.obj p).obj m) ≫ (Ψ.obj a).map (α.hom.app m) =
      (G.obj p).map ((χ.hom.app a).app m) ≫ α.hom.app _ ≫ T.app m :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (congr_app hT m))
  have h₂ : ∀ {u v : M} (g : u ⟶ v), (Ψ.obj a).map g ≫ (e a v).inv = (e a u).inv ≫ a ⊴ₗ g :=
    fun {u v} g ↦ by rw [Iso.comp_inv_eq, Category.assoc, e_right a g, Iso.inv_hom_id_assoc]
  change (G.obj p).map ((e a m).hom ≫ (χ.inv.app a).app m) ≫ X ≫
      ((χ.hom.app a).app ((G.obj p).obj m) ≫ (e a ((G.obj p).obj m)).inv) = _
  have h₃ : (e a ((G.obj p).obj m)).inv =
      (Ψ.obj a).map (α.hom.app m) ≫ (e a (N.obj m)).inv ≫ a ⊴ₗ α.inv.app m := by
    rw [reassoc_of% (h₂ (α.hom.app m)), ← MonoidalLeftAction.actionHomRight_comp,
      Iso.hom_inv_id_app, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  rw [h₃]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (((Category.assoc _ _ _).trans h₁) =≫ _)))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (((G.obj p).map_comp _ _).symm.trans (congrArg (G.obj p).map
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hχ).trans (Category.comp_id _))))))).trans ?_
  exact α.hom.naturality_assoc _ _

end Canon
