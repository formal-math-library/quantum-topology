import Canon.Other.Proofs.Lemmas.Category.Monoidal.UnitCompatible
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison.Left
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparisons with left actions given by endofunctors

When a left action is given by a monoidal functor to endofunctors composed in the opposite order,
a comparison along a central functor is a comparison of the right action with any monoidal
functor isomorphic to the composite, multiplicative up to the swap that the central functor
carries to the half-braiding.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] endofunctorMonoidalCategory

/-- Eliminating an inverse pair between two squares. -/
theorem tensor_square {E : Type u₃} [Category.{v₃} E] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ Y₁ Z : E}
    {a : X₁ ⟶ X₂} {d : X₂ ⟶ X₃} {u : X₃ ⟶ X₂} {b : X₂ ⟶ X₄} {c : X₄ ⟶ X₅} {p : X₅ ⟶ X₆}
    {g : X₆ ⟶ X₇} {x₁ : X₁ ⟶ X₈} {x₂ : X₈ ⟶ X₉} {x₃ : X₉ ⟶ X₇} {e : X₇ ⟶ Y₁} {Y₀ : E}
    {e₀ : X₆ ⟶ Y₀} {v : Y₀ ⟶ Y₁} {w : Y₁ ⟶ Z} {t : X₈ ⟶ Z} (hd : d ≫ u = 𝟙 _)
    (h : a ≫ b ≫ c ≫ p ≫ g = x₁ ≫ x₂ ≫ x₃) (hg : g ≫ e = e₀ ≫ v) (ht : t = x₂ ≫ x₃ ≫ e ≫ w) :
    x₁ ≫ t = (a ≫ d) ≫ u ≫ b ≫ c ≫ (p ≫ e₀) ≫ v ≫ w := by
  subst ht
  simp only [Category.assoc]
  rw [reassoc_of% hd, ← reassoc_of% hg, reassoc_of% h]

/-- Eliminating two inverse pairs around a crossing. -/
theorem middle_square {E : Type u₃} [Category.{v₃} E] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y Z W : E}
    {e : X₁ ⟶ X₂} {c' : X₂ ⟶ X₃} {x : X₃ ⟶ X₄} {g : X₄ ⟶ W} {g₁ : X₄ ⟶ X₅} {g₂ : X₅ ⟶ W}
    {a : X₅ ⟶ X₆} {a' : X₆ ⟶ X₅} {c : X₃ ⟶ X₂} {w : X₂ ⟶ X₇} {t : X₇ ⟶ X₆} {p : X₁ ⟶ Y}
    {q : Y ⟶ X₇} {n : X₆ ⟶ Z} {b : Z ⟶ W} (hg : g = g₁ ≫ g₂) (hx : x ≫ g₁ ≫ a = c ≫ w ≫ t)
    (ha : a ≫ a' = 𝟙 _) (hc : c' ≫ c = 𝟙 _) (hp : p ≫ q = e ≫ w) (hn : a' ≫ g₂ = n ≫ b) :
    (e ≫ c') ≫ x ≫ g = p ≫ q ≫ t ≫ n ≫ b := by
  have h : x ≫ g₁ = c ≫ w ≫ t ≫ a' := by
    have := hx =≫ a'
    simpa [ha] using this
  subst hg
  simp only [Category.assoc]
  rw [reassoc_of% h, reassoc_of% hc, hn, reassoc_of% hp]

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P]
  (F : A ⥤ DrinfeldCenter P) [F.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction A M]
  (G : P ⥤ (M ⥤ M)ᴹᵒᵖ) [G.Monoidal] {Ψ : A ⥤ (M ⥤ M)ᴹᵒᵖ} [Ψ.Monoidal]
  (χ : (F ⋙ DrinfeldCenter.forget P) ⋙ G ≅ Ψ) [NatTrans.IsMonoidal χ.hom]

/-- A comparison of a functor isomorphic to the action along the central functor with the right
action gives one with the left action. -/
noncomputable def LeftCentralComparison.ofEndofunctor (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F b a ≫ F.map (s a b) = (β_ (F.obj a) (F.obj b)).inv ≫ μ F a b)
    (e : ∀ a m, (Ψ.obj a).unmop.obj m ≅ m ⊙ᵣ a)
    (e_left : ∀ {a a' : A} (f : a ⟶ a') m,
      (Ψ.map f).unmop.app m ≫ (e a' m).hom = (e a m).hom ≫ m ⊴ᵣ f)
    (e_right : ∀ a {m m' : M} (g : m ⟶ m'),
      (Ψ.obj a).unmop.map g ≫ (e a m').hom = (e a m).hom ≫ g ⊵ᵣ a)
    (e_unit : ∀ m, (e (𝟙_ A) m).hom ≫ (ρᵣ m).hom = (η Ψ).unmop.app m)
    (e_tensor : ∀ a b m, (e (a ⊗ b) m).hom ≫ (αᵣ m a b).hom =
      (Ψ.map (s b a)).unmop.app m ≫ (δ Ψ b a).unmop.app m ≫
        (e b ((Ψ.obj a).unmop.obj m)).hom ≫ (e a m).hom ⊵ᵣ b) :
    letI := actionOfMonoidalFunctorToEndofunctorMop G
    LeftCentralComparison F M :=
  letI := actionOfMonoidalFunctorToEndofunctorMop G
  { iso := fun a m ↦ (χ.app a).unmop.app m ≪≫ e a m
    naturality_left := fun {a a'} f m ↦ by
      change (G.map (F.map f).f).unmop.app m ≫ (χ.hom.app a').unmop.app m ≫ (e a' m).hom =
        ((χ.hom.app a).unmop.app m ≫ (e a m).hom) ≫ m ⊴ᵣ f
      rw [Category.assoc, ← e_left f m]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t ↦ t.unmop.app m ≫ _) (χ.hom.naturality f)).trans (Category.assoc _ _ _))
    naturality_right := fun a {m m'} g ↦ by
      change (G.obj (F.obj a).1).unmop.map g ≫ (χ.hom.app a).unmop.app m' ≫ (e a m').hom =
        ((χ.hom.app a).unmop.app m ≫ (e a m).hom) ≫ g ⊵ᵣ a
      rw [Category.assoc, ← e_right a g]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) ((χ.hom.app a).unmop.naturality g)).trans (Category.assoc _ _ _))
    iso_unit := fun m ↦ by
      change ((χ.hom.app (𝟙_ A)).unmop.app m ≫ (e (𝟙_ A) m).hom) ≫ (ρᵣ m).hom =
        (G.map (η F).f).unmop.app m ≫ (η G).unmop.app m
      rw [Category.assoc, e_unit]
      have h : χ.hom.app (𝟙_ A) ≫ η Ψ = G.map (η F).f ≫ η G := by
        refine (natTrans_isMonoidal_η χ.hom).trans ?_
        have e₁ : η (DrinfeldCenter.forget P) = 𝟙 _ := rfl
        simp only [comp_η, e₁]
        erw [Category.comp_id]
        rfl
      exact congrArg (fun t ↦ t.unmop.app m) h
    iso_tensor := fun a b m ↦ by
      let x : P := (F.obj a).1
      let y : P := (F.obj b).1
      have hδF : (δ F a b).f ≫ ((F.obj b).2.β x).inv = (F.map (s b a)).f ≫ (δ F b a).f := by
        have h₁ : F.map (s b a) ≫ δ F b a = δ F a b ≫ (β_ (F.obj b) (F.obj a)).inv := by
          have h := congrArg (fun f ↦ δ F a b ≫ f ≫ δ F b a) (hs b a)
          simpa using h
        have h₂ : (β_ (F.obj b) (F.obj a)).inv.f = ((F.obj b).2.β x).inv := by
          refine (cancel_epi ((F.obj b).2.β x).hom).1 (Eq.trans ?_ (Iso.hom_inv_id _).symm)
          exact congrArg Center.Hom.f (β_ (F.obj b) (F.obj a)).hom_inv_id
        exact ((congrArg Center.Hom.f h₁).trans (congrArg (_ ≫ ·) h₂)).symm
      have h : G.map (δ F a b).f ≫ G.map ((F.obj b).2.β x).inv ≫ δ G y x ≫
          (χ.hom.app b ⊗ₘ χ.hom.app a) =
            χ.hom.app (a ⊗ b) ≫ Ψ.map (s b a) ≫ δ Ψ b a := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((G.map_comp _ _).symm.trans
          ((congrArg G.map hδF).trans (G.map_comp _ _)))).trans ?_)
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine Eq.trans ?_ ((congrArg (· ≫ δ Ψ b a) (χ.hom.naturality (s b a))))
        refine (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ (natTrans_isMonoidal_δ χ.hom b a)
        have e₁ : δ (DrinfeldCenter.forget P) (F.obj b) (F.obj a) = 𝟙 _ := rfl
        simp only [comp_δ, Category.assoc, e₁]
        exact congrArg (fun t ↦ G.map t ≫ _) (Category.comp_id _).symm
      change ((χ.hom.app (a ⊗ b)).unmop.app m ≫ (e (a ⊗ b) m).hom) ≫ (αᵣ m a b).hom =
        ((G.map (δ F a b).f).unmop.app m ≫ (δ G x y).unmop.app m) ≫
          ((μ G x y).unmop.app m ≫ (G.map ((F.obj b).2.β x).inv).unmop.app m ≫
              (δ G y x).unmop.app m) ≫
            ((χ.hom.app b).unmop.app ((G.obj x).unmop.obj m) ≫
              (e b ((G.obj x).unmop.obj m)).hom) ≫
              ((χ.hom.app a).unmop.app m ≫ (e a m).hom) ⊵ᵣ b
      have hμ : (δ G x y).unmop.app m ≫ (μ G x y).unmop.app m = 𝟙 _ :=
        congrArg (fun t ↦ t.unmop.app m) (Functor.Monoidal.δ_μ G x y)
      simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
      exact tensor_square hμ (congrArg (fun t ↦ t.unmop.app m) h)
        (e_right b ((χ.hom.app a).unmop.app m)) (e_tensor a b m) }

/-- The commutation that comes with such a comparison, at an object whose action is given. -/
theorem LeftCentralComparison.ofEndofunctor_middle (s : ∀ a b : A, b ⊗ a ⟶ a ⊗ b)
    (hs : ∀ a b, μ F b a ≫ F.map (s a b) = (β_ (F.obj a) (F.obj b)).inv ≫ μ F a b)
    (e : ∀ a m, (Ψ.obj a).unmop.obj m ≅ m ⊙ᵣ a) (e_left)
    (e_right : ∀ a {m m' : M} (g : m ⟶ m'),
      (Ψ.obj a).unmop.map g ≫ (e a m').hom = (e a m).hom ≫ g ⊵ᵣ a) (e_unit) (e_tensor)
    (c : P) (m : M) (a : A) {N : (M ⥤ M)ᴹᵒᵖ} (α : G.obj c ≅ N) (T : Ψ.obj a ⊗ N ⟶ N ⊗ Ψ.obj a)
    (hT : μ G (F.obj a).1 c ≫ G.map ((F.obj a).2.β c).hom ≫ δ G c (F.obj a).1 ≫
        G.obj c ◁ χ.hom.app a ≫ α.hom ▷ Ψ.obj a =
      χ.hom.app a ▷ G.obj c ≫ Ψ.obj a ◁ α.hom ≫ T) :
    letI := actionOfMonoidalFunctorToEndofunctorMop G
    ((LeftCentralComparison.ofEndofunctor F G χ s hs e e_left e_right e_unit e_tensor).middle
        c m a).hom =
      α.hom.unmop.app m ⊵ᵣ a ≫ (e a (N.unmop.obj m)).inv ≫ T.unmop.app m ≫
        N.unmop.map (e a m).hom ≫ α.inv.unmop.app (m ⊙ᵣ a) := by
  let X := (μ G (F.obj a).1 c ≫ G.map ((F.obj a).2.β c).hom ≫ δ G c (F.obj a).1).unmop.app m
  have h₁ : X ≫ (G.obj c).unmop.map ((χ.hom.app a).unmop.app m) ≫ α.hom.unmop.app _ =
      (χ.hom.app a).unmop.app _ ≫ (Ψ.obj a).unmop.map (α.hom.unmop.app m) ≫ T.unmop.app m :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (congrArg (fun t ↦ t.unmop.app m) hT))
  have hα : α.hom.unmop.app ((Ψ.obj a).unmop.obj m) ≫ α.inv.unmop.app _ = 𝟙 _ :=
    congrArg (fun t ↦ t.unmop.app ((Ψ.obj a).unmop.obj m)) α.hom_inv_id
  have hχ : (χ.inv.app a).unmop.app ((G.obj c).unmop.obj m) ≫
      (χ.hom.app a).unmop.app ((G.obj c).unmop.obj m) = 𝟙 _ :=
    congrArg (fun t ↦ t.unmop.app ((G.obj c).unmop.obj m)) (χ.inv_hom_id_app a)
  have h₂ : α.hom.unmop.app m ⊵ᵣ a ≫ (e a (N.unmop.obj m)).inv =
      (e a ((G.obj c).unmop.obj m)).inv ≫ (Ψ.obj a).unmop.map (α.hom.unmop.app m) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e_right]
  change ((e a ((G.obj c).unmop.obj m)).inv ≫ (χ.inv.app a).unmop.app ((G.obj c).unmop.obj m)) ≫
      X ≫ (G.obj c).unmop.map ((χ.hom.app a).unmop.app m ≫ (e a m).hom) = _
  exact middle_square ((G.obj c).unmop.map_comp _ _) h₁ hα hχ h₂
    (α.inv.unmop.naturality (e a m).hom).symm

end Canon
