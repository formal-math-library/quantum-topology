import Canon.Other.Proofs.Lemmas.Category.Center.PairLinear
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Module endofunctors over categories acting from both sides

Let a monoidal category `Q` act on a monoidal category `C` so that, along a monoidal functor from
pairs, pairs act by multiplication from both sides. A module endofunctor of `C` is then tensoring
on the right with an object of the centre, and the half-braiding of that object commutes with the
action of every morphism of `Q` between images of pairs.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Proposition 7.13.8.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction
open Functor.LaxMonoidal Functor.LaxLeftLinear

namespace Canon

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Q : Type u'} [Category.{v'} Q] [MonoidalCategory Q] [MonoidalLeftAction Q C]

/-- An identification of the action along a monoidal functor from pairs with multiplication from
both sides, compatible with units and products. -/
structure TwoSidedAction (J : Cᴹᵒᵖ × C ⥤ Q) [J.Monoidal] where
  /-- The identification. -/
  iso (p : Cᴹᵒᵖ × C) (x : C) : J.obj p ⊙ₗ x ≅ (p.2 ⊗ x) ⊗ p.1.unmop
  naturality_left {p q : Cᴹᵒᵖ × C} (f : p ⟶ q) (x : C) :
    J.map f ⊵ₗ x ≫ (iso q x).hom = (iso p x).hom ≫ ((f.2 ▷ x) ⊗ₘ f.1.unmop)
  naturality_right (p : Cᴹᵒᵖ × C) {x y : C} (g : x ⟶ y) :
    J.obj p ⊴ₗ g ≫ (iso p y).hom = (iso p x).hom ≫ (p.2 ◁ g) ▷ p.1.unmop
  iso_unit (x : C) :
    ε J ⊵ₗ x ≫ (iso (𝟙_ (Cᴹᵒᵖ × C)) x).hom = (λₗ x).hom ≫ (λ_ x).inv ≫ (ρ_ _).inv
  iso_tensor (p q : Cᴹᵒᵖ × C) (x : C) :
    μ J p q ⊵ₗ x ≫ (iso (p ⊗ q) x).hom = (αₗ (J.obj p) (J.obj q) x).hom ≫
      J.obj p ⊴ₗ (iso q x).hom ≫ (iso p ((q.2 ⊗ x) ⊗ q.1.unmop)).hom ≫
        (DrinfeldCenter.pairAssoc p.2 q.2 p.1.unmop q.1.unmop x).inv

namespace TwoSidedAction

variable {J : Cᴹᵒᵖ × C ⥤ Q} [J.Monoidal] (T : TwoSidedAction J)

/-- A morphism between images of pairs, acting between the products from both sides. -/
def action {p q : Cᴹᵒᵖ × C} (m : J.obj p ⟶ J.obj q) (x : C) :
    (p.2 ⊗ x) ⊗ p.1.unmop ⟶ (q.2 ⊗ x) ⊗ q.1.unmop :=
  (T.iso p x).inv ≫ m ⊵ₗ x ≫ (T.iso q x).hom

/-- The action of a morphism is natural in the object acted on. -/
@[reassoc]
theorem action_naturality {p q : Cᴹᵒᵖ × C} (m : J.obj p ⟶ J.obj q) {x y : C} (g : x ⟶ y) :
    (p.2 ◁ g) ▷ p.1.unmop ≫ T.action m y = T.action m x ≫ (q.2 ◁ g) ▷ q.1.unmop := by
  rw [action, action, ← cancel_epi (T.iso p x).hom, ← reassoc_of% T.naturality_right p g]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← T.naturality_right q g, MonoidalLeftAction.action_exchange_assoc]

variable (F : C ⥤ C) [F.LeftLinear Q]

/-- The comparison of a module endofunctor at a pair. -/
noncomputable def comparison (p : Cᴹᵒᵖ × C) (x : C) :
    (p.2 ⊗ F.obj x) ⊗ p.1.unmop ≅ F.obj ((p.2 ⊗ x) ⊗ p.1.unmop) :=
  (T.iso p (F.obj x)).symm ≪≫ Functor.LeftLinear.μₗIso F (J.obj p) x ≪≫ F.mapIso (T.iso p x)

theorem comparison_hom (p : Cᴹᵒᵖ × C) (x : C) :
    (T.comparison F p x).hom =
      (T.iso p (F.obj x)).inv ≫ μₗ F (J.obj p) x ≫ F.map (T.iso p x).hom :=
  rfl

/-- The comparison is natural in the pair. -/
theorem comparison_naturality_left {p q : Cᴹᵒᵖ × C} (f : p ⟶ q) (x : C) :
    ((f.2 ▷ F.obj x) ⊗ₘ f.1.unmop) ≫ (T.comparison F q x).hom =
      (T.comparison F p x).hom ≫ F.map ((f.2 ▷ x) ⊗ₘ f.1.unmop) := by
  rw [comparison_hom, comparison_hom, ← cancel_epi (T.iso p (F.obj x)).hom,
    ← reassoc_of% T.naturality_left f (F.obj x)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [μₗ_naturality_left_assoc, ← F.map_comp, ← F.map_comp, T.naturality_left]

/-- A module endofunctor is tensoring on the right with an object of the centre, carried past
pairs by its half-braiding. -/
theorem exists_center : ∃ (Z : DrinfeldCenter C) (σ : tensorRight Z.1 ≅ F),
    Nonempty (Z.1 ≅ F.obj (𝟙_ C)) ∧ ∀ (p : Cᴹᵒᵖ × C) (x : C),
      (p.2 ◁ σ.hom.app x) ▷ p.1.unmop ≫ (T.comparison F p x).hom =
        DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫ σ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop) := by
  suffices h : ∃ (Z : DrinfeldCenter C) (σ : tensorRight Z.1 ≅ F), Nonempty (Z.1 ≅ F.obj (𝟙_ C)) ∧
      ∀ a x b, (a ◁ σ.hom.app x) ▷ b ≫ (T.comparison F (mop b, a) x).hom =
        DrinfeldCenter.throughPair Z a x b ≫ σ.hom.app ((a ⊗ x) ⊗ b) by
    obtain ⟨Z, σ, e, h⟩ := h
    exact ⟨Z, σ, e, fun p x ↦ h p.2 x p.1.unmop⟩
  refine DrinfeldCenter.exists_center_of_pairLinear F
    (fun a b x ↦ T.comparison F (mop b, a) x) ?_ ?_ ?_ ?_ ?_
  · intro a a' f b x
    simpa using T.comparison_naturality_left F (p := (mop b, a)) (q := (mop b, a'))
      (Prod.mkHom (𝟙 (mop b)) f) x
  · intro a b b' g x
    simpa using T.comparison_naturality_left F (p := (mop b, a)) (q := (mop b', a))
      (Prod.mkHom g.mop (𝟙 a)) x
  · intro a b x x' g
    let p : Cᴹᵒᵖ × C := (mop b, a)
    change (p.2 ◁ F.map g) ▷ p.1.unmop ≫ (T.comparison F p x').hom = _
    rw [comparison_hom, comparison_hom, ← cancel_epi (T.iso p (F.obj x)).hom,
      ← reassoc_of% T.naturality_right p (F.map g)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [μₗ_naturality_right_assoc, ← F.map_comp, ← F.map_comp, T.naturality_right]
    exact (Iso.hom_inv_id_assoc (T.iso p (F.obj x)) _).symm
  · intro a a' b b' x
    let p : Cᴹᵒᵖ × C := (mop b, a)
    let q : Cᴹᵒᵖ × C := (mop b', a')
    change (T.comparison F (p ⊗ q) x).hom ≫
        F.map (DrinfeldCenter.pairAssoc p.2 q.2 p.1.unmop q.1.unmop x).hom =
      (DrinfeldCenter.pairAssoc p.2 q.2 p.1.unmop q.1.unmop (F.obj x)).hom ≫
        (p.2 ◁ (T.comparison F q x).hom) ▷ p.1.unmop ≫
          (T.comparison F p ((q.2 ⊗ x) ⊗ q.1.unmop)).hom
    rw [← cancel_epi (μ J p q ⊵ₗ F.obj x ≫ (T.iso (p ⊗ q) (F.obj x)).hom)]
    conv_rhs => rw [T.iso_tensor p q (F.obj x)]
    simp only [comparison_hom, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [μₗ_naturality_left_assoc, ← F.map_comp, ← F.map_comp, reassoc_of% T.iso_tensor p q x,
      Iso.inv_hom_id, Category.comp_id, ← reassoc_of% T.naturality_right p, Iso.hom_inv_id_assoc]
    simp [Category.assoc]
  · intro x
    change (T.comparison F (𝟙_ (Cᴹᵒᵖ × C)) x).hom ≫ F.map _ = _
    rw [comparison_hom,
      ← cancel_epi (ε J ⊵ₗ F.obj x ≫ (T.iso (𝟙_ (Cᴹᵒᵖ × C)) (F.obj x)).hom)]
    conv_rhs => rw [T.iso_unit (F.obj x)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [μₗ_naturality_left_assoc, ← F.map_comp, ← F.map_comp, reassoc_of% T.iso_unit x]
    simp

variable {F}

/-- The half-braiding of the object of a module endofunctor commutes with the action of every
morphism between images of pairs. -/
theorem action_throughPair {Z : DrinfeldCenter C} (σ : tensorRight Z.1 ≅ F)
    (h : ∀ (p : Cᴹᵒᵖ × C) (x : C),
      (p.2 ◁ σ.hom.app x) ▷ p.1.unmop ≫ (T.comparison F p x).hom =
        DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫ σ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop))
    {p q : Cᴹᵒᵖ × C} (m : J.obj p ⟶ J.obj q) (x : C) :
    T.action m (x ⊗ Z.1) ≫ DrinfeldCenter.throughPair Z q.2 x q.1.unmop =
      DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫ T.action m x ▷ Z.1 := by
  have hF : T.action m (F.obj x) ≫ (T.comparison F q x).hom =
      (T.comparison F p x).hom ≫ F.map (T.action m x) := by
    simp only [action, comparison_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [μₗ_naturality_left_assoc, ← F.map_comp, ← F.map_comp, Iso.hom_inv_id_assoc]
  have hσ : T.action m x ▷ Z.1 ≫ σ.hom.app ((q.2 ⊗ x) ⊗ q.1.unmop) =
      σ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop) ≫ F.map (T.action m x) := σ.hom.naturality _
  rw [← cancel_mono (σ.hom.app ((q.2 ⊗ x) ⊗ q.1.unmop)), Category.assoc, Category.assoc, hσ,
    ← reassoc_of% h p x, ← h q x, ← hF]
  exact (T.action_naturality_assoc m (σ.hom.app x) _).symm

variable {F' : C ⥤ C} [F'.LeftLinear Q]

/-- A transformation of module endofunctors commutes with the lineators at the image of a pair
exactly when it commutes with the comparisons at that pair. -/
theorem comparison_comm_iff (φ : F ⟶ F') (p : Cᴹᵒᵖ × C) (x : C) :
    μₗ F (J.obj p) x ≫ φ.app (J.obj p ⊙ₗ x) = J.obj p ⊴ₗ φ.app x ≫ μₗ F' (J.obj p) x ↔
      (T.comparison F p x).hom ≫ φ.app ((p.2 ⊗ x) ⊗ p.1.unmop) =
        (p.2 ◁ φ.app x) ▷ p.1.unmop ≫ (T.comparison F' p x).hom := by
  rw [comparison_hom, comparison_hom, ← cancel_epi (T.iso p (F.obj x)).hom,
    ← reassoc_of% T.naturality_right p (φ.app x)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, φ.naturality (T.iso p x).hom]
  simp only [← Category.assoc, cancel_mono]

variable {Z W : DrinfeldCenter C} (σ : tensorRight Z.1 ≅ F) (τ : tensorRight W.1 ≅ F')
  (hσ : ∀ (p : Cᴹᵒᵖ × C) (x : C),
    (p.2 ◁ σ.hom.app x) ▷ p.1.unmop ≫ (T.comparison F p x).hom =
      DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫ σ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop))
  (hτ : ∀ (p : Cᴹᵒᵖ × C) (x : C),
    (p.2 ◁ τ.hom.app x) ▷ p.1.unmop ≫ (T.comparison F' p x).hom =
      DrinfeldCenter.throughPair W p.2 x p.1.unmop ≫ τ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop))

include hσ hτ in
/-- Transformations of module endofunctors that commute with the lineators at images of pairs are
given by morphisms of the centre. -/
theorem exists_hom_of_comm (φ : F ⟶ F') (hφ : ∀ (p : Cᴹᵒᵖ × C) (x : C),
    μₗ F (J.obj p) x ≫ φ.app (J.obj p ⊙ₗ x) = J.obj p ⊴ₗ φ.app x ≫ μₗ F' (J.obj p) x) :
    ∃ f : Z ⟶ W, ∀ x, x ◁ f.f ≫ τ.hom.app x = σ.hom.app x ≫ φ.app x := by
  have hθ : ∀ a x b, (a ◁ (σ.hom ≫ φ ≫ τ.inv).app x) ▷ b ≫ DrinfeldCenter.throughPair W a x b =
      DrinfeldCenter.throughPair Z a x b ≫ (σ.hom ≫ φ ≫ τ.inv).app ((a ⊗ x) ⊗ b) := fun a x b ↦ by
    suffices h : ∀ p : Cᴹᵒᵖ × C, (p.2 ◁ (σ.hom ≫ φ ≫ τ.inv).app x) ▷ p.1.unmop ≫
        DrinfeldCenter.throughPair W p.2 x p.1.unmop =
          DrinfeldCenter.throughPair Z p.2 x p.1.unmop ≫
            (σ.hom ≫ φ ≫ τ.inv).app ((p.2 ⊗ x) ⊗ p.1.unmop) from h (mop b, a)
    intro p
    have e : ∀ y, (σ.hom ≫ φ ≫ τ.inv).app y ≫ τ.hom.app y = σ.hom.app y ≫ φ.app y :=
      fun y ↦ by simp
    rw [← cancel_mono (τ.hom.app ((p.2 ⊗ x) ⊗ p.1.unmop)), Category.assoc, Category.assoc,
      ← hτ p x, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, e, e,
      ← reassoc_of% hσ p x, (T.comparison_comm_iff φ p x).1 (hφ p x),
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight_assoc]
  obtain ⟨f, hf⟩ := DrinfeldCenter.exists_hom_of_throughPair (σ.hom ≫ φ ≫ τ.inv) hθ
  refine ⟨f, fun x ↦ ?_⟩
  rw [← hf]
  simp

include hσ hτ in
/-- A morphism of the centre gives a transformation of module endofunctors that commutes with the
lineators at images of pairs. -/
theorem comm_of_hom (f : Z ⟶ W) (φ : F ⟶ F')
    (hf : ∀ x, x ◁ f.f ≫ τ.hom.app x = σ.hom.app x ≫ φ.app x) (p : Cᴹᵒᵖ × C) (x : C) :
    μₗ F (J.obj p) x ≫ φ.app (J.obj p ⊙ₗ x) = J.obj p ⊴ₗ φ.app x ≫ μₗ F' (J.obj p) x := by
  rw [T.comparison_comm_iff, ← cancel_epi ((p.2 ◁ σ.hom.app x) ▷ p.1.unmop), reassoc_of% hσ p x,
    ← hf, ← DrinfeldCenter.throughPair_naturality_assoc, ← hτ p x, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight_assoc,
    ← MonoidalCategory.whiskerLeft_comp, hf]

end TwoSidedAction

end Canon
