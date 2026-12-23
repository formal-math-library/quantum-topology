/-
A twist of a braided category from an isomorphism between its tensor product and the reversed one.
-/
import Canon.TensorCat.Ribbon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# A twist from the reversed tensor product

Let `G` be a monoidal functor from a braided category `C` to `C` with the reversed tensor product.
An isomorphism `G (x ⊗ y) ≅ y ⊗ x` gives two isomorphisms `G x ≅ x`, one for `y = 𝟙` and one for the
first variable equal to `𝟙`. If the given isomorphism respects the tensor products up to the inverse
braiding of the first variables and the braiding of the second ones, then the quotient of the two
is a twist of `C`.

* `tensorμ_comp_leftUnitor`, `tensorμ_comp_rightUnitor` and their inverses: the middle-four exchange
  for unit objects.
* `Published5Lemmas.exists_isTwist`: the twist.
-/

namespace Published5Lemmas

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The middle-four exchange after the inverse right unitors of two objects. -/
theorem rightUnitor_inv_comp_tensorμ (x y : C) :
    ((ρ_ x).inv ⊗ₘ (ρ_ y).inv) ≫ tensorμ x (𝟙_ C) y (𝟙_ C) =
      (ρ_ (x ⊗ y)).inv ≫ (𝟙 (x ⊗ y) ⊗ₘ (λ_ (𝟙_ C)).inv) := by
  simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def]
  monoidal

/-- The middle-four exchange after the inverse left unitors of two objects. -/
theorem leftUnitor_inv_comp_tensorμ (x y : C) :
    ((λ_ x).inv ⊗ₘ (λ_ y).inv) ≫ tensorμ (𝟙_ C) x (𝟙_ C) y =
      (λ_ (x ⊗ y)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (x ⊗ y)) := by
  simp only [tensorμ, braiding_tensorUnit_right, tensorHom_def]
  monoidal

/-- The middle-four exchange of two objects with unit objects on their left. -/
theorem tensorμ_comp_leftUnitor {x y z : C} (w : x ⊗ y ⟶ z) :
    tensorμ (𝟙_ C) x (𝟙_ C) y ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ w) ≫ (λ_ z).hom =
      ((λ_ x).hom ⊗ₘ (λ_ y).hom) ≫ w := by
  simp only [tensorμ, braiding_tensorUnit_right, tensorHom_def]
  monoidal

/-- The middle-four exchange of two objects with unit objects on their right. -/
theorem tensorμ_comp_rightUnitor {x y z : C} (w : x ⊗ y ⟶ z) :
    tensorμ x (𝟙_ C) y (𝟙_ C) ≫ (w ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ z).hom =
      ((ρ_ x).hom ⊗ₘ (ρ_ y).hom) ≫ w := by
  simp only [tensorμ, braiding_tensorUnit_left, tensorHom_def]
  monoidal

/-- A braided category `C` has a twist if it has a functor `G` that is monoidal for the reversed
tensor product of the target and isomorphisms `G (x ⊗ y) ≅ y ⊗ x` that respect the tensor products
up to the inverse braiding of the first variables and the braiding of the second ones. -/
theorem exists_isTwist {G : C ⥤ C} (m : ∀ x y, G.obj y ⊗ G.obj x ≅ G.obj (x ⊗ y))
    (hm : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
      (G.map g ⊗ₘ G.map f) ≫ (m x' y').hom = (m x y).hom ≫ G.map (f ⊗ₘ g))
    (e : ∀ x y, G.obj (x ⊗ y) ≅ y ⊗ x)
    (he : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
      G.map (f ⊗ₘ g) ≫ (e x' y').hom = (e x y).hom ≫ (g ⊗ₘ f))
    (h : ∀ x y x' y', (m (x ⊗ y) (x' ⊗ y')).hom ≫
      G.map (@tensorμ C _ _ (reverseBraiding C) x y x' y') ≫ (e (x ⊗ x') (y ⊗ y')).hom =
        ((e x' y').hom ⊗ₘ (e x y).hom) ≫ @tensorμ C _ _ (reverseBraiding C) y' x' y x ≫
          ((β_ y' y).hom ⊗ₘ (β_ x x').inv)) :
    ∃ θ : 𝟭 C ≅ 𝟭 C, TensorCat.IsTwist θ := by
  let φ (x : C) : G.obj x ≅ x := G.mapIso (ρ_ x).symm ≪≫ e x (𝟙_ C) ≪≫ λ_ x
  let ψ (x : C) : G.obj x ≅ x := G.mapIso (λ_ x).symm ≪≫ e (𝟙_ C) x ≪≫ ρ_ x
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have hβ' : (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [← cancel_epi (β_ (𝟙_ C) (𝟙_ C)).hom, Iso.hom_inv_id, hβ, Category.comp_id]
  have hφ (x y : C) : (m x y).hom ≫ (φ (x ⊗ y)).hom =
      ((φ y).hom ⊗ₘ (φ x).hom) ≫ (β_ x y).inv := by
    have h₁ := @rightUnitor_inv_comp_tensorμ C _ _ (reverseBraiding C) x y
    have h₂ := @tensorμ_comp_leftUnitor C _ _ (reverseBraiding C) y x _ (β_ x y).inv
    have h₃ : ((β_ (𝟙_ C) (𝟙_ C)).hom ⊗ₘ (β_ x y).inv) ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (x ⊗ y)) =
        (λ_ (𝟙_ C)).hom ⊗ₘ (β_ x y).inv := by
      rw [hβ, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have h₄ := congrArg (fun f => f ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (x ⊗ y)) ≫ (λ_ (x ⊗ y)).hom)
      (h x (𝟙_ C) y (𝟙_ C))
    simp only [Category.assoc, reassoc_of% h₃] at h₄
    calc (m x y).hom ≫ (φ (x ⊗ y)).hom
        = (m x y).hom ≫ G.map ((ρ_ (x ⊗ y)).inv ≫ (𝟙 (x ⊗ y) ⊗ₘ (λ_ (𝟙_ C)).inv)) ≫
            (e (x ⊗ y) (𝟙_ C ⊗ 𝟙_ C)).hom ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (x ⊗ y)) ≫
              (λ_ (x ⊗ y)).hom := by
          rw [G.map_comp, Category.assoc, reassoc_of% he]
          simp [φ]
      _ = ((φ y).hom ⊗ₘ (φ x).hom) ≫ (β_ x y).inv := by
          rw [← h₁, G.map_comp, Category.assoc, ← reassoc_of% hm, h₄, h₂,
            tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc,
            Category.assoc]
          rfl
  have hψ (x y : C) : (m x y).hom ≫ (ψ (x ⊗ y)).hom =
      ((ψ y).hom ⊗ₘ (ψ x).hom) ≫ (β_ y x).hom := by
    have h₁ := @leftUnitor_inv_comp_tensorμ C _ _ (reverseBraiding C) x y
    have h₂ := @tensorμ_comp_rightUnitor C _ _ (reverseBraiding C) y x _ (β_ y x).hom
    have h₃ : ((β_ y x).hom ⊗ₘ (β_ (𝟙_ C) (𝟙_ C)).inv) ≫ (𝟙 (x ⊗ y) ⊗ₘ (λ_ (𝟙_ C)).hom) =
        (β_ y x).hom ⊗ₘ (λ_ (𝟙_ C)).hom := by
      rw [hβ', tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have h₄ := congrArg (fun f => f ≫ (𝟙 (x ⊗ y) ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (x ⊗ y)).hom)
      (h (𝟙_ C) x (𝟙_ C) y)
    simp only [Category.assoc, reassoc_of% h₃] at h₄
    calc (m x y).hom ≫ (ψ (x ⊗ y)).hom
        = (m x y).hom ≫ G.map ((λ_ (x ⊗ y)).inv ≫ ((λ_ (𝟙_ C)).inv ⊗ₘ 𝟙 (x ⊗ y))) ≫
            (e (𝟙_ C ⊗ 𝟙_ C) (x ⊗ y)).hom ≫ (𝟙 (x ⊗ y) ⊗ₘ (λ_ (𝟙_ C)).hom) ≫
              (ρ_ (x ⊗ y)).hom := by
          rw [G.map_comp, Category.assoc, reassoc_of% he]
          simp [ψ]
      _ = ((ψ y).hom ⊗ₘ (ψ x).hom) ≫ (β_ y x).hom := by
          rw [← h₁, G.map_comp, Category.assoc, ← reassoc_of% hm, h₄, h₂,
            tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc,
            Category.assoc]
          rfl
  have nφ {x y : C} (f : x ⟶ y) : G.map f ≫ (φ y).hom = (φ x).hom ≫ f := by
    have h₁ : f ≫ (ρ_ y).inv = (ρ_ x).inv ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) := by simp
    have h₂ : (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ y).hom = (λ_ x).hom ≫ f := by simp
    simp only [φ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← G.map_comp_assoc, h₁, G.map_comp_assoc, reassoc_of% he, h₂]
  have nψ {x y : C} (f : x ⟶ y) : G.map f ≫ (ψ y).hom = (ψ x).hom ≫ f := by
    have h₁ : f ≫ (λ_ y).inv = (λ_ x).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ f) := by simp
    have h₂ : (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ y).hom = (ρ_ x).hom ≫ f := by simp
    simp only [ψ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [← G.map_comp_assoc, h₁, G.map_comp_assoc, reassoc_of% he, h₂]
  refine ⟨NatIso.ofComponents (fun x => (φ x).symm ≪≫ ψ x) (fun {x y} f => ?_), fun x y => ?_⟩
  · change f ≫ (φ y).inv ≫ (ψ y).hom = ((φ x).inv ≫ (ψ x).hom) ≫ f
    rw [Category.assoc, ← nψ, Iso.eq_inv_comp, ← reassoc_of% nφ, Iso.hom_inv_id_assoc]
  · change (φ (x ⊗ y)).inv ≫ (ψ (x ⊗ y)).hom = (β_ x y).hom ≫ (β_ y x).hom ≫
      (((φ x).inv ≫ (ψ x).hom) ⊗ₘ ((φ y).inv ≫ (ψ y).hom))
    rw [Iso.inv_comp_eq, ← cancel_epi (m x y).hom, hψ, ← Category.assoc (m x y).hom, hφ,
      ← braiding_naturality]
    simp

end Published5Lemmas
