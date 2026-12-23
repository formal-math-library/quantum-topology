/-
Functors between module categories that respect the actions up to twists.
-/
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Functors that respect an action up to twists

A monoidal category acts on `E` and on `M`, and `Φ : E ⥤ M` comes with isomorphisms of
`Φ (X ⊙ x)` with `Φ X ⊙ x`, natural in both variables.  Suppose that their compatibility with the
associativity is known only at one object `O`, and there only up to an endomorphism of the first
factor and an automorphism of the second.  If the objects `O ⊙ w` cover every object, then the
isomorphisms can be changed so that `Φ` becomes a functor of module categories.

* `Supplements.oplaxRightLinearOfCovers`: without twists.
* `Supplements.exists_oplaxRightLinear_of_twisted`: with twists.
* `Supplements.map_loop_comp_δᵣ`: automorphisms of the actions are respected if they are at `O`.
-/

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

namespace Supplements

variable {A E M : Type*} [Category* A] [MonoidalCategory A] [Category* E] [Category* M]
  [MonoidalRightAction A E] [MonoidalRightAction A M] {Φ : E ⥤ M} {O : E} {N : M}

/-- Isomorphisms of `Φ (O ⊙ x)` with `N ⊙ x` also compare two labels acting one after another. -/
def twice (κ : ∀ x : A, Φ.obj (O ⊙ᵣ x) ≅ N ⊙ᵣ x) (x y : A) :
    Φ.obj ((O ⊙ᵣ x) ⊙ᵣ y) ≅ (N ⊙ᵣ x) ⊙ᵣ y :=
  Φ.mapIso (αᵣ O x y).symm ≪≫ κ (x ⊗ y) ≪≫ αᵣ N x y

variable {χ : ∀ (X : E) (x : A), Φ.obj (X ⊙ᵣ x) ≅ Φ.obj X ⊙ᵣ x}
  (hχ : ∀ {X Y : E} (f : X ⟶ Y) (x : A),
    Φ.map (f ⊵ᵣ x) ≫ (χ Y x).hom = (χ X x).hom ≫ Φ.map f ⊵ᵣ x)
  (hχ' : ∀ (X : E) {x y : A} (f : x ⟶ y),
    Φ.map (X ⊴ᵣ f) ≫ (χ X y).hom = (χ X x).hom ≫ Φ.obj X ⊴ᵣ f)
  {κ : ∀ x : A, Φ.obj (O ⊙ᵣ x) ≅ N ⊙ᵣ x}
  (hκ : ∀ {x y : A} (f : x ⟶ y), Φ.map (O ⊴ᵣ f) ≫ (κ y).hom = (κ x).hom ≫ N ⊴ᵣ f)

include hκ in
/-- Three labels acting one after another are compared in one way only. -/
theorem twice_tensor (w x y : A) :
    (twice κ w (x ⊗ y)).hom ≫ (αᵣ (N ⊙ᵣ w) x y).hom =
      Φ.map ((αᵣ (O ⊙ᵣ w) x y).hom ≫ (αᵣ O w x).inv ⊵ᵣ y) ≫ (twice κ (w ⊗ x) y).hom ≫
        (αᵣ N w x).hom ⊵ᵣ y := by
  have h : (αᵣ (O ⊙ᵣ w) x y).hom ≫ (αᵣ O w x).inv ⊵ᵣ y ≫ (αᵣ O (w ⊗ x) y).inv ≫
      O ⊴ᵣ (α_ w x y).hom = (αᵣ O w (x ⊗ y)).inv := by
    simp [← cancel_mono (αᵣ O w (x ⊗ y)).hom, ← cancel_mono (αᵣ (O ⊙ᵣ w) x y).hom]
  simp only [twice, Iso.trans_hom, Category.assoc, ← actionHom_associator, ← reassoc_of% hκ,
    Functor.mapIso_hom, Iso.symm_hom, ← Φ.map_comp_assoc, h]

include hκ in
/-- Acting by the unit after another label is compared by the unit. -/
theorem twice_unit (w : A) :
    (twice κ w (𝟙_ A)).hom ≫ (ρᵣ (N ⊙ᵣ w)).hom = Φ.map (ρᵣ (O ⊙ᵣ w)).hom ≫ (κ w).hom := by
  simp only [twice, Iso.trans_hom, Category.assoc, ← actionHom_rightUnitor, ← hκ,
    Functor.mapIso_hom, Iso.symm_hom, ← Φ.map_comp_assoc]
  simp

variable [Φ.PreservesEpimorphisms] [∀ x : A, (actionRight E x).PreservesEpimorphisms]
  (hO : ∀ X : E, ∃ (w : A) (p : O ⊙ᵣ w ⟶ X), Epi p)

/-- A functor that respects the action at `O` is a functor of module categories, if the objects
`O ⊙ w` cover every object. -/
@[instance_reducible]
def oplaxRightLinearOfCovers
    (h : ∀ x y : A, (χ (O ⊙ᵣ x) y).hom ≫ (κ x).hom ⊵ᵣ y = (twice κ x y).hom) :
    Φ.OplaxRightLinear A where
  δᵣ X x := (χ X x).hom
  δᵣ_naturality_right X _ _ f := hχ' X f
  δᵣ_naturality_left f x := hχ f x
  δᵣ_associativity X x y := by
    obtain ⟨w, p, _⟩ := hO X
    have : Epi (p ⊵ᵣ (x ⊗ y)) := inferInstanceAs (Epi ((actionRight E (x ⊗ y)).map p))
    have hM := actionAssocIso_hom_naturality (κ w).hom (𝟙 x) (𝟙 y)
    have hp := actionAssocIso_hom_naturality p (𝟙 x) (𝟙 y)
    have hΦ := actionAssocIso_hom_naturality (Φ.map p) (𝟙 x) (𝟙 y)
    simp only [id_tensorHom_id, actionHom_id] at hM hp hΦ
    have hw : (χ (O ⊙ᵣ w) (x ⊗ y)).hom ≫ (αᵣ _ x y).hom =
        Φ.map (αᵣ _ x y).hom ≫ (χ _ y).hom ≫ (χ (O ⊙ᵣ w) x).hom ⊵ᵣ y := by
      rw [← cancel_mono (((κ w).hom ⊵ᵣ x) ⊵ᵣ y)]
      simp only [Category.assoc, ← comp_actionHomLeft, h, ← hM]
      rw [reassoc_of% h, twice_tensor hκ, Φ.map_comp_assoc, ← h, Category.assoc,
        reassoc_of% hχ]
      simp [twice]
    rw [← cancel_epi (Φ.map (p ⊵ᵣ (x ⊗ y))), reassoc_of% hχ, hΦ, reassoc_of% hw,
      ← Φ.map_comp_assoc, hp, Φ.map_comp_assoc, reassoc_of% hχ, ← comp_actionHomLeft,
      ← comp_actionHomLeft, hχ]
  δᵣ_unitality_inv X := by
    obtain ⟨w, p, _⟩ := hO X
    have hw : (ρᵣ _).inv = Φ.map (ρᵣ _).inv ≫ (χ (O ⊙ᵣ w) (𝟙_ A)).hom := by
      rw [← cancel_mono ((κ w).hom ⊵ᵣ 𝟙_ A), Category.assoc, h,
        ← cancel_mono (ρᵣ (N ⊙ᵣ w)).hom, Category.assoc, Category.assoc, twice_unit hκ]
      simp
    rw [← cancel_epi (Φ.map p), ← actionUnitIso_inv_naturality, hw, Category.assoc, ← hχ,
      ← Φ.map_comp_assoc, actionUnitIso_inv_naturality, Φ.map_comp_assoc]

include hχ hχ' hκ hO in
/-- A functor that respects the action at `O` up to twists can be made a functor of module
categories, if the objects `O ⊙ w` cover every object. -/
theorem exists_oplaxRightLinear_of_twisted {R : ∀ x : A, x ≅ x}
    (hR : ∀ {x y : A} (f : x ⟶ y), f ≫ (R y).inv = (R x).inv ≫ f) {P : ∀ x : A, N ⊙ᵣ x ⟶ N ⊙ᵣ x}
    (h : ∀ x y : A, (χ (O ⊙ᵣ x) y).hom ≫ (κ x).hom ⊵ᵣ y =
      (twice κ x y).hom ≫ P x ⊵ᵣ y ≫ (N ⊙ᵣ x) ⊴ᵣ (R y).hom) :
    ∃ _ : Φ.OplaxRightLinear A, (∀ (X : E) (x : A), IsIso (δᵣ Φ X x)) ∧
      ∀ x y : A, δᵣ Φ (O ⊙ᵣ x) y ≫ (κ x).hom ⊵ᵣ y = (twice κ x y).hom := by
  let u (X : E) : Φ.obj X ≅ Φ.obj X :=
    Φ.mapIso (ρᵣ X).symm ≪≫ χ X (𝟙_ A) ≪≫ asIso (Φ.obj X ⊴ᵣ (R (𝟙_ A)).inv) ≪≫ ρᵣ (Φ.obj X)
  have hu {X Y : E} (f : X ⟶ Y) : Φ.map f ≫ (u Y).inv = (u X).inv ≫ Φ.map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    simp only [u, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      actionUnitIso_hom_naturality, action_exchange_assoc, ← reassoc_of% hχ f (𝟙_ A),
      ← Φ.map_comp_assoc, actionUnitIso_inv_naturality]
  have hP (x : A) : (u _).hom ≫ (κ x).hom = (κ x).hom ≫ P x := by
    simp only [u, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, Category.assoc,
      actionUnitIso_hom_naturality, action_exchange_assoc, reassoc_of% h]
    rw [actionHomRight_hom_inv_assoc, ← actionUnitIso_hom_naturality,
      reassoc_of% twice_unit hκ, Iso.map_inv_hom_id_assoc]
  have (x : A) : IsIso (P x) := by
    rw [← (κ x).inv_hom_id_assoc (P x), ← hP]
    infer_instance
  have hκP (x y : A) : (u _).inv ⊵ᵣ y ≫ (κ x).hom ⊵ᵣ y ≫ P x ⊵ᵣ y = (κ x).hom ⊵ᵣ y := by
    rw [← comp_actionHomLeft, ← hP, ← comp_actionHomLeft, Iso.inv_hom_id_assoc]
  have h' (x y : A) : ((χ (O ⊙ᵣ x) y).hom ≫ ((u _).inv ⊙ᵣₘ (R y).inv)) ≫ (κ x).hom ⊵ᵣ y =
      (twice κ x y).hom := by
    rw [← cancel_mono (P x ⊵ᵣ y), actionHom_def']
    simp only [Category.assoc]
    rw [hκP, action_exchange, reassoc_of% h, actionHomRight_hom_inv, Category.comp_id]
  refine ⟨oplaxRightLinearOfCovers (χ := fun X x => χ X x ≪≫ asIso ((u X).inv ⊙ᵣₘ (R x).inv))
    (fun f x => ?_) (fun X x y f => ?_) hκ hO h', fun X x => Iso.isIso_hom _, h'⟩
  · dsimp only [Iso.trans_hom, asIso_hom]
    rw [reassoc_of% hχ, Category.assoc, ← actionHom_id, ← actionHom_comp, ← actionHom_comp, hu,
      Category.id_comp, Category.comp_id]
  · dsimp only [Iso.trans_hom, asIso_hom]
    rw [reassoc_of% hχ', Category.assoc, ← id_actionHom, ← actionHom_comp, ← actionHom_comp, hR,
      Category.id_comp, Category.comp_id]

include hO in
/-- A functor of module categories respects natural endomorphisms of the two actions if it does at
`O`, and the objects `O ⊙ w` cover every object. -/
theorem map_loop_comp_δᵣ [Φ.OplaxRightLinear A]
    (h : ∀ x y : A, δᵣ Φ (O ⊙ᵣ x) y ≫ (κ x).hom ⊵ᵣ y = (twice κ x y).hom)
    {L : ∀ (X : E) (x : A), X ⊙ᵣ x ⟶ X ⊙ᵣ x}
    (hL : ∀ {X Y : E} (f : X ⟶ Y) (x : A), f ⊵ᵣ x ≫ L Y x = L X x ≫ f ⊵ᵣ x)
    {Γ : ∀ (m : M) (x : A), m ⊙ᵣ x ⟶ m ⊙ᵣ x}
    (hΓ : ∀ {m n : M} (f : m ⟶ n) (x : A), f ⊵ᵣ x ≫ Γ n x = Γ m x ≫ f ⊵ᵣ x)
    (hl : ∀ x y : A, Φ.map (L (O ⊙ᵣ x) y) ≫ (twice κ x y).hom =
      (twice κ x y).hom ≫ Γ (N ⊙ᵣ x) y) (X : E) (x : A) :
    Φ.map (L X x) ≫ δᵣ Φ X x = δᵣ Φ X x ≫ Γ (Φ.obj X) x := by
  obtain ⟨w, p, _⟩ := hO X
  have : Epi (p ⊵ᵣ x) := inferInstanceAs (Epi ((actionRight E x).map p))
  have hw : Φ.map (L (O ⊙ᵣ w) x) ≫ δᵣ Φ (O ⊙ᵣ w) x = δᵣ Φ (O ⊙ᵣ w) x ≫ Γ _ x := by
    rw [← cancel_mono ((κ w).hom ⊵ᵣ x), Category.assoc, Category.assoc, h, ← hΓ, hl,
      reassoc_of% h]
  rw [← cancel_epi (Φ.map (p ⊵ᵣ x)), ← Φ.map_comp_assoc, hL, Φ.map_comp_assoc,
    δᵣ_naturality_left, reassoc_of% hw, ← hΓ, δᵣ_naturality_left_assoc]

end Supplements
