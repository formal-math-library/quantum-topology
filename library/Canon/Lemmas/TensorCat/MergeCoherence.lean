import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Coherence of merging and of moving a unit factor

In a monoidal category, a product `P ⊗ (Q ⊗ T)` is carried to `U ⊗ T` by an isomorphism
`P ⊗ Q ≅ U` and the associativity constraint, and a product `P ⊗ (Q ⊗ 𝟙)` is carried to
`(P ⊗ 𝟙) ⊗ Q` by the unit and associativity constraints.  This file proves that the
endomorphisms carried along these isomorphisms are compatible with each other: the identities
that make the terms of the differential of the Davydov-Yetter complex cancel in pairs, in the
degrees up to three.

## Main definitions

* `TensorCat.mergeLeftIso e T`: the isomorphism `P ⊗ (Q ⊗ T) ≅ U ⊗ T` of `e : P ⊗ Q ≅ U`.
* `TensorCat.unitSwapIso P Q`: the isomorphism `P ⊗ (Q ⊗ 𝟙) ≅ (P ⊗ 𝟙) ⊗ Q`.
* `TensorCat.leftUnitAct a A`: the action of an endomorphism `a` of the unit object on the
  left of `A`, as an endomorphism of `A ⊗ 𝟙`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- The isomorphism `P ⊗ (Q ⊗ T) ≅ U ⊗ T` given by an isomorphism `e : P ⊗ Q ≅ U`: the
associativity constraint followed by `e` tensored with `T`. -/
def mergeLeftIso {P Q U : D} (e : P ⊗ Q ≅ U) (T : D) : P ⊗ (Q ⊗ T) ≅ U ⊗ T :=
  (α_ P Q T).symm ≪≫ whiskerRightIso e T

/-- The isomorphism `P ⊗ (Q ⊗ 𝟙) ≅ (P ⊗ 𝟙) ⊗ Q` that moves the unit factor in front of `Q`,
by the unit and associativity constraints. -/
def unitSwapIso (P Q : D) : P ⊗ (Q ⊗ 𝟙_ D) ≅ (P ⊗ 𝟙_ D) ⊗ Q :=
  whiskerLeftIso P (ρ_ Q ≪≫ (λ_ Q).symm) ≪≫ (α_ P (𝟙_ D) Q).symm

/-- The isomorphism `P ⊗ (Q ⊗ (R ⊗ 𝟙)) ≅ (P ⊗ (Q ⊗ 𝟙)) ⊗ R` that moves the unit factor in
front of `R`. -/
def unitSwapIso₂ (P Q R : D) : P ⊗ (Q ⊗ (R ⊗ 𝟙_ D)) ≅ (P ⊗ (Q ⊗ 𝟙_ D)) ⊗ R :=
  whiskerLeftIso P (unitSwapIso Q R) ≪≫ (α_ P (Q ⊗ 𝟙_ D) R).symm

/-- The left action of an endomorphism `a` of the unit object on `A ⊗ 𝟙`: the morphism
`a ▷ A`, carried along the unit constraints. -/
def leftUnitAct (a : 𝟙_ D ⟶ 𝟙_ D) (A : D) : A ⊗ 𝟙_ D ⟶ A ⊗ 𝟙_ D :=
  ((ρ_ A).hom ≫ (λ_ A).inv) ≫ a ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv

/-- The left action of an endomorphism of the unit object is natural. -/
theorem leftUnitAct_naturality {A B : D} (u : A ⟶ B) (a : 𝟙_ D ⟶ 𝟙_ D) :
    leftUnitAct a A ≫ u ▷ 𝟙_ D = u ▷ 𝟙_ D ≫ leftUnitAct a B := by
  calc leftUnitAct a A ≫ u ▷ 𝟙_ D
      = (ρ_ A).hom ≫ (λ_ A).inv ≫ (a ▷ A ≫ 𝟙_ D ◁ u) ≫ (λ_ B).hom ≫ (ρ_ B).inv := by
        simp [leftUnitAct]
    _ = (ρ_ A).hom ≫ (λ_ A).inv ≫ (𝟙_ D ◁ u ≫ a ▷ B) ≫ (λ_ B).hom ≫ (ρ_ B).inv := by
        rw [whisker_exchange]
    _ = u ▷ 𝟙_ D ≫ leftUnitAct a B := by
        simp [leftUnitAct]

/-- An endomorphism `y` of `T`, tensored on the left with `U` and carried to `P ⊗ (Q ⊗ T)`
along an isomorphism `P ⊗ Q ≅ U`, is `y` tensored on the left with `P` and `Q`. -/
theorem whiskerLeft_whiskerLeft_eq_mergeLeftIso {P Q U : D} (e : P ⊗ Q ≅ U) {T : D}
    (y : T ⟶ T) :
    P ◁ Q ◁ y = (mergeLeftIso e T).hom ≫ U ◁ y ≫ (mergeLeftIso e T).inv := by
  have h : e.hom ▷ T ≫ U ◁ y ≫ e.inv ▷ T = (P ⊗ Q) ◁ y := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, e.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  simp only [mergeLeftIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [reassoc_of% h]
  monoidal

/-- Tensoring on the left with `P` commutes with moving the unit factor: an endomorphism `x`
of `Q ⊗ 𝟙`, tensored on the right with `R`, carried to `Q ⊗ (R ⊗ 𝟙)` and then tensored on the
left with `P`, is `P ◁ x` tensored on the right with `R` and carried to `P ⊗ (Q ⊗ (R ⊗ 𝟙))`. -/
theorem whiskerLeft_unitSwapIso (P Q R : D) (x : Q ⊗ 𝟙_ D ⟶ Q ⊗ 𝟙_ D) :
    P ◁ ((unitSwapIso Q R).hom ≫ x ▷ R ≫ (unitSwapIso Q R).inv) =
      (unitSwapIso₂ P Q R).hom ≫ (P ◁ x) ▷ R ≫ (unitSwapIso₂ P Q R).inv := by
  simp only [unitSwapIso, unitSwapIso₂, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- Merging the first two factors commutes with moving the unit factor in front of the
third. -/
theorem mergeLeftIso_unitSwapIso {P Q U : D} (e : P ⊗ Q ≅ U) (R : D)
    (x : U ⊗ 𝟙_ D ⟶ U ⊗ 𝟙_ D) :
    (mergeLeftIso e (R ⊗ 𝟙_ D)).hom ≫ ((unitSwapIso U R).hom ≫ x ▷ R ≫ (unitSwapIso U R).inv) ≫
        (mergeLeftIso e (R ⊗ 𝟙_ D)).inv =
      (unitSwapIso₂ P Q R).hom ≫
        ((mergeLeftIso e (𝟙_ D)).hom ≫ x ≫ (mergeLeftIso e (𝟙_ D)).inv) ▷ R ≫
          (unitSwapIso₂ P Q R).inv := by
  simp only [unitSwapIso, unitSwapIso₂, mergeLeftIso, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  monoidal

/-- Merging the last two factors, behind `P`, commutes with moving the unit factor: an
endomorphism `x` of `P ⊗ 𝟙` tensored on the right with `W ≅ Q ⊗ R` is `x` tensored on the
right with `Q` and then with `R`. -/
theorem whiskerLeft_mergeLeftIso_unitSwapIso (P : D) {Q R W : D} (e : Q ⊗ R ≅ W)
    (x : P ⊗ 𝟙_ D ⟶ P ⊗ 𝟙_ D) :
    P ◁ (mergeLeftIso e (𝟙_ D)).hom ≫ ((unitSwapIso P W).hom ≫ x ▷ W ≫ (unitSwapIso P W).inv) ≫
        P ◁ (mergeLeftIso e (𝟙_ D)).inv =
      (unitSwapIso₂ P Q R).hom ≫
        ((unitSwapIso P Q).hom ≫ x ▷ Q ≫ (unitSwapIso P Q).inv) ▷ R ≫
          (unitSwapIso₂ P Q R).inv := by
  have h : (P ⊗ 𝟙_ D) ◁ e.hom ≫ x ▷ W ≫ (P ⊗ 𝟙_ D) ◁ e.inv = x ▷ (Q ⊗ R) := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h1 : P ◁ (e.hom ▷ 𝟙_ D) ≫ (unitSwapIso P W).hom =
      (unitSwapIso P (Q ⊗ R)).hom ≫ (P ⊗ 𝟙_ D) ◁ e.hom := by
    simp only [unitSwapIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    monoidal
  have h2 : (unitSwapIso P W).inv ≫ P ◁ (e.inv ▷ 𝟙_ D) =
      (P ⊗ 𝟙_ D) ◁ e.inv ≫ (unitSwapIso P (Q ⊗ R)).inv := by
    simp only [unitSwapIso, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
    monoidal
  have key : P ◁ (mergeLeftIso e (𝟙_ D)).hom ≫
      ((unitSwapIso P W).hom ≫ x ▷ W ≫ (unitSwapIso P W).inv) ≫
        P ◁ (mergeLeftIso e (𝟙_ D)).inv =
      P ◁ (α_ Q R (𝟙_ D)).inv ≫ (unitSwapIso P (Q ⊗ R)).hom ≫ x ▷ (Q ⊗ R) ≫
        (unitSwapIso P (Q ⊗ R)).inv ≫ P ◁ (α_ Q R (𝟙_ D)).hom := by
    simp only [mergeLeftIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, ← h]
    simp only [Category.assoc]
  rw [key]
  simp only [unitSwapIso, unitSwapIso₂, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- Merging the first two of three factors and then the result with the third, or the last two
and then the first with the result, carries the same endomorphisms, where the two ways are
related as the tensor structure of a monoidal functor is related to the associativity
constraints: if `e₁ ▷ R ≫ e₂ ≫ w = α ≫ P ◁ e₃ ≫ e₄` and the endomorphisms `x` and `x'` are
intertwined by `w ▷ 𝟙`. -/
theorem mergeLeftIso_mergeLeftIso {P Q R U V V' W : D} (e₁ : P ⊗ Q ≅ U) (e₂ : U ⊗ R ≅ V)
    (e₃ : Q ⊗ R ≅ W) (e₄ : P ⊗ W ≅ V') (w : V ≅ V')
    (H : e₁.hom ▷ R ≫ e₂.hom ≫ w.hom = (α_ P Q R).hom ≫ P ◁ e₃.hom ≫ e₄.hom)
    (x : V ⊗ 𝟙_ D ⟶ V ⊗ 𝟙_ D) (x' : V' ⊗ 𝟙_ D ⟶ V' ⊗ 𝟙_ D)
    (hx : x ≫ w.hom ▷ 𝟙_ D = w.hom ▷ 𝟙_ D ≫ x') :
    (mergeLeftIso e₁ (R ⊗ 𝟙_ D)).hom ≫
        ((mergeLeftIso e₂ (𝟙_ D)).hom ≫ x ≫ (mergeLeftIso e₂ (𝟙_ D)).inv) ≫
          (mergeLeftIso e₁ (R ⊗ 𝟙_ D)).inv =
      P ◁ (mergeLeftIso e₃ (𝟙_ D)).hom ≫
        ((mergeLeftIso e₄ (𝟙_ D)).hom ≫ x' ≫ (mergeLeftIso e₄ (𝟙_ D)).inv) ≫
          P ◁ (mergeLeftIso e₃ (𝟙_ D)).inv := by
  have hx' : x = w.hom ▷ 𝟙_ D ≫ x' ≫ w.inv ▷ 𝟙_ D := by
    rw [← reassoc_of% hx, ← comp_whiskerRight, w.hom_inv_id, id_whiskerRight, Category.comp_id]
  have hiso : (mergeLeftIso e₁ (R ⊗ 𝟙_ D) ≪≫ mergeLeftIso e₂ (𝟙_ D)) ≪≫
      whiskerRightIso w (𝟙_ D) =
      whiskerLeftIso P (mergeLeftIso e₃ (𝟙_ D)) ≪≫ mergeLeftIso e₄ (𝟙_ D) := by
    ext
    simp only [mergeLeftIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    calc (((α_ P Q (R ⊗ 𝟙_ D)).inv ≫ e₁.hom ▷ (R ⊗ 𝟙_ D)) ≫
          (α_ U R (𝟙_ D)).inv ≫ e₂.hom ▷ 𝟙_ D) ≫ w.hom ▷ 𝟙_ D
        = ((α_ P Q (R ⊗ 𝟙_ D)).inv ≫ (α_ (P ⊗ Q) R (𝟙_ D)).inv) ≫
            (e₁.hom ▷ R ≫ e₂.hom ≫ w.hom) ▷ 𝟙_ D := by
          monoidal
      _ = ((α_ P Q (R ⊗ 𝟙_ D)).inv ≫ (α_ (P ⊗ Q) R (𝟙_ D)).inv) ≫
            ((α_ P Q R).hom ≫ P ◁ e₃.hom ≫ e₄.hom) ▷ 𝟙_ D := by
          rw [H]
      _ = P ◁ ((α_ Q R (𝟙_ D)).inv ≫ e₃.hom ▷ 𝟙_ D) ≫ (α_ P W (𝟙_ D)).inv ≫ e₄.hom ▷ 𝟙_ D := by
          monoidal
  have h1 := congrArg Iso.hom hiso
  have h2 := congrArg Iso.inv hiso
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc] at h1 h2
  rw [hx']
  simp only [Category.assoc]
  rw [reassoc_of% h1, h2]

/-- An endomorphism tensored on the left with an object commutes with a tensor product of
morphisms, where it commutes with the second of them. -/
theorem whiskerLeft_comp_tensorHom_comm {P P' A A' : D} (u : P ⟶ P') (t : A ⟶ A')
    (x : A ⟶ A) (x' : A' ⟶ A') (h : x ≫ t = t ≫ x') :
    P ◁ x ≫ (u ⊗ₘ t) = (u ⊗ₘ t) ≫ P' ◁ x' := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.id_comp, Category.comp_id]

/-- Merging is natural: where isomorphisms `e : P ⊗ Q ≅ U` and `e' : P' ⊗ Q' ≅ U'` are
intertwined by `u ⊗ v` and `w`, the tensor product `u ⊗ (v ⊗ 𝟙)` is carried to `w ⊗ 𝟙`. -/
theorem tensorHom_comp_mergeLeftIso_hom {P Q U P' Q' U' : D} (e : P ⊗ Q ≅ U)
    (e' : P' ⊗ Q' ≅ U') (u : P ⟶ P') (v : Q ⟶ Q') (w : U ⟶ U')
    (H : (u ⊗ₘ v) ≫ e'.hom = e.hom ≫ w) :
    (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) ≫ (mergeLeftIso e' (𝟙_ D)).hom =
      (mergeLeftIso e (𝟙_ D)).hom ≫ w ▷ 𝟙_ D := by
  simp only [mergeLeftIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [← comp_whiskerRight, ← H, comp_whiskerRight, ← tensorHom_id (u ⊗ₘ v),
    associator_inv_naturality_assoc]

/-- An endomorphism carried along merging commutes with the tensor product `u ⊗ (v ⊗ 𝟙)`,
where the endomorphisms `x` and `x'` are intertwined by `w ⊗ 𝟙`. -/
theorem mergeLeftIso_comm {P Q U P' Q' U' : D} (e : P ⊗ Q ≅ U) (e' : P' ⊗ Q' ≅ U')
    (u : P ⟶ P') (v : Q ⟶ Q') (w : U ⟶ U') (H : (u ⊗ₘ v) ≫ e'.hom = e.hom ≫ w)
    (x : U ⊗ 𝟙_ D ⟶ U ⊗ 𝟙_ D) (x' : U' ⊗ 𝟙_ D ⟶ U' ⊗ 𝟙_ D)
    (h : x ≫ w ▷ 𝟙_ D = w ▷ 𝟙_ D ≫ x') :
    ((mergeLeftIso e (𝟙_ D)).hom ≫ x ≫ (mergeLeftIso e (𝟙_ D)).inv) ≫
        (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) =
      (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) ≫
        (mergeLeftIso e' (𝟙_ D)).hom ≫ x' ≫ (mergeLeftIso e' (𝟙_ D)).inv := by
  have h1 := tensorHom_comp_mergeLeftIso_hom e e' u v w H
  have h2 : (mergeLeftIso e (𝟙_ D)).inv ≫ (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) =
      w ▷ 𝟙_ D ≫ (mergeLeftIso e' (𝟙_ D)).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h1, Iso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc]
  rw [h2, reassoc_of% h, reassoc_of% h1]

/-- Moving the unit factor is natural. -/
theorem tensorHom_comp_unitSwapIso_hom {P Q P' Q' : D} (u : P ⟶ P') (v : Q ⟶ Q') :
    (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) ≫ (unitSwapIso P' Q').hom =
      (unitSwapIso P Q).hom ≫ (u ▷ 𝟙_ D ⊗ₘ v) := by
  simp only [unitSwapIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
  monoidal

/-- An endomorphism of `P ⊗ 𝟙`, tensored on the right with `Q` and carried to `P ⊗ (Q ⊗ 𝟙)`,
commutes with the tensor product `u ⊗ (v ⊗ 𝟙)`, where the endomorphisms `x` and `x'` are
intertwined by `u ⊗ 𝟙`. -/
theorem unitSwapIso_comm {P Q P' Q' : D} (u : P ⟶ P') (v : Q ⟶ Q')
    (x : P ⊗ 𝟙_ D ⟶ P ⊗ 𝟙_ D) (x' : P' ⊗ 𝟙_ D ⟶ P' ⊗ 𝟙_ D)
    (h : x ≫ u ▷ 𝟙_ D = u ▷ 𝟙_ D ≫ x') :
    ((unitSwapIso P Q).hom ≫ x ▷ Q ≫ (unitSwapIso P Q).inv) ≫ (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) =
      (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) ≫
        (unitSwapIso P' Q').hom ≫ x' ▷ Q' ≫ (unitSwapIso P' Q').inv := by
  have h1 := tensorHom_comp_unitSwapIso_hom u v
  have h2 : (unitSwapIso P Q).inv ≫ (u ⊗ₘ (v ⊗ₘ 𝟙 (𝟙_ D))) =
      (u ▷ 𝟙_ D ⊗ₘ v) ≫ (unitSwapIso P' Q').inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h1, Iso.hom_inv_id, Category.comp_id]
  have h3 : x ▷ Q ≫ (u ▷ 𝟙_ D ⊗ₘ v) = (u ▷ 𝟙_ D ⊗ₘ v) ≫ x' ▷ Q' := by
    rw [← tensorHom_id x Q, ← tensorHom_id x' Q', tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, h, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]
  rw [h2, reassoc_of% h3, reassoc_of% h1]

/-- The right action of an endomorphism of the unit object on `P`, tensored on the right with
`Q` and carried to `P ⊗ (Q ⊗ 𝟙)`, is its left action on `Q` behind `P`: in both the
endomorphism acts between `P` and `Q`. -/
theorem unitSwapIso_whiskerLeft (P Q : D) (a : 𝟙_ D ⟶ 𝟙_ D) :
    (unitSwapIso P Q).hom ≫ (P ◁ a) ▷ Q ≫ (unitSwapIso P Q).inv = P ◁ leftUnitAct a Q := by
  simp only [unitSwapIso, leftUnitAct, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

/-- The left action of an endomorphism of the unit object on `U ⊗ 𝟙`, carried to
`P ⊗ (Q ⊗ 𝟙)` along an isomorphism `P ⊗ Q ≅ U`, is its left action on `P`, tensored on the
right with `Q`. -/
theorem mergeLeftIso_leftUnitAct {P Q U : D} (e : P ⊗ Q ≅ U) (a : 𝟙_ D ⟶ 𝟙_ D) :
    (mergeLeftIso e (𝟙_ D)).hom ≫ leftUnitAct a U ≫ (mergeLeftIso e (𝟙_ D)).inv =
      (unitSwapIso P Q).hom ≫ leftUnitAct a P ▷ Q ≫ (unitSwapIso P Q).inv := by
  have h : e.hom ▷ 𝟙_ D ≫ leftUnitAct a U ≫ e.inv ▷ 𝟙_ D = leftUnitAct a (P ⊗ Q) := by
    rw [← Category.assoc, ← leftUnitAct_naturality, Category.assoc, ← comp_whiskerRight,
      e.hom_inv_id, id_whiskerRight, Category.comp_id]
  simp only [mergeLeftIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [reassoc_of% h]
  simp only [unitSwapIso, leftUnitAct, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  monoidal

end TensorCat
