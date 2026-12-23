/-
The units of the adjunctions between acting by an object of a monoidal category and acting
by a dual of it, on a module category and on a bimodule category.
-/
import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.TensorCat.ActionCounit

/-!
# Acting by an object and by its dual: the units

Let a monoidal category `B` act on the right on a category `M` and let `b'` be a left dual
of `b` in `B` (an exact pairing of `b'` and `b`, with coevaluation `𝟙 ⟶ b' ⊗ b`). Acting on
the right by `b'` is left adjoint to acting on the right by `b`
(`TensorCat.actionRightAdjunction`), with unit `x ⟶ (x ⊙ᵣ b') ⊙ᵣ b`. For a left action of
`A` on `M` and a left dual `a'` of `a`, acting by `a` is left adjoint to acting by `a'`
(`TensorCat.actionLeftAdjunction`), with unit `y ⟶ a' ⊙ₗ a ⊙ₗ y`. The counits are in
`Canon.Lemmas.TensorCat.ActionCounit`.

* `TensorCat.actionRightUnit b b' x`, `TensorCat.actionLeftUnit a a' y`: the two units, with
  their formulas in terms of the coevaluation (`actionRightUnit_eq`, `actionLeftUnit_eq`).
* `TensorCat.actionRightCoev b b' x c : x ⊙ᵣ c ⟶ (x ⊙ᵣ b') ⊙ᵣ (b ⊗ c)`: the unit at `x`
  acted on by `c`; it is `x` acted on by the coevaluation tensored with `c`
  (`actionRightCoev_eq`).
* The units are natural (`_naturality`), compatible with a morphism and its mate (`_mate`),
  with the tensor product of exact pairings (`_tensor`) and with the exact pairing of the
  unit object with itself (`_unit`).
* In a bimodule category the unit for the right action commutes with the left action, up to
  the middle associators (`actionRightUnit_actionObj`, `actionRightCoev_actionObj`).
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace CategoryTheory.MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]

/-- The inverse of an associator of `C` acting on the right on `d`, in terms of the
associators of the action. -/
theorem MonoidalRightAction.actionHomRight_associator_inv [MonoidalRightAction C D] (d : D)
    (c₁ c₂ c₃ : C) :
    d ⊴ᵣ (α_ c₁ c₂ c₃).inv = (αᵣ d c₁ (c₂ ⊗ c₃)).hom ≫ (αᵣ (d ⊙ᵣ c₁) c₂ c₃).hom ≫
      (αᵣ d c₁ c₂).inv ⊵ᵣ c₃ ≫ (αᵣ d (c₁ ⊗ c₂) c₃).inv := by
  have h := MonoidalRightAction.actionHom_associator c₁ c₂ c₃ d
  rw [← cancel_epi (d ⊴ᵣ (α_ c₁ c₂ c₃).hom), MonoidalRightAction.actionHomRight_hom_inv,
    reassoc_of% h]
  simp

/-- The inverse of a right unitor of `C` acting on the right on `d`, in terms of the
structure isomorphisms of the action. -/
theorem MonoidalRightAction.actionHomRight_rightUnitor_inv [MonoidalRightAction C D] (d : D)
    (c : C) : d ⊴ᵣ (ρ_ c).inv = (ρᵣ (d ⊙ᵣ c)).inv ≫ (αᵣ d c (𝟙_ C)).inv := by
  rw [← cancel_epi (d ⊴ᵣ (ρ_ c).hom), MonoidalRightAction.actionHomRight_hom_inv,
    MonoidalRightAction.actionHom_rightUnitor]
  simp

/-- The inverse of an associator of `C` acting on the left on `d`, in terms of the
associators of the action. -/
theorem MonoidalLeftAction.associator_inv_actionHomLeft [MonoidalLeftAction C D]
    (c₁ c₂ c₃ : C) (d : D) :
    (α_ c₁ c₂ c₃).inv ⊵ₗ d = (αₗ c₁ (c₂ ⊗ c₃) d).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ d).hom ≫
      (αₗ c₁ c₂ (c₃ ⊙ₗ d)).inv ≫ (αₗ (c₁ ⊗ c₂) c₃ d).inv := by
  have h := MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ d
  rw [← cancel_epi ((α_ c₁ c₂ c₃).hom ⊵ₗ d), MonoidalLeftAction.hom_inv_actionHomLeft,
    reassoc_of% h]
  simp

/-- The inverse of a right unitor of `C` acting on the left on `d`, in terms of the
structure isomorphisms of the action. -/
theorem MonoidalLeftAction.rightUnitor_inv_actionHomLeft [MonoidalLeftAction C D] (c : C)
    (d : D) : (ρ_ c).inv ⊵ₗ d = c ⊴ₗ (λₗ d).inv ≫ (αₗ c (𝟙_ C) d).inv := by
  rw [← cancel_epi ((ρ_ c).hom ⊵ₗ d), MonoidalLeftAction.hom_inv_actionHomLeft,
    MonoidalLeftAction.rightUnitor_actionHom]
  simp

end CategoryTheory.MonoidalCategory

namespace TensorCat

/-- The coevaluation of the tensor product of two exact pairings, with the coevaluation of
the inner pairing whiskered as a whole. -/
private theorem coevaluation_tensor {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    (b b' d d' : B) [ExactPairing b' b] [ExactPairing d' d] :
    η_ (d' ⊗ b') (b ⊗ d) =
      η_ d' d ≫ ((ρ_ d').inv ≫ d' ◁ η_ b' b ≫ (α_ d' b' b).inv) ▷ d ≫
        (α_ (d' ⊗ b') b d).hom := by
  rw [ExactPairing.tensor_coevaluation]
  monoidal

section RightUnit

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂}
    [Category.{v₂} M] [MonoidalRightAction B M]

/-- The unit `x ⟶ (x ⊙ᵣ b') ⊙ᵣ b` of the adjunction between acting on the right by a left
dual `b'` of an object `b` and acting by `b`: `x` acted on by the coevaluation `𝟙 ⟶ b' ⊗ b`. -/
def actionRightUnit (b b' : B) [ExactPairing b' b] (x : M) : x ⟶ (x ⊙ᵣ b') ⊙ᵣ b :=
  (actionRightAdjunction M b' b).unit.app x

/-- The unit of acting on the right by an object and its dual, in terms of the
coevaluation. -/
theorem actionRightUnit_eq (b b' : B) [ExactPairing b' b] (x : M) :
    actionRightUnit b b' x = (ρᵣ x).inv ≫ x ⊴ᵣ η_ b' b ≫ (αᵣ x b' b).hom :=
  rfl

/-- The unit of acting on the right by an object and its dual is natural in the object
acted on. -/
@[reassoc]
theorem actionRightUnit_naturality (b b' : B) [ExactPairing b' b] {x y : M} (f : x ⟶ y) :
    f ≫ actionRightUnit b b' y = actionRightUnit b b' x ≫ (f ⊵ᵣ b') ⊵ᵣ b :=
  (actionRightAdjunction M b' b).unit.naturality f

/-- The units of acting on the right by two exact pairings `(b', b)` and `(d', d)` are
related by a morphism `f : b ⟶ d` and its mate `f' : d' ⟶ b'`. -/
@[reassoc]
theorem actionRightUnit_mate {b b' d d' : B} [ExactPairing b' b] [ExactPairing d' d]
    (f : b ⟶ d) (f' : d' ⟶ b') (hf : η_ d' d ≫ f' ▷ d = η_ b' b ≫ b' ◁ f) (x : M) :
    actionRightUnit b b' x ≫ (x ⊙ᵣ b') ⊴ᵣ f = actionRightUnit d d' x ≫ (x ⊴ᵣ f') ⊵ᵣ d := by
  have h1 : x ⊴ᵣ (b' ◁ f) ≫ (αᵣ x b' d).hom = (αᵣ x b' b).hom ≫ (x ⊙ᵣ b') ⊴ᵣ f := by
    simp
  have h2 : x ⊴ᵣ (f' ▷ d) ≫ (αᵣ x b' d).hom = (αᵣ x d' d).hom ≫ (x ⊴ᵣ f') ⊵ᵣ d := by
    simp
  simp only [actionRightUnit_eq, Category.assoc]
  rw [← h1, ← h2, ← MonoidalRightAction.actionHomRight_comp_assoc,
    ← MonoidalRightAction.actionHomRight_comp_assoc, hf]

/-- The unit of acting on the right by the exact pairing of the unit object with itself. -/
theorem actionRightUnit_unit (x : M) :
    actionRightUnit (𝟙_ B) (𝟙_ B) x = (ρᵣ x).inv ≫ (ρᵣ (x ⊙ᵣ 𝟙_ B)).inv := by
  have h : η_ (𝟙_ B) (𝟙_ B) = (ρ_ (𝟙_ B)).inv := rfl
  rw [actionRightUnit_eq, h, MonoidalRightAction.actionHomRight_rightUnitor_inv]
  simp

/-- The unit of acting on the right by the tensor product of two exact pairings is the
composite of the two units. -/
theorem actionRightUnit_tensor (b b' d d' : B) [ExactPairing b' b] [ExactPairing d' d]
    (x : M) :
    actionRightUnit (b ⊗ d) (d' ⊗ b') x =
      actionRightUnit d d' x ≫ actionRightUnit b b' (x ⊙ᵣ d') ⊵ᵣ d ≫
        ((αᵣ x d' b').inv ⊵ᵣ b) ⊵ᵣ d ≫ (αᵣ (x ⊙ᵣ (d' ⊗ b')) b d).inv := by
  have hg : x ⊴ᵣ ((ρ_ d').inv ≫ d' ◁ η_ b' b ≫ (α_ d' b' b).inv) =
      actionRightUnit b b' (x ⊙ᵣ d') ≫ (αᵣ x d' b').inv ⊵ᵣ b ≫ (αᵣ x (d' ⊗ b') b).inv := by
    rw [actionRightUnit_eq, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_rightUnitor_inv,
      MonoidalRightAction.actionHomRight_associator_inv,
      MonoidalRightAction.whiskerRight_actionHomLeft]
    simp
  have hd : (αᵣ x ((d' ⊗ b') ⊗ b) d).inv ≫ x ⊴ᵣ (α_ (d' ⊗ b') b d).hom ≫
      (αᵣ x (d' ⊗ b') (b ⊗ d)).hom =
        (αᵣ x (d' ⊗ b') b).hom ⊵ᵣ d ≫ (αᵣ (x ⊙ᵣ (d' ⊗ b')) b d).inv := by
    have h := MonoidalRightAction.actionHom_associator (d' ⊗ b') b d x
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  simp only [actionRightUnit_eq] at hg ⊢
  rw [coevaluation_tensor, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_whiskerRight,
    hg]
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [hd]
  simp

/-- The morphism `x ⊙ᵣ c ⟶ (x ⊙ᵣ b') ⊙ᵣ (b ⊗ c)` given by a left dual `b'` of `b`: the unit
of the adjunction between acting by `b'` and acting by `b`, acted on by `c`. -/
def actionRightCoev (b b' : B) [ExactPairing b' b] (x : M) (c : B) :
    x ⊙ᵣ c ⟶ (x ⊙ᵣ b') ⊙ᵣ (b ⊗ c) :=
  actionRightUnit b b' x ⊵ᵣ c ≫ (αᵣ (x ⊙ᵣ b') b c).inv

/-- The morphism `actionRightCoev` is `x` acted on by the coevaluation tensored with `c`. -/
theorem actionRightCoev_eq (b b' : B) [ExactPairing b' b] (x : M) (c : B) :
    actionRightCoev b b' x c =
      x ⊴ᵣ ((λ_ c).inv ≫ η_ b' b ▷ c ≫ (α_ b' b c).hom) ≫ (αᵣ x b' (b ⊗ c)).hom := by
  have h := MonoidalRightAction.actionHom_associator b' b c x
  have hl : x ⊴ᵣ (λ_ c).inv = (ρᵣ x).inv ⊵ᵣ c ≫ (αᵣ x (𝟙_ B) c).inv := by
    rw [← cancel_epi (x ⊴ᵣ (λ_ c).hom), MonoidalRightAction.actionHomRight_hom_inv,
      MonoidalRightAction.actionHom_leftUnitor]
    simp
  rw [actionRightCoev, actionRightUnit_eq, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.actionHomRight_comp, hl,
    MonoidalRightAction.actionHomRight_whiskerRight,
    ← cancel_mono (αᵣ (x ⊙ᵣ b') b c).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
    MonoidalRightAction.comp_actionHomLeft]
  rw [h, Iso.inv_hom_id_assoc]

/-- The morphisms `actionRightCoev` are natural in the acting object. -/
@[reassoc]
theorem actionRightCoev_naturality_right (b b' : B) [ExactPairing b' b] (x : M) {c c' : B}
    (g : c ⟶ c') :
    x ⊴ᵣ g ≫ actionRightCoev b b' x c' = actionRightCoev b b' x c ≫ (x ⊙ᵣ b') ⊴ᵣ (b ◁ g) := by
  unfold actionRightCoev
  rw [MonoidalRightAction.action_exchange_assoc]
  simp

/-- The morphisms `actionRightCoev` are natural in the object acted on. -/
@[reassoc]
theorem actionRightCoev_naturality_left (b b' : B) [ExactPairing b' b] {x y : M} (f : x ⟶ y)
    (c : B) :
    f ⊵ᵣ c ≫ actionRightCoev b b' y c =
      actionRightCoev b b' x c ≫ (f ⊵ᵣ b') ⊵ᵣ (b ⊗ c) := by
  unfold actionRightCoev
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, actionRightUnit_naturality]
  simp

/-- The morphisms `actionRightCoev` for two exact pairings `(b', b)` and `(d', d)` are
related by a morphism `f : b ⟶ d` and its mate `f' : d' ⟶ b'`. -/
@[reassoc]
theorem actionRightCoev_mate {b b' d d' : B} [ExactPairing b' b] [ExactPairing d' d]
    (f : b ⟶ d) (f' : d' ⟶ b') (hf : η_ d' d ≫ f' ▷ d = η_ b' b ≫ b' ◁ f) (x : M) (c : B) :
    actionRightCoev b b' x c ≫ (x ⊙ᵣ b') ⊴ᵣ (f ▷ c) =
      actionRightCoev d d' x c ≫ (x ⊴ᵣ f') ⊵ᵣ (d ⊗ c) := by
  have h := actionRightUnit_mate f f' hf x
  unfold actionRightCoev
  rw [MonoidalRightAction.actionHomRight_whiskerRight, MonoidalRightAction.actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, h]
  simp

/-- The morphism `actionRightCoev` for the tensor product of two exact pairings is the
composite of the morphisms for the two pairings. -/
@[reassoc]
theorem actionRightCoev_tensor (b b' d d' : B) [ExactPairing b' b] [ExactPairing d' d]
    (x : M) (c : B) :
    actionRightCoev (b ⊗ d) (d' ⊗ b') x c ≫ (x ⊙ᵣ (d' ⊗ b')) ⊴ᵣ (α_ b d c).hom =
      actionRightCoev d d' x c ≫ actionRightCoev b b' (x ⊙ᵣ d') (d ⊗ c) ≫
        (αᵣ x d' b').inv ⊵ᵣ (b ⊗ (d ⊗ c)) := by
  have hp : (αᵣ (x ⊙ᵣ (d' ⊗ b')) b d).inv ⊵ᵣ c ≫ (αᵣ (x ⊙ᵣ (d' ⊗ b')) (b ⊗ d) c).inv ≫
      (x ⊙ᵣ (d' ⊗ b')) ⊴ᵣ (α_ b d c).hom =
        (αᵣ ((x ⊙ᵣ (d' ⊗ b')) ⊙ᵣ b) d c).inv ≫ (αᵣ (x ⊙ᵣ (d' ⊗ b')) b (d ⊗ c)).inv := by
    have h := MonoidalRightAction.actionHom_associator b d c (x ⊙ᵣ (d' ⊗ b'))
    rw [← cancel_mono (αᵣ (x ⊙ᵣ (d' ⊗ b')) b (d ⊗ c)).hom,
      ← cancel_mono (αᵣ ((x ⊙ᵣ (d' ⊗ b')) ⊙ᵣ b) d c).hom]
    simp only [Category.assoc]
    rw [h]
    simp
  unfold actionRightCoev
  rw [actionRightUnit_tensor]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [hp]
  simp only [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id_assoc]

/-- The morphism `actionRightCoev` for the exact pairing of the unit object with itself. -/
@[reassoc]
theorem actionRightCoev_unit (x : M) (c : B) :
    actionRightCoev (𝟙_ B) (𝟙_ B) x c ≫ (x ⊙ᵣ 𝟙_ B) ⊴ᵣ (λ_ c).hom = (ρᵣ x).inv ⊵ᵣ c := by
  unfold actionRightCoev
  rw [actionRightUnit_unit, MonoidalRightAction.actionHom_leftUnitor]
  simp

end RightUnit

section LeftUnit

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M]

/-- The unit `y ⟶ a' ⊙ₗ a ⊙ₗ y` of the adjunction between acting by an object `a` and acting
by a left dual `a'` of `a`: the coevaluation `𝟙 ⟶ a' ⊗ a` acting on `y`. -/
def actionLeftUnit (a a' : A) [ExactPairing a' a] (y : M) : y ⟶ a' ⊙ₗ a ⊙ₗ y :=
  (actionLeftAdjunction M a' a).unit.app y

/-- The unit of acting by an object and its dual, in terms of the coevaluation. -/
theorem actionLeftUnit_eq (a a' : A) [ExactPairing a' a] (y : M) :
    actionLeftUnit a a' y = (λₗ y).inv ≫ η_ a' a ⊵ₗ y ≫ (αₗ a' a y).hom :=
  rfl

/-- The unit of acting by an object and its dual is natural in the object acted on. -/
@[reassoc]
theorem actionLeftUnit_naturality (a a' : A) [ExactPairing a' a] {x y : M} (f : x ⟶ y) :
    f ≫ actionLeftUnit a a' y = actionLeftUnit a a' x ≫ a' ⊴ₗ a ⊴ₗ f :=
  (actionLeftAdjunction M a' a).unit.naturality f

/-- The units of acting by two exact pairings `(a', a)` and `(c', c)` are related by a
morphism `f : a ⟶ c` and its mate `f' : c' ⟶ a'`. -/
@[reassoc]
theorem actionLeftUnit_mate {a a' c c' : A} [ExactPairing a' a] [ExactPairing c' c]
    (f : a ⟶ c) (f' : c' ⟶ a') (hf : η_ c' c ≫ f' ▷ c = η_ a' a ≫ a' ◁ f) (y : M) :
    actionLeftUnit a a' y ≫ a' ⊴ₗ f ⊵ₗ y = actionLeftUnit c c' y ≫ f' ⊵ₗ (c ⊙ₗ y) := by
  have h1 : (a' ◁ f) ⊵ₗ y ≫ (αₗ a' c y).hom = (αₗ a' a y).hom ≫ a' ⊴ₗ f ⊵ₗ y := by
    simp
  have h2 : (f' ▷ c) ⊵ₗ y ≫ (αₗ a' c y).hom = (αₗ c' c y).hom ≫ f' ⊵ₗ (c ⊙ₗ y) := by
    simp
  simp only [actionLeftUnit_eq, Category.assoc]
  rw [← h1, ← h2, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, hf]

/-- The unit of acting by the exact pairing of the unit object with itself. -/
theorem actionLeftUnit_unit (y : M) :
    actionLeftUnit (𝟙_ A) (𝟙_ A) y = (λₗ y).inv ≫ (λₗ (𝟙_ A ⊙ₗ y)).inv := by
  have h : η_ (𝟙_ A) (𝟙_ A) = (ρ_ (𝟙_ A)).inv := rfl
  rw [actionLeftUnit_eq, h, MonoidalLeftAction.rightUnitor_inv_actionHomLeft]
  simp

/-- The unit of acting by the tensor product of two exact pairings is the composite of the
two units. -/
theorem actionLeftUnit_tensor (a a' c c' : A) [ExactPairing a' a] [ExactPairing c' c]
    (y : M) :
    actionLeftUnit (a ⊗ c) (c' ⊗ a') y =
      actionLeftUnit c c' y ≫ c' ⊴ₗ actionLeftUnit a a' (c ⊙ₗ y) ≫
        (αₗ c' a' (a ⊙ₗ c ⊙ₗ y)).inv ≫ (c' ⊗ a') ⊴ₗ (αₗ a c y).inv := by
  have hg : ((ρ_ c').inv ≫ c' ◁ η_ a' a ≫ (α_ c' a' a).inv) ⊵ₗ (c ⊙ₗ y) =
      c' ⊴ₗ actionLeftUnit a a' (c ⊙ₗ y) ≫ (αₗ c' a' (a ⊙ₗ c ⊙ₗ y)).inv ≫
        (αₗ (c' ⊗ a') a (c ⊙ₗ y)).inv := by
    rw [actionLeftUnit_eq, MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.rightUnitor_inv_actionHomLeft,
      MonoidalLeftAction.associator_inv_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp
  have hd : (αₗ ((c' ⊗ a') ⊗ a) c y).inv ≫ (α_ (c' ⊗ a') a c).hom ⊵ₗ y ≫
      (αₗ (c' ⊗ a') (a ⊗ c) y).hom =
        (αₗ (c' ⊗ a') a (c ⊙ₗ y)).hom ≫ (c' ⊗ a') ⊴ₗ (αₗ a c y).inv := by
    have h := MonoidalLeftAction.associator_actionHom (c' ⊗ a') a c y
    rw [Iso.inv_comp_eq, ← reassoc_of% h, MonoidalLeftAction.actionHomRight_hom_inv,
      Category.comp_id]
  simp only [actionLeftUnit_eq] at hg ⊢
  rw [coevaluation_tensor a a' c c', MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
    hg]
  simp only [Category.assoc]
  rw [hd]
  simp

/-- The bijection between the morphisms `a ⊙ₗ y ⟶ z` and the morphisms `y ⟶ a' ⊙ₗ z`, for a
left dual `a'` of `a`: the morphism matched with `g` is the unit followed by the action of
`a'` on `g`. -/
theorem InternalHom.actionHomEquiv_apply (a a' : A) [ExactPairing a' a] {y z : M}
    (g : a ⊙ₗ y ⟶ z) :
    InternalHom.actionHomEquiv a' a y z g = actionLeftUnit a a' y ≫ a' ⊴ₗ g :=
  (actionLeftAdjunction M a' a).homEquiv_unit y z g

/-- The bijections between the morphisms `a ⊙ₗ y ⟶ z` and the morphisms `y ⟶ a' ⊙ₗ z`, for
a left dual `a'` of `a`, are natural in `z`. -/
theorem InternalHom.actionHomEquiv_symm_comp (a a' : A) [ExactPairing a' a] {y z z' : M}
    (g : y ⟶ a' ⊙ₗ z) (f : z ⟶ z') :
    (InternalHom.actionHomEquiv a' a y z').symm (g ≫ a' ⊴ₗ f) =
      (InternalHom.actionHomEquiv a' a y z).symm g ≫ f :=
  (actionLeftAdjunction M a' a).homEquiv_naturality_right_symm g f

end LeftUnit

section Bimodule

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

/-- The unit of acting on the right by an object and its dual commutes with the left
action, up to the middle associators. -/
theorem actionRightUnit_actionObj (a : A) (b b' : B) [ExactPairing b' b] (x : M) :
    a ⊴ₗ actionRightUnit b b' x =
      actionRightUnit b b' (a ⊙ₗ x) ≫ (BimoduleCategory.middleAssocIso a x b').hom ⊵ᵣ b ≫
        (BimoduleCategory.middleAssocIso a (x ⊙ᵣ b') b).hom := by
  have h1 : a ⊴ₗ (ρᵣ x).inv =
      (ρᵣ (a ⊙ₗ x)).inv ≫ (BimoduleCategory.middleAssocIso a x (𝟙_ B)).hom := by
    rw [Iso.eq_inv_comp, ← BimoduleCategory.triangle_right, Category.assoc,
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  have h2 := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 x) (η_ b' b)
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id] at h2
  have h3 := BimoduleCategory.pentagon_right a x b' b
  simp only [actionRightUnit_eq, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [h1, Category.assoc, ← reassoc_of% h2, h3]

/-- The morphisms `actionRightCoev` commute with the left action, up to the middle
associators. -/
theorem actionRightCoev_actionObj (a : A) (b b' : B) [ExactPairing b' b] (x : M) (c : B) :
    a ⊴ₗ actionRightCoev b b' x c ≫ (BimoduleCategory.middleAssocIso a (x ⊙ᵣ b') (b ⊗ c)).inv =
      (BimoduleCategory.middleAssocIso a x c).inv ≫ actionRightCoev b b' (a ⊙ₗ x) c ≫
        (BimoduleCategory.middleAssocIso a x b').hom ⊵ᵣ (b ⊗ c) := by
  have hpr : (BimoduleCategory.middleAssocIso a ((x ⊙ᵣ b') ⊙ᵣ b) c).hom ≫
      a ⊴ₗ (αᵣ (x ⊙ᵣ b') b c).inv ≫
        (BimoduleCategory.middleAssocIso a (x ⊙ᵣ b') (b ⊗ c)).inv =
      (BimoduleCategory.middleAssocIso a (x ⊙ᵣ b') b).inv ⊵ᵣ c ≫
        (αᵣ (a ⊙ₗ x ⊙ᵣ b') b c).inv := by
    have h := BimoduleCategory.pentagon_right a (x ⊙ᵣ b') b c
    rw [← cancel_epi ((BimoduleCategory.middleAssocIso a (x ⊙ᵣ b') b).hom ⊵ᵣ c),
      ← cancel_epi (αᵣ (a ⊙ₗ x ⊙ᵣ b') b c).hom, ← reassoc_of% h]
    simp
  have hm := (Iso.comp_inv_eq _).mp
    (BimoduleCategory.actionHomRight_middleAssocIso_inv a (actionRightUnit b b' x) c)
  unfold actionRightCoev
  rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, hm, Category.assoc,
    Category.assoc, hpr, actionRightUnit_actionObj]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    MonoidalRightAction.hom_inv_actionHomLeft_assoc, MonoidalRightAction.actionHomLeft_tensor,
    Iso.inv_hom_id_assoc]

end Bimodule

end TensorCat
