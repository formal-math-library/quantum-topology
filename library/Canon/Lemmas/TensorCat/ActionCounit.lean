/-
The counits of the adjunctions between acting by an object of a monoidal category and acting
by a dual of it, on a module category and on a bimodule category.
-/
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Canon.TensorCat.Bimodule

/-!
# Acting by an object and by its dual: the counits

Let a monoidal category `A` act on a category `M` on the left and let `a'` be a left dual of
`a` in `A` (an exact pairing of `a'` and `a`, with evaluation `a ⊗ a' ⟶ 𝟙`). Acting by `a` is
left adjoint to acting by `a'` (`TensorCat.actionLeftAdjunction`), with counit
`a ⊙ₗ a' ⊙ₗ x ⟶ x`. For a right action of `B` on `M` and a left dual `b'` of `b`, acting on the
right by `b'` is left adjoint to acting on the right by `b`
(`TensorCat.actionRightAdjunction`), with counit `(y ⊙ᵣ b) ⊙ᵣ b' ⟶ y`.

* `TensorCat.actionLeftCounit a a' x`, `TensorCat.actionRightCounit b b' y`: the two counits,
  with their formulas in terms of the evaluation (`actionLeftCounit_eq`,
  `actionRightCounit_eq`).
* `TensorCat.actionRightHomEquiv`: the bijection between the morphisms `x ⊙ᵣ b' ⟶ y` and the
  morphisms `x ⟶ y ⊙ᵣ b`.
* The counits are natural (`_naturality`), compatible with a morphism and its mate
  (`_mate`), with the tensor product of exact pairings (`_tensor`) and with the exact pairing
  of the unit object with itself (`_unit`).
* In a bimodule category each counit commutes with the other action, up to the middle
  associators (`actionRightCounit_actionObj`, `actionLeftCounit_actionObj`); the inverse of
  the middle associator is natural in each variable.
-/

universe v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace TensorCat

section LeftCounit

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M]

open MonoidalLeftAction

/-- The counit `a ⊙ₗ a' ⊙ₗ x ⟶ x` of the adjunction between acting by an object `a` and acting
by a left dual `a'` of `a`: the evaluation `a ⊗ a' ⟶ 𝟙` acting on `x`. -/
def actionLeftCounit (a a' : A) [ExactPairing a' a] (x : M) : a ⊙ₗ a' ⊙ₗ x ⟶ x :=
  (actionLeftAdjunction M a' a).counit.app x

/-- The counit of acting by an object and its dual, in terms of the evaluation. -/
theorem actionLeftCounit_eq (a a' : A) [ExactPairing a' a] (x : M) :
    actionLeftCounit a a' x = (αₗ a a' x).inv ≫ ε_ a' a ⊵ₗ x ≫ (λₗ x).hom :=
  rfl

/-- The counit of acting by an object and its dual is natural in the object acted on. -/
theorem actionLeftCounit_naturality (a a' : A) [ExactPairing a' a] {x y : M} (f : x ⟶ y) :
    a ⊴ₗ a' ⊴ₗ f ≫ actionLeftCounit a a' y = actionLeftCounit a a' x ≫ f :=
  (actionLeftAdjunction M a' a).counit.naturality f

/-- The counits of acting by two objects and their duals are intertwined by a morphism
`g : a ⟶ c` and a morphism `g' : c' ⟶ a'` of the duals that is its mate. -/
theorem actionLeftCounit_mate {a a' c c' : A} [ExactPairing a' a] [ExactPairing c' c]
    (g : a ⟶ c) (g' : c' ⟶ a') (h : a ◁ g' ≫ ε_ a' a = g ▷ c' ≫ ε_ c' c) (x : M) :
    g ⊵ₗ (c' ⊙ₗ x) ≫ actionLeftCounit c c' x = a ⊴ₗ g' ⊵ₗ x ≫ actionLeftCounit a a' x := by
  have h1 : g ⊵ₗ (c' ⊙ₗ x) ≫ (αₗ c c' x).inv = (αₗ a c' x).inv ≫ (g ▷ c') ⊵ₗ x := by
    rw [whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  have h2 : a ⊴ₗ g' ⊵ₗ x ≫ (αₗ a a' x).inv = (αₗ a c' x).inv ≫ (a ◁ g') ⊵ₗ x := by
    rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [actionLeftCounit_eq, actionLeftCounit_eq, reassoc_of% h1, reassoc_of% h2,
    ← comp_actionHomLeft_assoc, ← comp_actionHomLeft_assoc, h]

/-- The counit of acting by a tensor product and the tensor product of the duals is the
composite of the two counits. -/
theorem actionLeftCounit_tensor (a a' c c' : A) [ExactPairing a' a] [ExactPairing c' c]
    (x : M) :
    (a ⊗ c) ⊴ₗ (αₗ c' a' x).inv ≫ actionLeftCounit (a ⊗ c) (c' ⊗ a') x =
      (αₗ a c (c' ⊙ₗ a' ⊙ₗ x)).hom ≫ a ⊴ₗ actionLeftCounit c c' (a' ⊙ₗ x) ≫
        actionLeftCounit a a' x := by
  have h1 : (α_ c c' a').inv ⊵ₗ x = (αₗ c (c' ⊗ a') x).hom ≫ c ⊴ₗ (αₗ c' a' x).hom ≫
      (αₗ c c' (a' ⊙ₗ x)).inv ≫ (αₗ (c ⊗ c') a' x).inv := by
    have h2 := associator_actionHom c c' a' x
    rw [← cancel_epi ((α_ c c' a').hom ⊵ₗ x), hom_inv_actionHomLeft, reassoc_of% h2]
    simp
  have h3 : ε_ (c' ⊗ a') (a ⊗ c) ⊵ₗ x = (αₗ (a ⊗ c) (c' ⊗ a') x).hom ≫
      (αₗ a c ((c' ⊗ a') ⊙ₗ x)).hom ≫ a ⊴ₗ c ⊴ₗ (αₗ c' a' x).hom ≫
        a ⊴ₗ actionLeftCounit c c' (a' ⊙ₗ x) ≫ (αₗ a a' x).inv ≫ ε_ a' a ⊵ₗ x := by
    rw [ExactPairing.tensor_evaluation_eq, actionLeftCounit_eq]
    simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
      leftUnitor_actionHom, h1, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc,
      actionHomRight_inv_hom_assoc]
    rw [← associator_actionHom_assoc]
  rw [actionLeftCounit_eq (a ⊗ c), h3, actionLeftCounit_eq a a']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensor_actionHomRight,
    ← actionHomRight_comp_assoc, Iso.inv_hom_id, actionHomRight_id, Category.id_comp]

/-- The counit of acting by the unit object, which is its own dual, is given by the unit
constraints. -/
theorem actionLeftCounit_unit (x : M) :
    𝟙_ A ⊴ₗ (λₗ x).inv ≫ actionLeftCounit (𝟙_ A) (𝟙_ A) x = (λₗ x).hom := by
  have h : ε_ (𝟙_ A) (𝟙_ A) = (ρ_ (𝟙_ A)).hom := rfl
  rw [actionLeftCounit_eq, h, rightUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp_assoc, Iso.inv_hom_id, actionHomRight_id, Category.id_comp]

end LeftCounit

section RightCounit

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction B M]

open MonoidalRightAction

/-- The counit `(y ⊙ᵣ b) ⊙ᵣ b' ⟶ y` of the adjunction between acting on the right by a left
dual `b'` of `b` and acting on the right by `b`: the evaluation `b ⊗ b' ⟶ 𝟙` acting on `y`. -/
def actionRightCounit (b b' : B) [ExactPairing b' b] (y : M) : (y ⊙ᵣ b) ⊙ᵣ b' ⟶ y :=
  (actionRightAdjunction M b' b).counit.app y

/-- The counit of acting on the right by an object and its dual, in terms of the
evaluation. -/
theorem actionRightCounit_eq (b b' : B) [ExactPairing b' b] (y : M) :
    actionRightCounit b b' y = (αᵣ y b b').inv ≫ y ⊴ᵣ ε_ b' b ≫ (ρᵣ y).hom :=
  rfl

/-- The counit of acting on the right by an object and its dual is natural in the object
acted on. -/
theorem actionRightCounit_naturality (b b' : B) [ExactPairing b' b] {x y : M} (f : x ⟶ y) :
    (f ⊵ᵣ b) ⊵ᵣ b' ≫ actionRightCounit b b' y = actionRightCounit b b' x ≫ f :=
  (actionRightAdjunction M b' b).counit.naturality f

/-- Acting on the right by a left dual `b'` of `b`: the morphisms `x ⊙ᵣ b' ⟶ y` correspond to
the morphisms `x ⟶ y ⊙ᵣ b`. -/
def actionRightHomEquiv (b b' : B) [ExactPairing b' b] (x y : M) :
    (x ⊙ᵣ b' ⟶ y) ≃ (x ⟶ y ⊙ᵣ b) :=
  (actionRightAdjunction M b' b).homEquiv x y

/-- The inverse of the correspondence `actionRightHomEquiv` is acting by `b'`, followed by the
counit. -/
theorem actionRightHomEquiv_symm_apply (b b' : B) [ExactPairing b' b] {x y : M}
    (g : x ⟶ y ⊙ᵣ b) :
    (actionRightHomEquiv b b' x y).symm g = g ⊵ᵣ b' ≫ actionRightCounit b b' y :=
  Adjunction.homEquiv_counit (adj := actionRightAdjunction M b' b) (X := x) (Y := y) (g := g)

/-- The correspondence `actionRightHomEquiv` is natural in the object acted on. -/
theorem actionRightHomEquiv_naturality (b b' : B) [ExactPairing b' b] {x x' : M} (y : M)
    (f : x' ⟶ x) (g : x ⊙ᵣ b' ⟶ y) :
    actionRightHomEquiv b b' x' y (f ⊵ᵣ b' ≫ g) = f ≫ actionRightHomEquiv b b' x y g :=
  (actionRightAdjunction M b' b).homEquiv_naturality_left f g

/-- The counits of acting on the right by two objects and their duals are intertwined by a
morphism `g : b ⟶ c` and a morphism `g' : c' ⟶ b'` of the duals that is its mate. -/
theorem actionRightCounit_mate {b b' c c' : B} [ExactPairing b' b] [ExactPairing c' c]
    (g : b ⟶ c) (g' : c' ⟶ b') (h : b ◁ g' ≫ ε_ b' b = g ▷ c' ≫ ε_ c' c) (y : M) :
    (y ⊴ᵣ g) ⊵ᵣ c' ≫ actionRightCounit c c' y =
      (y ⊙ᵣ b) ⊴ᵣ g' ≫ actionRightCounit b b' y := by
  have h1 : (y ⊴ᵣ g) ⊵ᵣ c' ≫ (αᵣ y c c').inv = (αᵣ y b c').inv ≫ y ⊴ᵣ (g ▷ c') := by
    rw [actionHomRight_whiskerRight, Iso.inv_hom_id_assoc]
  have h2 : (y ⊙ᵣ b) ⊴ᵣ g' ≫ (αᵣ y b b').inv = (αᵣ y b c').inv ≫ y ⊴ᵣ (b ◁ g') := by
    rw [whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [actionRightCounit_eq, actionRightCounit_eq, reassoc_of% h1, reassoc_of% h2,
    ← actionHomRight_comp_assoc, ← actionHomRight_comp_assoc, h]

/-- The counit of acting on the right by a tensor product and the tensor product of the duals
is the composite of the two counits. -/
theorem actionRightCounit_tensor (b b' c c' : B) [ExactPairing b' b] [ExactPairing c' c]
    (y : M) :
    (αᵣ (y ⊙ᵣ (b ⊗ c)) c' b').inv ≫ actionRightCounit (b ⊗ c) (c' ⊗ b') y =
      ((αᵣ y b c).hom ⊵ᵣ c' ≫ actionRightCounit c c' (y ⊙ᵣ b)) ⊵ᵣ b' ≫
        actionRightCounit b b' y := by
  have h1 : (y ⊙ᵣ b) ⊴ᵣ (α_ c c' b').inv = (αᵣ (y ⊙ᵣ b) c (c' ⊗ b')).hom ≫
      (αᵣ ((y ⊙ᵣ b) ⊙ᵣ c) c' b').hom ≫ (αᵣ (y ⊙ᵣ b) c c').inv ⊵ᵣ b' ≫
        (αᵣ (y ⊙ᵣ b) (c ⊗ c') b').inv := by
    have h2 := actionHom_associator c c' b' (y ⊙ᵣ b)
    rw [← cancel_epi ((y ⊙ᵣ b) ⊴ᵣ (α_ c c' b').hom), actionHomRight_hom_inv, reassoc_of% h2]
    simp
  have h3 : y ⊴ᵣ ε_ (c' ⊗ b') (b ⊗ c) = (αᵣ y (b ⊗ c) (c' ⊗ b')).hom ≫
      (αᵣ y b c).hom ⊵ᵣ (c' ⊗ b') ≫ (αᵣ ((y ⊙ᵣ b) ⊙ᵣ c) c' b').hom ≫
        actionRightCounit c c' (y ⊙ᵣ b) ⊵ᵣ b' ≫ (αᵣ y b b').inv ≫ y ⊴ᵣ ε_ b' b := by
    rw [ExactPairing.tensor_evaluation_eq, actionRightCounit_eq]
    simp only [actionHomRight_comp, whiskerRight_actionHomLeft, actionHomRight_whiskerRight,
      actionHom_leftUnitor, h1, comp_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← actionHom_associator_assoc]
  rw [actionRightCounit_eq (b ⊗ c), h3, actionRightCounit_eq b b']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomLeft_tensor, comp_actionHomLeft]

/-- The counit of acting on the right by the unit object, which is its own dual, is given by
the unit constraints. -/
theorem actionRightCounit_unit (y : M) :
    (ρᵣ (y ⊙ᵣ 𝟙_ B)).inv ≫ actionRightCounit (𝟙_ B) (𝟙_ B) y = (ρᵣ y).hom := by
  have h : ε_ (𝟙_ B) (𝟙_ B) = (ρ_ (𝟙_ B)).hom := rfl
  rw [actionRightCounit_eq, h, actionHom_rightUnitor, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_assoc]

end RightCounit

section Bimodule

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

open MonoidalLeftAction

/-- The inverse of the middle associator is natural in the object acting on the left. -/
@[reassoc]
theorem BimoduleCategory.actionHomLeft_middleAssocIso_inv {a a' : A} (f : a ⟶ a') (m : M)
    (b : B) :
    f ⊵ₗ (m ⊙ᵣ b) ≫ (BimoduleCategory.middleAssocIso a' m b).inv =
      (BimoduleCategory.middleAssocIso a m b).inv ≫ (f ⊵ₗ m) ⊵ᵣ b := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 b)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

/-- The inverse of the middle associator is natural in the object acted on. -/
@[reassoc]
theorem BimoduleCategory.actionHomRight_middleAssocIso_inv (a : A) {m m' : M} (g : m ⟶ m')
    (b : B) :
    a ⊴ₗ (g ⊵ᵣ b) ≫ (BimoduleCategory.middleAssocIso a m' b).inv =
      (BimoduleCategory.middleAssocIso a m b).inv ≫ (a ⊴ₗ g) ⊵ᵣ b := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) g (𝟙 b)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

/-- The inverse of the middle associator is natural in the object acting on the right. -/
@[reassoc]
theorem BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv (a : A) (m : M)
    {b b' : B} (h : b ⟶ b') :
    a ⊴ₗ (m ⊴ᵣ h) ≫ (BimoduleCategory.middleAssocIso a m b').inv =
      (BimoduleCategory.middleAssocIso a m b).inv ≫ (a ⊙ₗ m) ⊴ᵣ h := by
  have h' := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) h
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h'.symm

/-- The counit of acting on the right by an object and its dual commutes with the left
action, up to the middle associators. -/
theorem actionRightCounit_actionObj (a : A) (b b' : B) [ExactPairing b' b] (y : M) :
    (BimoduleCategory.middleAssocIso a (y ⊙ᵣ b) b').inv ≫
        (BimoduleCategory.middleAssocIso a y b).inv ⊵ᵣ b' ≫ actionRightCounit b b' (a ⊙ₗ y) =
      a ⊴ₗ actionRightCounit b b' y := by
  have hp : (BimoduleCategory.middleAssocIso a (y ⊙ᵣ b) b').inv ≫
      (BimoduleCategory.middleAssocIso a y b).inv ⊵ᵣ b' ≫ (αᵣ (a ⊙ₗ y) b b').inv =
        a ⊴ₗ (αᵣ y b b').inv ≫ (BimoduleCategory.middleAssocIso a y (b ⊗ b')).inv := by
    have h := BimoduleCategory.pentagon_right a y b b'
    rw [Iso.inv_comp_eq, ← cancel_mono (αᵣ (a ⊙ₗ y) b b').hom, ← cancel_epi
      ((BimoduleCategory.middleAssocIso a y b).hom ⊵ᵣ b')]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi (αᵣ (a ⊙ₗ y) b b').hom, ← reassoc_of% h]
    simp
  have ht : (BimoduleCategory.middleAssocIso a y (𝟙_ B)).inv ≫ (ρᵣ (a ⊙ₗ y)).hom =
      a ⊴ₗ (ρᵣ y).hom := by
    rw [Iso.inv_comp_eq, BimoduleCategory.triangle_right]
  rw [actionRightCounit_eq, actionRightCounit_eq, reassoc_of% hp,
    ← BimoduleCategory.actionHomRight_actionHomRight_middleAssocIso_inv_assoc, ht,
    actionHomRight_comp, actionHomRight_comp]

/-- The counit of acting on the left by an object and its dual commutes with the right
action, up to the middle associators. -/
theorem actionLeftCounit_actionObj (a a' : A) [ExactPairing a' a] (y : M) (b : B) :
    a ⊴ₗ (BimoduleCategory.middleAssocIso a' y b).hom ≫ actionLeftCounit a a' (y ⊙ᵣ b) =
      (BimoduleCategory.middleAssocIso a (a' ⊙ₗ y) b).inv ≫ actionLeftCounit a a' y ⊵ᵣ b := by
  have hp : a ⊴ₗ (BimoduleCategory.middleAssocIso a' y b).hom ≫ (αₗ a a' (y ⊙ᵣ b)).inv =
      (BimoduleCategory.middleAssocIso a (a' ⊙ₗ y) b).inv ≫ (αₗ a a' y).inv ⊵ᵣ b ≫
        (BimoduleCategory.middleAssocIso (a ⊗ a') y b).hom := by
    have h := BimoduleCategory.pentagon_left a a' y b
    rw [Iso.eq_inv_comp, ← cancel_mono (αₗ a a' (y ⊙ᵣ b)).hom, ← cancel_epi
      ((αₗ a a' y).hom ⊵ᵣ b)]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      MonoidalRightAction.hom_inv_actionHomLeft_assoc]
    exact h
  have hn : (BimoduleCategory.middleAssocIso (a ⊗ a') y b).hom ≫ ε_ a' a ⊵ₗ (y ⊙ᵣ b) =
      (ε_ a' a ⊵ₗ y) ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso (𝟙_ A) y b).hom := by
    have h := BimoduleCategory.middleAssocIso_hom_naturality (ε_ a' a) (𝟙 y) (𝟙 b)
    simpa using h.symm
  rw [actionLeftCounit_eq, actionLeftCounit_eq, reassoc_of% hp, reassoc_of% hn,
    BimoduleCategory.triangle_left, MonoidalRightAction.comp_actionHomLeft,
    MonoidalRightAction.comp_actionHomLeft]

end Bimodule

end TensorCat
