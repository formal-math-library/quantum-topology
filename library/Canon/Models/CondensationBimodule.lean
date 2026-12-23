import Canon.CategoryTheory.Idempotents.Condensation
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The comultiplication of a condensation monad is coassociative:
`comul ≫ e ◁ comul = comul ≫ comul ▷ e ≫ α`. It follows from the two Frobenius laws and
`comul ≫ mul = 𝟙`. -/
theorem comul_coassoc {a : B} {e : a ⟶ a} (m : CondensationMonad e) :
    m.comul ≫ e ◁ m.comul = m.comul ≫ m.comul ▷ e ≫ (α_ e e e).hom := by
  symm
  calc m.comul ≫ m.comul ▷ e ≫ (α_ e e e).hom
      = (m.comul ≫ m.mul ≫ m.comul) ≫ m.comul ▷ e ≫ (α_ e e e).hom := by
        rw [reassoc_of% m.comul_mul]
    _ = m.comul ≫ e ◁ m.comul ≫ (α_ e e e).inv ≫ (m.mul ≫ m.comul) ▷ e ≫
          (α_ e e e).hom := by
        conv_lhs => rw [← m.frobenius_left]
        bicategory
    _ = m.comul ≫ e ◁ m.comul ≫ (α_ e e e).inv ≫
          (m.comul ▷ e ≫ (α_ e e e).hom ≫ e ◁ m.mul) ▷ e ≫ (α_ e e e).hom := by
        rw [m.frobenius_right]
    _ = m.comul ≫ (e ◁ m.comul ≫ m.comul ▷ (e ≫ e)) ≫ (α_ e e (e ≫ e)).hom ≫
          e ◁ (α_ e e e).inv ≫ e ◁ (m.mul ▷ e) := by
        bicategory
    _ = m.comul ≫ m.comul ▷ e ≫ (α_ e e e).hom ≫
          e ◁ (e ◁ m.comul ≫ (α_ e e e).inv ≫ m.mul ▷ e) := by
        rw [whisker_exchange]
        bicategory
    _ = m.comul ≫ (m.comul ▷ e ≫ (α_ e e e).hom ≫ e ◁ m.mul) ≫ e ◁ m.comul := by
        rw [m.frobenius_left]
        bicategory
    _ = m.comul ≫ e ◁ m.comul := by
        rw [m.frobenius_right, Category.assoc, reassoc_of% m.comul_mul]

variable (B) in
/-- An object of `Kar(𝓑)`: an object of `𝓑` with a non-unital condensation monad on a
1-endomorphism of it. -/
structure KarObj where
  /-- The underlying object. -/
  obj : B
  /-- The underlying 1-endomorphism. -/
  e : obj ⟶ obj
  /-- The multiplication and comultiplication with their laws. -/
  m : CondensationMonad e

/-- A condensation bimodule `P → Q`, a 1-cell of `Kar(𝓑)`: a 1-morphism `X` with an action and a
coaction of `P.e` on the left and of `Q.e` on the right. Each coaction is a section of its
action, each action is associative, each coaction is coassociative and a map of modules on its
own side, and the two actions commute. -/
structure CondBimod (P Q : KarObj B) where
  /-- The underlying 1-morphism. -/
  X : P.obj ⟶ Q.obj
  /-- The action of `P.e` on the left. -/
  actL : P.e ≫ X ⟶ X
  /-- The coaction of `P.e` on the left. -/
  coactL : X ⟶ P.e ≫ X
  /-- The action of `Q.e` on the right. -/
  actR : X ≫ Q.e ⟶ X
  /-- The coaction of `Q.e` on the right. -/
  coactR : X ⟶ X ≫ Q.e
  /-- The left coaction is a section of the left action. -/
  coactL_actL : coactL ≫ actL = 𝟙 X
  /-- The right coaction is a section of the right action. -/
  coactR_actR : coactR ≫ actR = 𝟙 X
  /-- The left action is associative. -/
  mul_actL : P.m.mul ▷ X ≫ actL = (α_ P.e P.e X).hom ≫ P.e ◁ actL ≫ actL
  /-- The right action is associative. -/
  actR_mul : X ◁ Q.m.mul ≫ actR = (α_ X Q.e Q.e).inv ≫ actR ▷ Q.e ≫ actR
  /-- The left coaction is coassociative. -/
  coactL_comul : coactL ≫ P.e ◁ coactL = coactL ≫ P.m.comul ▷ X ≫ (α_ P.e P.e X).hom
  /-- The right coaction is coassociative. -/
  coactR_comul : coactR ≫ coactR ▷ Q.e = coactR ≫ X ◁ Q.m.comul ≫ (α_ X Q.e Q.e).inv
  /-- The left coaction is a map of left modules. -/
  actL_coactL : actL ≫ coactL = P.e ◁ coactL ≫ (α_ P.e P.e X).inv ≫ P.m.mul ▷ X
  /-- The right coaction is a map of right modules. -/
  actR_coactR : actR ≫ coactR = coactR ▷ Q.e ≫ (α_ X Q.e Q.e).hom ≫ X ◁ Q.m.mul
  /-- The two actions commute. -/
  actL_actR : (α_ P.e X Q.e).hom ≫ P.e ◁ actR ≫ actL = actL ▷ Q.e ≫ actR

namespace CondBimod

attribute [reassoc] coactL_actL coactR_actR

variable {P Q R : KarObj B}

/-- The left action and coaction of a bimodule satisfy the second Frobenius law:
`actL ≫ coactL = comul ▷ X ≫ α ≫ P.e ◁ actL`. -/
theorem actL_coactL_comul (M : CondBimod P Q) : M.actL ≫ M.coactL =
    P.m.comul ▷ M.X ≫ (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL := by
  symm
  calc P.m.comul ▷ M.X ≫ (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL
      = P.e ◁ (M.coactL ≫ M.actL) ≫ P.m.comul ▷ M.X ≫ (α_ P.e P.e M.X).hom ≫
          P.e ◁ M.actL := by
        rw [M.coactL_actL, whiskerLeft_id, Category.id_comp]
    _ = P.e ◁ M.coactL ≫ (P.e ◁ M.actL ≫ P.m.comul ▷ M.X) ≫ (α_ P.e P.e M.X).hom ≫
          P.e ◁ M.actL := by
        bicategory
    _ = P.e ◁ M.coactL ≫ (P.m.comul ▷ (P.e ≫ M.X) ≫ (P.e ≫ P.e) ◁ M.actL) ≫
          (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL := by
        rw [whisker_exchange]
    _ = P.e ◁ M.coactL ≫ P.m.comul ▷ (P.e ≫ M.X) ≫ (α_ P.e P.e (P.e ≫ M.X)).hom ≫
          P.e ◁ (P.e ◁ M.actL ≫ M.actL) := by
        bicategory
    _ = P.e ◁ M.coactL ≫ P.m.comul ▷ (P.e ≫ M.X) ≫ (α_ P.e P.e (P.e ≫ M.X)).hom ≫
          P.e ◁ ((α_ P.e P.e M.X).inv ≫ P.m.mul ▷ M.X ≫ M.actL) := by
        rw [M.mul_actL]
        bicategory
    _ = P.e ◁ M.coactL ≫ (α_ P.e P.e M.X).inv ≫
          (P.m.comul ▷ P.e ≫ (α_ P.e P.e P.e).hom ≫ P.e ◁ P.m.mul) ▷ M.X ≫
          (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL := by
        bicategory
    _ = (P.e ◁ M.coactL ≫ (α_ P.e P.e M.X).inv ≫ P.m.mul ▷ M.X) ≫ P.m.comul ▷ M.X ≫
          (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL := by
        rw [P.m.frobenius_right]
        bicategory
    _ = M.actL ≫ (M.coactL ≫ P.e ◁ M.coactL) ≫ P.e ◁ M.actL := by
        rw [← M.actL_coactL, M.coactL_comul]
        bicategory
    _ = M.actL ≫ M.coactL := by
        rw [Category.assoc, ← whiskerLeft_comp, M.coactL_actL, whiskerLeft_id, Category.comp_id]

/-- The right action and coaction of a bimodule satisfy the second Frobenius law:
`actR ≫ coactR = X ◁ comul ≫ α⁻¹ ≫ actR ▷ Q.e`. -/
theorem actR_coactR_comul (M : CondBimod P Q) : M.actR ≫ M.coactR =
    M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e := by
  symm
  calc M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e
      = (M.coactR ≫ M.actR) ▷ Q.e ≫ M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv ≫
          M.actR ▷ Q.e := by
        rw [M.coactR_actR, id_whiskerRight, Category.id_comp]
    _ = M.coactR ▷ Q.e ≫ (M.actR ▷ Q.e ≫ M.X ◁ Q.m.comul) ≫ (α_ M.X Q.e Q.e).inv ≫
          M.actR ▷ Q.e := by
        bicategory
    _ = M.coactR ▷ Q.e ≫ ((M.X ≫ Q.e) ◁ Q.m.comul ≫ M.actR ▷ (Q.e ≫ Q.e)) ≫
          (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e := by
        rw [← whisker_exchange]
    _ = M.coactR ▷ Q.e ≫ (M.X ≫ Q.e) ◁ Q.m.comul ≫ (α_ (M.X ≫ Q.e) Q.e Q.e).inv ≫
          (M.actR ▷ Q.e ≫ M.actR) ▷ Q.e := by
        bicategory
    _ = M.coactR ▷ Q.e ≫ (M.X ≫ Q.e) ◁ Q.m.comul ≫ (α_ (M.X ≫ Q.e) Q.e Q.e).inv ≫
          ((α_ M.X Q.e Q.e).hom ≫ M.X ◁ Q.m.mul ≫ M.actR) ▷ Q.e := by
        rw [M.actR_mul]
        bicategory
    _ = M.coactR ▷ Q.e ≫ (α_ M.X Q.e Q.e).hom ≫
          M.X ◁ (Q.e ◁ Q.m.comul ≫ (α_ Q.e Q.e Q.e).inv ≫ Q.m.mul ▷ Q.e) ≫
          (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e := by
        bicategory
    _ = (M.coactR ▷ Q.e ≫ (α_ M.X Q.e Q.e).hom ≫ M.X ◁ Q.m.mul) ≫ M.X ◁ Q.m.comul ≫
          (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e := by
        rw [Q.m.frobenius_left]
        bicategory
    _ = M.actR ≫ (M.coactR ≫ M.coactR ▷ Q.e) ≫ M.actR ▷ Q.e := by
        rw [← M.actR_coactR, M.coactR_comul]
        bicategory
    _ = M.actR ≫ M.coactR := by
        rw [Category.assoc, ← comp_whiskerRight, M.coactR_actR, id_whiskerRight,
          Category.comp_id]

/-- The left action commutes with the right coaction; this follows from the other laws. -/
theorem actL_coactR (M : CondBimod P Q) : M.actL ≫ M.coactR =
    P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e := by
  calc M.actL ≫ M.coactR
      = (P.e ◁ (M.coactR ≫ M.actR) ≫ M.actL) ≫ M.coactR := by
        rw [M.coactR_actR, whiskerLeft_id, Category.id_comp]
    _ = (P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e ≫ M.actR) ≫ M.coactR := by
        rw [← M.actL_actR]
        bicategory
    _ = P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e ≫ M.X ◁ Q.m.comul ≫
          (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e := by
        rw [Category.assoc, Category.assoc, Category.assoc, actR_coactR_comul]
    _ = P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫
          ((P.e ≫ M.X) ◁ Q.m.comul ≫ M.actL ▷ (Q.e ≫ Q.e)) ≫
          (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e := by
        rw [whisker_exchange]
        bicategory
    _ = P.e ◁ (M.coactR ≫ M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv) ≫
          (α_ P.e (M.X ≫ Q.e) Q.e).inv ≫ (α_ P.e M.X Q.e).inv ▷ Q.e ≫
          (M.actL ▷ Q.e ≫ M.actR) ▷ Q.e := by
        bicategory
    _ = P.e ◁ (M.coactR ≫ M.coactR ▷ Q.e) ≫
          (α_ P.e (M.X ≫ Q.e) Q.e).inv ≫ (α_ P.e M.X Q.e).inv ▷ Q.e ≫
          ((α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR ≫ M.actL) ▷ Q.e := by
        rw [M.coactR_comul, M.actL_actR]
    _ = P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫ (P.e ◁ (M.coactR ≫ M.actR)) ▷ Q.e ≫
          M.actL ▷ Q.e := by
        bicategory
    _ = P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e := by
        rw [M.coactR_actR, whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- The right action commutes with the left coaction; this follows from the other laws. -/
theorem actR_coactL (M : CondBimod P Q) : M.actR ≫ M.coactL =
    M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR := by
  calc M.actR ≫ M.coactL
      = ((M.coactL ≫ M.actL) ▷ Q.e ≫ M.actR) ≫ M.coactL := by
        rw [M.coactL_actL, id_whiskerRight, Category.id_comp]
    _ = (M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR ≫ M.actL) ≫ M.coactL := by
        rw [M.actL_actR]
        bicategory
    _ = M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR ≫ P.m.comul ▷ M.X ≫
          (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL := by
        rw [Category.assoc, Category.assoc, Category.assoc, actL_coactL_comul]
    _ = M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫
          (P.m.comul ▷ (M.X ≫ Q.e) ≫ (P.e ≫ P.e) ◁ M.actR) ≫
          (α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL := by
        rw [← whisker_exchange]
        bicategory
    _ = (M.coactL ≫ P.m.comul ▷ M.X ≫ (α_ P.e P.e M.X).hom) ▷ Q.e ≫
          (α_ P.e (P.e ≫ M.X) Q.e).hom ≫ P.e ◁ (α_ P.e M.X Q.e).hom ≫
          P.e ◁ (P.e ◁ M.actR ≫ M.actL) := by
        bicategory
    _ = (M.coactL ≫ P.e ◁ M.coactL) ▷ Q.e ≫
          (α_ P.e (P.e ≫ M.X) Q.e).hom ≫ P.e ◁ (α_ P.e M.X Q.e).hom ≫
          P.e ◁ ((α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e ≫ M.actR) := by
        rw [M.coactL_comul, ← M.actL_actR]
        bicategory
    _ = M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ ((M.coactL ≫ M.actL) ▷ Q.e) ≫
          P.e ◁ M.actR := by
        bicategory
    _ = M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR := by
        rw [M.coactL_actL, id_whiskerRight, whiskerLeft_id, Category.id_comp]

/-- The two coactions commute; this follows from the other laws. -/
theorem coactL_coactR (M : CondBimod P Q) : M.coactL ≫ P.e ◁ M.coactR ≫
    (α_ P.e M.X Q.e).inv = M.coactR ≫ M.coactL ▷ Q.e := by
  calc M.coactL ≫ P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv
      = (M.coactR ≫ M.actR ≫ M.coactL) ≫ P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv := by
        rw [M.coactR_actR_assoc]
    _ = M.coactR ≫ M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ (M.actR ≫ M.coactR) ≫
          (α_ P.e M.X Q.e).inv := by
        rw [M.actR_coactL]
        bicategory
    _ = M.coactR ≫ M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫
          P.e ◁ (M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv ≫ M.actR ▷ Q.e) ≫
          (α_ P.e M.X Q.e).inv := by
        rw [actR_coactR_comul]
    _ = M.coactR ≫ (M.coactL ▷ Q.e ≫ (P.e ≫ M.X) ◁ Q.m.comul) ≫
          (α_ (P.e ≫ M.X) Q.e Q.e).inv ≫ ((α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR) ▷ Q.e := by
        bicategory
    _ = M.coactR ≫ (M.X ◁ Q.m.comul ≫ M.coactL ▷ (Q.e ≫ Q.e)) ≫
          (α_ (P.e ≫ M.X) Q.e Q.e).inv ≫ ((α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR) ▷ Q.e := by
        rw [← whisker_exchange]
    _ = (M.coactR ≫ M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv) ≫
          (M.coactL ▷ Q.e ≫ (α_ P.e M.X Q.e).hom ≫ P.e ◁ M.actR) ▷ Q.e := by
        bicategory
    _ = (M.coactR ≫ M.coactR ▷ Q.e) ≫ (M.actR ≫ M.coactL) ▷ Q.e := by
        rw [M.coactR_comul, M.actR_coactL]
    _ = M.coactR ≫ M.coactL ▷ Q.e := by
        rw [Category.assoc, ← comp_whiskerRight, M.coactR_actR_assoc]

/-- A 2-morphism between bimodules that commutes with the left actions also commutes with the
left coactions. -/
theorem coactL_comm {M N : CondBimod P Q} (f : M.X ⟶ N.X)
    (h : M.actL ≫ f = P.e ◁ f ≫ N.actL) : f ≫ N.coactL = M.coactL ≫ P.e ◁ f := by
  calc f ≫ N.coactL
      = (M.coactL ≫ M.actL ≫ f) ≫ N.coactL := by
        rw [M.coactL_actL_assoc]
    _ = M.coactL ≫ (P.e ◁ f ≫ P.m.comul ▷ N.X) ≫ (α_ P.e P.e N.X).hom ≫ P.e ◁ N.actL := by
        rw [h, Category.assoc, Category.assoc, Category.assoc, actL_coactL_comul]
    _ = M.coactL ≫ (P.m.comul ▷ M.X ≫ (P.e ≫ P.e) ◁ f) ≫ (α_ P.e P.e N.X).hom ≫
          P.e ◁ N.actL := by
        rw [whisker_exchange]
    _ = (M.coactL ≫ P.m.comul ▷ M.X ≫ (α_ P.e P.e M.X).hom) ≫ P.e ◁ (P.e ◁ f ≫ N.actL) := by
        bicategory
    _ = (M.coactL ≫ P.e ◁ M.coactL) ≫ P.e ◁ (M.actL ≫ f) := by
        rw [M.coactL_comul, h]
    _ = M.coactL ≫ P.e ◁ f := by
        rw [Category.assoc, ← whiskerLeft_comp, M.coactL_actL_assoc]

/-- A 2-morphism between bimodules that commutes with the right actions also commutes with the
right coactions. -/
theorem coactR_comm {M N : CondBimod P Q} (f : M.X ⟶ N.X)
    (h : M.actR ≫ f = f ▷ Q.e ≫ N.actR) : f ≫ N.coactR = M.coactR ≫ f ▷ Q.e := by
  calc f ≫ N.coactR
      = (M.coactR ≫ M.actR ≫ f) ≫ N.coactR := by
        rw [M.coactR_actR_assoc]
    _ = M.coactR ≫ (f ▷ Q.e ≫ N.X ◁ Q.m.comul) ≫ (α_ N.X Q.e Q.e).inv ≫ N.actR ▷ Q.e := by
        rw [h, Category.assoc, Category.assoc, Category.assoc, actR_coactR_comul]
    _ = M.coactR ≫ (M.X ◁ Q.m.comul ≫ f ▷ (Q.e ≫ Q.e)) ≫ (α_ N.X Q.e Q.e).inv ≫
          N.actR ▷ Q.e := by
        rw [← whisker_exchange]
    _ = (M.coactR ≫ M.X ◁ Q.m.comul ≫ (α_ M.X Q.e Q.e).inv) ≫ (f ▷ Q.e ≫ N.actR) ▷ Q.e := by
        bicategory
    _ = (M.coactR ≫ M.coactR ▷ Q.e) ≫ (M.actR ≫ f) ▷ Q.e := by
        rw [M.coactR_comul, h]
    _ = M.coactR ≫ f ▷ Q.e := by
        rw [Category.assoc, ← comp_whiskerRight, M.coactR_actR_assoc]

/-- A 2-cell of `Kar(𝓑)`: a 2-morphism of `𝓑` commuting with the left and the right actions.
It then commutes with both coactions (`Hom.coactL`, `Hom.coactR`). -/
@[ext]
structure Hom (M N : CondBimod P Q) where
  /-- The underlying 2-morphism. -/
  hom : M.X ⟶ N.X
  /-- The 2-morphism commutes with the left actions. -/
  actL : M.actL ≫ hom = P.e ◁ hom ≫ N.actL
  /-- The 2-morphism commutes with the right actions. -/
  actR : M.actR ≫ hom = hom ▷ Q.e ≫ N.actR

attribute [reassoc] Hom.actL Hom.actR

/-- A 2-cell of `Kar(𝓑)` commutes with the left coactions. -/
@[reassoc]
theorem Hom.coactL {M N : CondBimod P Q} (f : Hom M N) :
    f.hom ≫ N.coactL = M.coactL ≫ P.e ◁ f.hom :=
  coactL_comm f.hom f.actL

/-- A 2-cell of `Kar(𝓑)` commutes with the right coactions. -/
@[reassoc]
theorem Hom.coactR {M N : CondBimod P Q} (f : Hom M N) :
    f.hom ≫ N.coactR = M.coactR ≫ f.hom ▷ Q.e :=
  coactR_comm f.hom f.actR

/-- The identity 2-cell of a condensation bimodule. -/
def Hom.id (M : CondBimod P Q) : Hom M M where
  hom := 𝟙 M.X
  actL := by rw [Category.comp_id, Bicategory.whiskerLeft_id, Category.id_comp]
  actR := by rw [Category.comp_id, Bicategory.id_whiskerRight, Category.id_comp]

/-- The vertical composite of two 2-cells of condensation bimodules. -/
def Hom.comp {M N K : CondBimod P Q} (f : Hom M N) (g : Hom N K) : Hom M K where
  hom := f.hom ≫ g.hom
  actL := by rw [f.actL_assoc, g.actL, Bicategory.whiskerLeft_comp, Category.assoc]
  actR := by rw [f.actR_assoc, g.actR, Bicategory.comp_whiskerRight, Category.assoc]

/-- The hom category `P ⟶ Q` of `Kar(𝓑)`: condensation bimodules and the 2-morphisms commuting
with their actions. -/
instance category : Category (CondBimod P Q) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- Two 2-cells of `Kar(𝓑)` with the same underlying 2-morphism are equal. -/
@[ext]
theorem hom_ext {M N : CondBimod P Q} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- The underlying 2-morphism of an identity 2-cell is the identity. -/
@[simp]
theorem id_hom (M : CondBimod P Q) : Hom.hom (𝟙 M) = 𝟙 M.X :=
  rfl

/-- The underlying 2-morphism of a composite 2-cell is the composite. -/
@[simp]
theorem comp_hom {M N K : CondBimod P Q} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

/-- The idempotent on `M.X ≫ N.X` whose image is the relative composite `M ∘ N`: the right
coaction of `M` followed by the left action of `N`. -/
def relIdem (M : CondBimod P Q) (N : CondBimod Q R) : M.X ≫ N.X ⟶ M.X ≫ N.X :=
  M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ N.actL

/-- The square of `relIdem M N` inserts `Q.m.comul ≫ Q.m.mul` between the right coaction of `M`
and the left action of `N`. -/
theorem relIdem_comp_relIdem_eq (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ relIdem M N = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫
      M.X ◁ ((Q.m.comul ≫ Q.m.mul) ▷ N.X) ≫ M.X ◁ N.actL := by
  have ex : M.X ◁ N.actL ≫ M.coactR ▷ N.X =
      M.coactR ▷ (Q.e ≫ N.X) ≫ (M.X ≫ Q.e) ◁ N.actL := whisker_exchange _ _
  have hl : Q.e ◁ N.actL ≫ N.actL = (α_ Q.e Q.e N.X).inv ≫ Q.m.mul ▷ N.X ≫ N.actL := by
    rw [N.mul_actL, Iso.inv_hom_id_assoc]
  calc relIdem M N ≫ relIdem M N
      = (M.coactR ≫ M.coactR ▷ Q.e) ▷ N.X ≫ (α_ M.X Q.e Q.e).hom ▷ N.X ≫
          (α_ M.X (Q.e ≫ Q.e) N.X).hom ≫ M.X ◁ (α_ Q.e Q.e N.X).hom ≫
          M.X ◁ (Q.e ◁ N.actL ≫ N.actL) := by
        unfold relIdem
        rw [Category.assoc, Category.assoc, reassoc_of% ex]
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫
          M.X ◁ ((Q.m.comul ≫ Q.m.mul) ▷ N.X) ≫ M.X ◁ N.actL := by
        rw [M.coactR_comul, hl]
        bicategory

/-- `relIdem M N` is idempotent. The proof uses coassociativity of the right coaction of
`M`, associativity of the left action of `N` and `comul ≫ mul = 𝟙` for `Q.e`. -/
theorem relIdem_idem (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ relIdem M N = relIdem M N := by
  rw [relIdem_comp_relIdem_eq, Q.m.comul_mul, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp]
  rfl

variable (P) in
/-- The regular bimodule of `P`, the identity 1-cell of `P` in `Kar(𝓑)`: the 1-morphism
`P.e` acting on itself on both sides by `P.m.mul`, with both coactions `P.m.comul`. -/
def regular : CondBimod P P where
  X := P.e
  actL := P.m.mul
  coactL := P.m.comul
  actR := P.m.mul
  coactR := P.m.comul
  coactL_actL := P.m.comul_mul
  coactR_actR := P.m.comul_mul
  mul_actL := by
    rw [← P.m.mul_assoc]
    bicategory
  actR_mul := P.m.mul_assoc.symm
  coactL_comul := comul_coassoc P.m
  coactR_comul := by
    rw [reassoc_of% comul_coassoc P.m]
    bicategory
  actL_coactL := P.m.frobenius_left.symm
  actR_coactR := P.m.frobenius_right.symm
  actL_actR := by
    rw [← P.m.mul_assoc]
    bicategory

end CondBimod

open CondBimod

/-- The condensation monad on `𝟙 a` whose multiplication is the unitor `λ_ (𝟙 a)` and whose
comultiplication is its inverse. -/
abbrev unitMonad (a : B) : CondensationMonad (𝟙 a) where
  mul := (λ_ (𝟙 a)).hom
  comul := (λ_ (𝟙 a)).inv
  mul_assoc := by bicategory
  frobenius_right := by bicategory
  frobenius_left := by bicategory
  comul_mul := Iso.inv_hom_id _

/-- The base point `⋆ = (a, 𝟙 a)` of `Kar(𝓑)` at an object `a` of `𝓑`, with `unitMonad a`. -/
abbrev star (a : B) : KarObj B :=
  ⟨a, 𝟙 a, unitMonad a⟩

/-- The bimodule `star a → star b` on a 1-morphism `c : a ⟶ b`: both actions are unitors and
both coactions are their inverses. -/
def ofHom {a b : B} (c : a ⟶ b) : CondBimod (star a) (star b) where
  X := c
  actL := (λ_ c).hom
  coactL := (λ_ c).inv
  actR := (ρ_ c).hom
  coactR := (ρ_ c).inv
  coactL_actL := Iso.inv_hom_id _
  coactR_actR := Iso.inv_hom_id _
  mul_actL := by bicategory
  actR_mul := by bicategory
  coactL_comul := by bicategory
  coactR_comul := by bicategory
  actL_coactL := by bicategory
  actR_coactR := by bicategory
  actL_actR := by bicategory

/-- The 2-cell `ofHom c ⟶ ofHom d` of `Kar(𝓑)` on a 2-morphism `φ : c ⟶ d` of `𝓑`. -/
def ofHomMap {a b : B} {c d : a ⟶ b} (φ : c ⟶ d) : ofHom c ⟶ ofHom d where
  hom := φ
  actL := (leftUnitor_naturality φ).symm
  actR := (rightUnitor_naturality φ).symm

/-- Over `star a`, the left action of a bimodule, read through the unitor, is idempotent. -/
theorem star_actL_idem {a b : B} (M : CondBimod (star a) (star b)) :
    ((λ_ M.X).inv ≫ M.actL) ≫ ((λ_ M.X).inv ≫ M.actL) = (λ_ M.X).inv ≫ M.actL := by
  have h' : 𝟙 a ◁ M.actL ≫ M.actL =
      (α_ (𝟙 a) (star a).e M.X).inv ≫ (λ_ (𝟙 a)).hom ▷ M.X ≫ M.actL := by
    rw [M.mul_actL, Iso.inv_hom_id_assoc]
  rw [Category.assoc, leftUnitor_inv_naturality_assoc, h']
  bicategory

/-- Over `star b`, the right action of a bimodule, read through the unitor, is idempotent. -/
theorem star_actR_idem {a b : B} (M : CondBimod (star a) (star b)) :
    ((ρ_ M.X).inv ≫ M.actR) ≫ ((ρ_ M.X).inv ≫ M.actR) = (ρ_ M.X).inv ≫ M.actR := by
  have h' : M.actR ▷ 𝟙 b ≫ M.actR =
      (α_ M.X (star b).e (𝟙 b)).hom ≫ M.X ◁ (λ_ (𝟙 b)).hom ≫ M.actR := by
    rw [M.actR_mul, Iso.hom_inv_id_assoc]
  rw [Category.assoc, rightUnitor_inv_naturality_assoc, h']
  bicategory

/-- An idempotent `p` with a map `s` such that `s ≫ p = 𝟙` is the identity. -/
theorem eq_id_of_idem_of_retraction {C : Type*} [Category C] {X : C} {p s : X ⟶ X}
    (hp : p ≫ p = p) (hs : s ≫ p = 𝟙 X) : p = 𝟙 X :=
  calc p = (s ≫ p) ≫ p := by rw [hs, Category.id_comp]
    _ = 𝟙 X := by rw [Category.assoc, hp, hs]

/-- Over `star a`, the left action and coaction of a bimodule are the left unitor and its
inverse: `(λ_ X).inv ≫ actL = 𝟙` and `coactL ≫ (λ_ X).hom = 𝟙`. -/
theorem starActionForced {a b : B} (M : CondBimod (star a) (star b)) :
    (λ_ M.X).inv ≫ M.actL = 𝟙 M.X ∧ M.coactL ≫ (λ_ M.X).hom = 𝟙 M.X := by
  have hs : (M.coactL ≫ (λ_ M.X).hom) ≫ ((λ_ M.X).inv ≫ M.actL) = 𝟙 M.X := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, M.coactL_actL]
  have ha := eq_id_of_idem_of_retraction (star_actL_idem M) hs
  rw [ha, Category.comp_id] at hs
  exact ⟨ha, hs⟩

/-- Over `star b`, the right action and coaction of a bimodule are the right unitor and its
inverse: `(ρ_ X).inv ≫ actR = 𝟙` and `coactR ≫ (ρ_ X).hom = 𝟙`. -/
theorem starActionForced_right {a b : B} (M : CondBimod (star a) (star b)) :
    (ρ_ M.X).inv ≫ M.actR = 𝟙 M.X ∧ M.coactR ≫ (ρ_ M.X).hom = 𝟙 M.X := by
  have hs : (M.coactR ≫ (ρ_ M.X).hom) ≫ ((ρ_ M.X).inv ≫ M.actR) = 𝟙 M.X := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, M.coactR_actR]
  have ha := eq_id_of_idem_of_retraction (star_actR_idem M) hs
  rw [ha, Category.comp_id] at hs
  exact ⟨ha, hs⟩

end KarCondensation
