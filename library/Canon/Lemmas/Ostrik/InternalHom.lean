/-
The calculus of internal Homs in a category acted on by a monoidal category.
-/
import Canon.TensorCat.InternalHom
import Canon.Lemmas.TensorCat.ActionAdjunction
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The calculus of internal Homs

Let a monoidal category `C` act on a category `M`. An internal Hom from `X` to `Y`
(`TensorCat.InternalHom C X Y`) has an evaluation `obj ⊙ₗ X ⟶ Y` (`InternalHom.ev`), internal Homs
have a multiplication `Hom(Y, Z) ⊗ Hom(X, Y) ⟶ Hom(X, Z)` (`InternalHom.comp`) and an internal
Hom from `X` to itself has a unit morphism (`InternalHom.unit`); the multiplication and the unit
of an algebra of internal endomorphisms are these (`InternalEnd.mul_eq_comp`,
`InternalEnd.one_eq_unit`). An internal Hom is determined by its evaluation: morphisms into
`obj` are equal when they agree after the evaluation (`InternalHom.hom_ext_ev`). With this the
multiplication of internal Homs is associative and unital (`InternalHom.comp_assoc`,
`InternalHom.unit_comp`, `InternalHom.comp_unit`), the representing bijection is additive and
linear when the action is, and `X ⊗ Hom(M₁, M₂)` is an internal Hom from `M₁` to `X ⊙ₗ M₂` when
`X` has a dual (`InternalHom.tensorLeft`).
-/

namespace TensorCat.InternalHom

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The evaluation morphism `obj ⊙ₗ X ⟶ Y` of an internal Hom from `X` to `Y`: the morphism
that the representing bijection matches with the identity of `obj`. -/
def ev {X Y : M} (h : InternalHom C X Y) : h.obj ⊙ₗ X ⟶ Y :=
  (h.homEquiv h.obj).symm (𝟙 h.obj)

/-- The multiplication of internal Homs, from `Hom(Y, Z) ⊗ Hom(X, Y)` to `Hom(X, Z)`: the
morphism that the representing bijection of `Hom(X, Z)` matches with the composite of the
associativity constraint `(Hom(Y, Z) ⊗ Hom(X, Y)) ⊙ₗ X ≅ Hom(Y, Z) ⊙ₗ (Hom(X, Y) ⊙ₗ X)`, the
evaluation of `Hom(X, Y)` acted on by `Hom(Y, Z)`, and the evaluation of `Hom(Y, Z)`. -/
def comp {X Y Z : M} (h₁₂ : InternalHom C X Y) (h₂₃ : InternalHom C Y Z)
    (h₁₃ : InternalHom C X Z) : h₂₃.obj ⊗ h₁₂.obj ⟶ h₁₃.obj :=
  h₁₃.homEquiv (h₂₃.obj ⊗ h₁₂.obj)
    ((αₗ h₂₃.obj h₁₂.obj X).hom ≫ h₂₃.obj ⊴ₗ h₁₂.ev ≫ h₂₃.ev)

/-- The unit morphism `𝟙_ C ⟶ Hom(X, X)` of an internal Hom from `X` to itself: the morphism
that the representing bijection matches with the unit constraint `𝟙_ C ⊙ₗ X ≅ X`. -/
def unit {X : M} (h : InternalHom C X X) : 𝟙_ C ⟶ h.obj :=
  h.homEquiv (𝟙_ C) (λₗ X).hom

/-- The multiplication of an algebra of internal endomorphisms of `X` is the multiplication of
internal Homs, taken three times at its internal Hom from `X` to `X`. -/
theorem _root_.TensorCat.InternalEnd.mul_eq_comp {X : M} (A : InternalEnd C X) :
    A.monObj.mul = A.toInternalHom.comp A.toInternalHom A.toInternalHom :=
  A.mul_one_eq.1

/-- The unit of an algebra of internal endomorphisms of `X` is the unit morphism of its internal
Hom from `X` to `X`. -/
theorem _root_.TensorCat.InternalEnd.one_eq_unit {X : M} (A : InternalEnd C X) :
    A.monObj.one = A.toInternalHom.unit :=
  A.mul_one_eq.2

/-- The representing bijection is recovered from the evaluation: the morphism `Z ⊙ₗ X ⟶ Y`
matched with `f : Z ⟶ Hom(X, Y)` is `f` acting on `X`, followed by the evaluation. -/
theorem homEquiv_symm_apply {X Y : M} (h : InternalHom C X Y) {Z : C} (f : Z ⟶ h.obj) :
    (h.homEquiv Z).symm f = f ⊵ₗ X ≫ h.ev := by
  apply (h.homEquiv Z).injective
  rw [Equiv.apply_symm_apply, h.homEquiv_naturality, InternalHom.ev, Equiv.apply_symm_apply,
    Category.comp_id]

/-- A morphism `g : Z ⊙ₗ X ⟶ Y` is the morphism matched with it, acting on `X` and followed by
the evaluation. -/
theorem homEquiv_actionHomLeft_comp_ev {X Y : M} (h : InternalHom C X Y) {Z : C}
    (g : Z ⊙ₗ X ⟶ Y) : h.homEquiv Z g ⊵ₗ X ≫ h.ev = g := by
  rw [← homEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Two morphisms into an internal Hom agree as soon as they agree after evaluation. -/
theorem hom_ext_ev {X Y : M} (h : InternalHom C X Y) {Z : C} {f g : Z ⟶ h.obj}
    (w : f ⊵ₗ X ≫ h.ev = g ⊵ₗ X ≫ h.ev) : f = g := by
  apply (h.homEquiv Z).symm.injective
  rw [homEquiv_symm_apply, homEquiv_symm_apply, w]

/-- **An internal Hom is unique up to a unique isomorphism.**  Two internal Homs from `X` to `Y`
have isomorphic objects, by exactly one isomorphism that carries one evaluation to the other. -/
theorem existsUnique_iso_ev {X Y : M} (h h' : InternalHom C X Y) :
    ∃! i : h.obj ≅ h'.obj, i.hom ⊵ₗ X ≫ h'.ev = h.ev := by
  refine ⟨⟨h'.homEquiv _ h.ev, h.homEquiv _ h'.ev, hom_ext_ev h ?_, hom_ext_ev h' ?_⟩,
    homEquiv_actionHomLeft_comp_ev h' h.ev, fun j hj => Iso.ext (hom_ext_ev h' ?_)⟩
  · rw [comp_actionHomLeft, Category.assoc, homEquiv_actionHomLeft_comp_ev,
      homEquiv_actionHomLeft_comp_ev, id_actionHomLeft, Category.id_comp]
  · rw [comp_actionHomLeft, Category.assoc, homEquiv_actionHomLeft_comp_ev,
      homEquiv_actionHomLeft_comp_ev, id_actionHomLeft, Category.id_comp]
  · rw [hj, homEquiv_actionHomLeft_comp_ev]

/-- The evaluation of a product: evaluating `Hom(Y, Z) ⊗ Hom(X, Y)` on `X` through the
multiplication is evaluating twice. -/
theorem comp_ev {X Y Z : M} (h₁₂ : InternalHom C X Y) (h₂₃ : InternalHom C Y Z)
    (h₁₃ : InternalHom C X Z) :
    InternalHom.comp h₁₂ h₂₃ h₁₃ ⊵ₗ X ≫ h₁₃.ev =
      (αₗ h₂₃.obj h₁₂.obj X).hom ≫ h₂₃.obj ⊴ₗ h₁₂.ev ≫ h₂₃.ev :=
  homEquiv_actionHomLeft_comp_ev h₁₃ _

/-- The unit morphism acts on `X` through the evaluation as the unit constraint. -/
theorem unit_ev {X : M} (h : InternalHom C X X) : h.unit ⊵ₗ X ≫ h.ev = (λₗ X).hom :=
  homEquiv_actionHomLeft_comp_ev h _

/-- The unit morphism of `Hom(Y, Y)` is a left unit for the multiplication of internal Homs. -/
theorem unit_comp {X Y : M} (h₁₂ : InternalHom C X Y) (h₂₂ : InternalHom C Y Y) :
    h₂₂.unit ▷ h₁₂.obj ≫ InternalHom.comp h₁₂ h₂₂ h₁₂ = (λ_ h₁₂.obj).hom := by
  apply hom_ext_ev h₁₂
  rw [comp_actionHomLeft, Category.assoc, comp_ev, whiskerRight_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, unit_ev,
    ← actionUnitIso_hom_naturality, leftUnitor_actionHom, Category.assoc]

/-- The unit morphism of `Hom(X, X)` is a right unit for the multiplication of internal Homs. -/
theorem comp_unit {X Y : M} (h₁₁ : InternalHom C X X) (h₁₂ : InternalHom C X Y) :
    h₁₂.obj ◁ h₁₁.unit ≫ InternalHom.comp h₁₁ h₁₂ h₁₂ = (ρ_ h₁₂.obj).hom := by
  apply hom_ext_ev h₁₂
  rw [comp_actionHomLeft, Category.assoc, comp_ev, whiskerLeft_actionHomLeft, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, unit_ev,
    rightUnitor_actionHom, Category.assoc]

/-- The multiplication of internal Homs is associative. -/
theorem comp_assoc {W X Y Z : M} (h₁₂ : InternalHom C W X) (h₂₃ : InternalHom C X Y)
    (h₃₄ : InternalHom C Y Z) (h₁₃ : InternalHom C W Y) (h₂₄ : InternalHom C X Z)
    (h₁₄ : InternalHom C W Z) :
    InternalHom.comp h₂₃ h₃₄ h₂₄ ▷ h₁₂.obj ≫ InternalHom.comp h₁₂ h₂₄ h₁₄ =
      (α_ h₃₄.obj h₂₃.obj h₁₂.obj).hom ≫ h₃₄.obj ◁ InternalHom.comp h₁₂ h₂₃ h₁₃ ≫
        InternalHom.comp h₁₃ h₃₄ h₁₄ := by
  apply hom_ext_ev h₁₄
  have lhs : (InternalHom.comp h₂₃ h₃₄ h₂₄ ▷ h₁₂.obj ≫ InternalHom.comp h₁₂ h₂₄ h₁₄) ⊵ₗ W ≫
      h₁₄.ev = (αₗ (h₃₄.obj ⊗ h₂₃.obj) h₁₂.obj W).hom ≫ (αₗ h₃₄.obj h₂₃.obj (h₁₂.obj ⊙ₗ W)).hom ≫
        h₃₄.obj ⊴ₗ h₂₃.obj ⊴ₗ h₁₂.ev ≫ h₃₄.obj ⊴ₗ h₂₃.ev ≫ h₃₄.ev := by
    rw [comp_actionHomLeft, Category.assoc, comp_ev, whiskerRight_actionHomLeft, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, comp_ev,
      tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  have rhs : ((α_ h₃₄.obj h₂₃.obj h₁₂.obj).hom ≫ h₃₄.obj ◁ InternalHom.comp h₁₂ h₂₃ h₁₃ ≫
      InternalHom.comp h₁₃ h₃₄ h₁₄) ⊵ₗ W ≫ h₁₄.ev =
      (αₗ (h₃₄.obj ⊗ h₂₃.obj) h₁₂.obj W).hom ≫ (αₗ h₃₄.obj h₂₃.obj (h₁₂.obj ⊙ₗ W)).hom ≫
        h₃₄.obj ⊴ₗ h₂₃.obj ⊴ₗ h₁₂.ev ≫ h₃₄.obj ⊴ₗ h₂₃.ev ≫ h₃₄.ev := by
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, comp_ev,
      whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← actionHomRight_comp_assoc, comp_ev, actionHomRight_comp, actionHomRight_comp,
      Category.assoc, Category.assoc, associator_actionHom_assoc]
  rw [lhs, rhs]

end General

section Linear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [Preadditive C] [Preadditive M]

/-- If the action is additive in the acting variable, the representing bijection is additive:
it is an isomorphism of abelian groups. -/
theorem homEquiv_add {X Y : M} (h : InternalHom C X Y)
    (hadd : ∀ {Z Z' : C} (f g : Z ⟶ Z'), (f + g) ⊵ₗ X = f ⊵ₗ X + g ⊵ₗ X) {Z : C}
    (a b : Z ⊙ₗ X ⟶ Y) : h.homEquiv Z (a + b) = h.homEquiv Z a + h.homEquiv Z b := by
  apply (h.homEquiv Z).symm.injective
  rw [Equiv.symm_apply_apply, homEquiv_symm_apply, hadd, Preadditive.add_comp,
    homEquiv_actionHomLeft_comp_ev, homEquiv_actionHomLeft_comp_ev]

/-- If the action is linear in the acting variable, the representing bijection is linear: it
is an isomorphism of modules over the ring of scalars. -/
theorem homEquiv_smul {k : Type w} [Semiring k] [Linear k C] [Linear k M] {X Y : M}
    (h : InternalHom C X Y)
    (hsmul : ∀ (r : k) {Z Z' : C} (f : Z ⟶ Z'), (r • f) ⊵ₗ X = r • f ⊵ₗ X) (r : k) {Z : C}
    (a : Z ⊙ₗ X ⟶ Y) : h.homEquiv Z (r • a) = r • h.homEquiv Z a := by
  apply (h.homEquiv Z).symm.injective
  rw [Equiv.symm_apply_apply, homEquiv_symm_apply, hsmul, Linear.smul_comp,
    homEquiv_actionHomLeft_comp_ev]

end Linear

section TensorLeft

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- Acting by an object `X` with a dual `X'`: the morphisms `X' ⊙ₗ N ⟶ P` correspond to the
morphisms `N ⟶ X ⊙ₗ P`. -/
def actionHomEquiv (X X' : C) [ExactPairing X X'] (N P : M) : (X' ⊙ₗ N ⟶ P) ≃ (N ⟶ X ⊙ₗ P) :=
  (actionLeftAdjunction M X X').homEquiv N P

/-- The correspondence `actionHomEquiv` is natural in the object acted on. -/
theorem actionHomEquiv_symm_naturality (X X' : C) [ExactPairing X X'] {N N' : M} (P : M)
    (f : N ⟶ N') (g : N' ⟶ X ⊙ₗ P) :
    (actionHomEquiv X X' N P).symm (f ≫ g) = X' ⊴ₗ f ≫ (actionHomEquiv X X' N' P).symm g :=
  (actionLeftAdjunction M X X').homEquiv_naturality_left_symm f g

/-- If `X` has a dual `X'` and `Hom(M₁, M₂)` is an internal Hom from `M₁` to `M₂`, then
`X ⊗ Hom(M₁, M₂)` is an internal Hom from `M₁` to `X ⊙ₗ M₂`. -/
def tensorLeft {M₁ M₂ : M} (h : InternalHom C M₁ M₂) (X X' : C) [ExactPairing X X'] :
    InternalHom C M₁ (X ⊙ₗ M₂) where
  obj := X ⊗ h.obj
  homEquiv Z := (((actionHomEquiv X X' (Z ⊙ₗ M₁) M₂).symm.trans
    ((αₗ X' Z M₁).symm.homCongr (Iso.refl M₂))).trans (h.homEquiv (X' ⊗ Z))).trans
    (tensorLeftHomEquiv Z X X' h.obj)
  homEquiv_naturality := fun {Z Z'} f g => by
    simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.refl_hom,
      Category.comp_id]
    apply (tensorLeftHomEquiv Z X X' h.obj).symm.injective
    rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply,
      ← h.homEquiv_naturality, actionHomEquiv_symm_naturality,
      whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

end TensorLeft

end TensorCat.InternalHom
