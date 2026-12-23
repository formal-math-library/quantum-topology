import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum

/-!
# Two actions of the group of order two on one rational line

The category with one object whose endomorphisms are `ℚ` carries two actions of the group of
order two that agree on objects and morphisms and differ in the structure isomorphism
`(c ⊗ c') ⊙ d ≅ c ⊙ (c' ⊙ d)`: it is the identity, or the sign `-1` when `c` and `c'` are both the
nontrivial element.  The sign is a two-cocycle that is no coboundary, as `-1` is no square in `ℚ`.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

namespace SignTwistedAction

/-- The group of order two as a monoidal category. -/
abbrev GroupTwo : Type := Discrete (Multiplicative (ZMod 2))

/-- The nontrivial element of the group. -/
abbrev gen : GroupTwo := ⟨Multiplicative.ofAdd 1⟩

/-- The rational line; the index records which action it carries. -/
structure Line (twisted : Bool) : Type

instance (t : Bool) : Category (Line t) where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f * g : ℚ)
  id_comp f := one_mul (M := ℚ) f
  comp_id f := mul_one (M := ℚ) f
  assoc f g h := mul_assoc (G := ℚ) f g h

instance (t : Bool) : Preadditive (Line t) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ f f' g := add_mul (R := ℚ) f f' g
  comp_add _ _ _ f g g' := mul_add (R := ℚ) f g g'

instance (t : Bool) : Linear ℚ (Line t) where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := mul_assoc (G := ℚ) r f g
  comp_smul _ _ _ f r g := mul_left_comm (G := ℚ) f r g

/-- The structure sign of a pair of group elements: `-1` at twice the nontrivial element of the
twisted action, and `1` otherwise. -/
def sign (t : Bool) (a b : Multiplicative (ZMod 2)) : ℚ :=
  if t = true ∧ a ≠ 1 ∧ b ≠ 1 then -1 else 1

/-- Every sign squares to one. -/
theorem sign_mul_self (t : Bool) (a b : Multiplicative (ZMod 2)) : sign t a b * sign t a b = 1 := by
  unfold sign
  split_ifs <;> norm_num

/-- The sign is a two-cocycle. -/
theorem sign_cocycle (t : Bool) (a b c : Multiplicative (ZMod 2)) :
    sign t a (b * c) * sign t b c = sign t (a * b) c * sign t a b := by
  have h : ∀ a b c : Multiplicative (ZMod 2),
      ((a ≠ 1 ∧ b * c ≠ 1) ↔ (b ≠ 1 ∧ c ≠ 1)) ↔ ((a * b ≠ 1 ∧ c ≠ 1) ↔ (a ≠ 1 ∧ b ≠ 1)) := by
    decide
  cases t
  · simp [sign]
  · have := h a b c
    simp only [sign, true_and]
    split_ifs <;> simp_all

/-- The isomorphism given by a sign. -/
def signIso (t : Bool) (a b : Multiplicative (ZMod 2)) (d : Line t) : d ≅ d where
  hom := sign t a b
  inv := sign t a b
  hom_inv_id := sign_mul_self t a b
  inv_hom_id := sign_mul_self t a b

instance (t : Bool) : MonoidalLeftAction GroupTwo (Line t) where
  actionObj _ d := d
  actionHomLeft _ d := 𝟙 d
  actionHomRight _ _ _ g := g
  actionHom _ g := g
  actionAssocIso c c' d := signIso t c.as c'.as d
  actionUnitIso d := Iso.refl d
  actionHom_def _ g := (one_mul (M := ℚ) g).symm
  actionHomRight_id _ _ := rfl
  id_actionHomLeft _ _ := rfl
  actionHom_comp _ _ _ _ := rfl
  actionAssocIso_hom_naturality := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨e⟩ d d' ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ h
    obtain rfl : a = b := f
    obtain rfl : c = e := g
    exact mul_comm (G := ℚ) h _
  actionUnitIso_hom_naturality g := (one_mul (M := ℚ) g).trans (mul_one (M := ℚ) g).symm
  whiskerLeft_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨f⟩⟩ d
    obtain rfl : b = c := f
    exact (show sign t a b * (1 * sign t a b) = 1 by rw [one_mul, sign_mul_self]).symm
  whiskerRight_actionHomLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨⟨f⟩⟩ d
    obtain rfl : a = b := f
    exact (show sign t a c * (1 * sign t a c) = 1 by rw [one_mul, sign_mul_self]).symm
  associator_actionHom c₁ c₂ c₃ d :=
    (congrArg (fun x : ℚ => x) (one_mul _)).trans (sign_cocycle t c₁.as c₂.as c₃.as)
  leftUnitor_actionHom c _ := by
    show (1 : ℚ) = sign t 1 c.as * 1
    simp [sign]
  rightUnitor_actionHom c _ := by
    show (1 : ℚ) = sign t c.as 1 * 1
    simp [sign]

end SignTwistedAction

end TensorCat

end
