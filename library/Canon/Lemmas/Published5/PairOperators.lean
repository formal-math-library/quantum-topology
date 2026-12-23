/-
An operator on the square of an object that satisfies the braid relation gives commuting and
braiding operators on the tensor powers.
-/
import Canon.BraidRep.AtPair
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Operators on neighbouring tensor factors

Let `J` be an automorphism of `X ⊗ X` in a monoidal category. It acts on the first two factors of
`X ⊗ (X ⊗ Y)` for every object `Y` (`Published5.Pair.first`), and in positions `j`, `j + 1` of the
tensor powers of `X` (`BraidRep.atPair`). When the operators on the first two and on the next two
factors of `X ⊗ (X ⊗ (X ⊗ Y))` satisfy the braid relation, so do the operators in neighbouring
positions of the tensor powers; operators in distant positions commute in any case; and a quadratic
relation of `J` holds in every position.
-/

universe v u

namespace Published5

namespace Pair

open CategoryTheory MonoidalCategory BraidRep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The automorphism `J` of `X ⊗ X` on the first two factors of `X ⊗ (X ⊗ Y)`. -/
def first (J : X ⊗ X ≅ X ⊗ X) (Y : C) : X ⊗ (X ⊗ Y) ⟶ X ⊗ (X ⊗ Y) :=
  (α_ X X Y).inv ≫ J.hom ▷ Y ≫ (α_ X X Y).hom

/-- An operator in the first position of a tensor power acts on the first two factors. -/
theorem atPair_zero_hom (J : X ⊗ X ≅ X ⊗ X) (n : ℕ) :
    (atPair J (n + 1) 0).hom = first J (tensorPow X n) :=
  rfl

/-- An operator in a later position of a tensor power leaves the first factor alone. -/
theorem atPair_succ_hom (J : X ⊗ X ≅ X ⊗ X) (n : ℕ) (i : Fin n) :
    (atPair J (n + 1) i.succ).hom = X ◁ (atPair J n i).hom :=
  rfl

/-- The operator on the first two factors commutes with every operator on the third. -/
theorem first_comm (J : X ⊗ X ≅ X ⊗ X) {Y : C} (g : Y ⟶ Y) :
    first J Y ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ first J Y := by
  simp only [first, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- Operators in distant positions of a tensor power commute. -/
theorem atPair_comm (J : X ⊗ X ≅ X ⊗ X) : ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 2 ≤ (j : ℕ) →
    (atPair J n i).hom ≫ (atPair J n j).hom = (atPair J n j).hom ≫ (atPair J n i).hom
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, h => by
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        induction n with
        | zero => exact j.elim0
        | succ n _ =>
          induction j using Fin.cases with
          | zero => simp at h
          | succ j => exact first_comm J _
      | succ i =>
        have h' : (i : ℕ) + 2 ≤ (j : ℕ) := by
          simp only [Fin.val_succ] at h
          omega
        change X ◁ (atPair J n i).hom ≫ X ◁ (atPair J n j).hom =
          X ◁ (atPair J n j).hom ≫ X ◁ (atPair J n i).hom
        rw [← MonoidalCategory.whiskerLeft_comp, atPair_comm J n i j h',
          MonoidalCategory.whiskerLeft_comp]

/-- The endomorphism `f ⊗ X` of `X ⊗ (X ⊗ X)`, for an endomorphism `f` of `X ⊗ X`. -/
def firstTwo (f : X ⊗ X ⟶ X ⊗ X) : X ⊗ (X ⊗ X) ⟶ X ⊗ (X ⊗ X) :=
  (α_ X X X).inv ≫ f ▷ X ≫ (α_ X X X).hom

/-- When an operator satisfies the braid relation on `X ⊗ (X ⊗ X)`, it does so with one more factor
on the right. -/
theorem first_braid (J : X ⊗ X ≅ X ⊗ X)
    (h : firstTwo J.hom ≫ X ◁ J.hom ≫ firstTwo J.hom =
      X ◁ J.hom ≫ firstTwo J.hom ≫ X ◁ J.hom) (Y : C) :
    first J (X ⊗ Y) ≫ X ◁ first J Y ≫ first J (X ⊗ Y) =
      X ◁ first J Y ≫ first J (X ⊗ Y) ≫ X ◁ first J Y := by
  let e : (X ⊗ (X ⊗ X)) ⊗ Y ≅ X ⊗ (X ⊗ (X ⊗ Y)) :=
    α_ X (X ⊗ X) Y ≪≫ whiskerLeftIso X (α_ X X Y)
  have h1 : first J (X ⊗ Y) = e.inv ≫ firstTwo J.hom ▷ Y ≫ e.hom := by
    simp only [first, firstTwo, e, Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_hom,
      whiskerLeftIso_inv]
    monoidal
  have h2 : X ◁ first J Y = e.inv ≫ (X ◁ J.hom) ▷ Y ≫ e.hom := by
    simp [first, e]
  have h3 := congrArg (fun f => e.inv ≫ f ▷ Y ≫ e.hom) h
  rw [h1, h2]
  simpa using h3

/-- When the operators on the first two and on the next two factors of `X ⊗ (X ⊗ (X ⊗ Y))` satisfy
the braid relation, so do the operators in neighbouring positions of a tensor power. -/
theorem atPair_braid (J : X ⊗ X ≅ X ⊗ X)
    (hJ : ∀ Y : C, first J (X ⊗ Y) ≫ X ◁ first J Y ≫ first J (X ⊗ Y) =
      X ◁ first J Y ≫ first J (X ⊗ Y) ≫ X ◁ first J Y) :
    ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) →
      (atPair J n i).hom ≫ (atPair J n j).hom ≫ (atPair J n i).hom =
        (atPair J n j).hom ≫ (atPair J n i).hom ≫ (atPair J n j).hom
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, h => by
    induction j using Fin.cases with
    | zero => simp at h
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        induction n with
        | zero => exact j.elim0
        | succ n _ =>
          induction j using Fin.cases with
          | zero => exact hJ _
          | succ j => simp at h
      | succ i =>
        have h' : (i : ℕ) + 1 = (j : ℕ) := by
          simp only [Fin.val_succ] at h
          omega
        change X ◁ (atPair J n i).hom ≫ X ◁ (atPair J n j).hom ≫ X ◁ (atPair J n i).hom =
          X ◁ (atPair J n j).hom ≫ X ◁ (atPair J n i).hom ≫ X ◁ (atPair J n j).hom
        simp only [← MonoidalCategory.whiskerLeft_comp, atPair_braid J hJ n i j h']

section Linear

variable {k : Type*} [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A quadratic relation of an operator on `X ⊗ X` holds on the first two factors. -/
theorem first_quadratic (J : X ⊗ X ≅ X ⊗ X) (a b : k)
    (hJ : J.hom ≫ J.hom = a • J.hom + b • 𝟙 (X ⊗ X)) (Y : C) :
    first J Y ≫ first J Y = a • first J Y + b • 𝟙 (X ⊗ (X ⊗ Y)) := by
  have h := congrArg (fun f => (α_ X X Y).inv ≫ f ▷ Y ≫ (α_ X X Y).hom) hJ
  simpa [first, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight] using h

/-- A quadratic relation of an operator on `X ⊗ X` holds in every position of a tensor power. -/
theorem atPair_quadratic (J : X ⊗ X ≅ X ⊗ X) (a b : k)
    (hJ : J.hom ≫ J.hom = a • J.hom + b • 𝟙 (X ⊗ X)) : ∀ (n : ℕ) (i : Fin n),
    (atPair J n i).hom ≫ (atPair J n i).hom = a • (atPair J n i).hom + b • 𝟙 (tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact first_quadratic J a b hJ (tensorPow X n)
    | succ i =>
      change X ◁ (atPair J n i).hom ≫ X ◁ (atPair J n i).hom =
        a • X ◁ (atPair J n i).hom + b • 𝟙 (X ⊗ tensorPow X (n + 1))
      rw [← MonoidalCategory.whiskerLeft_comp, atPair_quadratic J a b hJ n i,
        MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
        MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]

end Linear

/-- For two idempotents `a` and `b` the braid relation of `q - (q + 1) a` and `q - (q + 1) b` says
that `a b a - c a = b a b - c b` with `c = q / (1 + q) ^ 2`. -/
theorem braid_iff_of_idem {k A : Type*} [Field k] [Ring A] [Algebra k A] {q : k} (hq : 1 + q ≠ 0)
    {a b : A} (ha : a * a = a) (hb : b * b = b) :
    (q • 1 - (q + 1) • a) * (q • 1 - (q + 1) • b) * (q • 1 - (q + 1) • a) =
        (q • 1 - (q + 1) • b) * (q • 1 - (q + 1) • a) * (q • 1 - (q + 1) • b) ↔
      a * b * a - (q / (1 + q) ^ 2) • a = b * a * b - (q / (1 + q) ^ 2) • b := by
  have h1 : (q + 1) ^ 3 * (q / (1 + q) ^ 2) = q * (q + 1) := by
    field_simp
    ring
  have h2 : (q + 1) ^ 3 ≠ 0 := pow_ne_zero 3 (by rwa [add_comm])
  refine Iff.trans ?_ (smul_right_injective A h2).eq_iff
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ha, hb, smul_smul,
    smul_sub, h1]
  constructor <;> intro h <;> linear_combination (norm := module) -h

end Pair

end Published5
