import Canon.Lemmas.StableHomotopy.BasedSetModel
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# A noncommutative S-algebra of based sets

The free monoid on two letters with a zero adjoined is, based at `0`, an S-algebra in the model of
based sets whose product is not commutative.

* `wordSAlgebra`: the S-algebra.
* `wordSwap`: its product read backwards, `(a, b) ↦ b a`.
-/

open CategoryTheory CoordinateFree

open Classical

noncomputable section

namespace BasedSetModel

/-- The words on two letters with a zero adjoined, based at `0`. -/
abbrev wordAlg : Alg := mkAlg (WithZero (FreeMonoid Bool)) 0

/-- A nonzero word is a non-base point. -/
theorem ofCar_word (w : WithZero (FreeMonoid Bool)) (h : w ≠ 0) :
    ofCar (M := wordAlg) w = some ⟨w, h⟩ :=
  dif_neg h

/-- The unit `S⁰ → wordAlg`, at the empty word. -/
def wordUnit : sphere ⟶ wordAlg := toMk sphere (fun x => x.elim 0 fun _ => 1) rfl

/-- Concatenation, `(a, b) ↦ a b`. -/
def wordMul : smObj wordAlg wordAlg ⟶ wordAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

/-- Concatenation read backwards, `(a, b) ↦ b a`. -/
def wordSwap : smObj wordAlg wordAlg ⟶ wordAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.2.1 * p.1.1) rfl

/-- The value of `wordMul` at a pair. -/
@[simp] theorem fn_wordMul_some (a b : Pt wordAlg) : fn wordMul (some (a, b)) = a.1 * b.1 := rfl

/-- The value of `wordSwap` at a pair. -/
@[simp] theorem fn_wordSwap_some (a b : Pt wordAlg) : fn wordSwap (some (a, b)) = b.1 * a.1 := rfl

/-- The words with zero form an S-algebra under concatenation. -/
def wordSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨wordAlg, isSModule wordAlg⟩
  unit := wordUnit
  mul := wordMul
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn wordMul (pair (ofCar (M := wordAlg) (a.1 * b.1)) (ofCar (M := wordAlg) c.1)) =
        fn wordMul (pair (ofCar (M := wordAlg) a.1) (ofCar (M := wordAlg) (b.1 * c.1)))
      rw [ofCar_word _ (mul_ne_zero a.2 b.2), ofCar_word _ (mul_ne_zero b.2 c.2), ofCar_val,
        ofCar_val, pair_some, pair_some, fn_wordMul_some, fn_wordMul_some, _root_.mul_assoc]
  unit_mul := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
    · rfl
    · exact absurd rfl h
    · change fn wordMul (pair (ofCar (M := wordAlg) 1) (ofCar (M := wordAlg) m.1)) = m.1
      rw [ofCar_word 1 one_ne_zero, ofCar_val, pair_some, fn_wordMul_some, one_mul]
  mul_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn wordMul (pair (ofCar (M := wordAlg) m.1) (ofCar (M := wordAlg) 1)) = m.1
      rw [ofCar_word 1 one_ne_zero, ofCar_val, pair_some, fn_wordMul_some, mul_one]

/-- The one-letter word of `b`, as a non-base point. -/
def letter (b : Bool) : Pt wordAlg := ⟨(FreeMonoid.of b : FreeMonoid Bool), WithZero.coe_ne_zero⟩

/-- The two letters do not commute. -/
theorem letter_mul_ne : (letter true).1 * (letter false).1 ≠ (letter false).1 * (letter true).1 := by
  intro h
  change ((FreeMonoid.of true : FreeMonoid Bool) : WithZero (FreeMonoid Bool)) *
      ((FreeMonoid.of false : FreeMonoid Bool) : WithZero (FreeMonoid Bool)) =
    ((FreeMonoid.of false : FreeMonoid Bool) : WithZero (FreeMonoid Bool)) *
      ((FreeMonoid.of true : FreeMonoid Bool) : WithZero (FreeMonoid Bool)) at h
  rw [← WithZero.coe_mul, ← WithZero.coe_mul, WithZero.coe_inj] at h
  exact absurd (congrArg FreeMonoid.toList h) (by simp)

end BasedSetModel
