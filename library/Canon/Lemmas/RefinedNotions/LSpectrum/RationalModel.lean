import Canon.Lemmas.StableHomotopy.BasedSetModel
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The rationals as an algebra over the integers, among the based sets

In the smash structure of based sets the rationals, based at `0`, are an S-algebra under
multiplication, and `ℤ → ℚ` is a map of S-algebras. A based map out of `ℚ ∧ ℤ` that respects the
two actions of `ℤ` takes `(1/2, 2)` and `(1, 1)` to one point.
-/

open CategoryTheory CoordinateFree BasedSetModel

noncomputable section

namespace RefinedNotions.LSpectrum

/-- The based set `(ℚ, 0)`. -/
abbrev ratAlg : Alg := mkAlg ℚ 0

theorem ofCar_rat (q : ℚ) (h : q ≠ 0) : ofCar (M := ratAlg) q = some ⟨q, h⟩ := dif_neg h

/-- The product `ℚ ∧ ℚ → ℚ`, `(a, b) ↦ ab`. -/
def ratMul : smObj ratAlg ratAlg ⟶ ratAlg :=
  toMk _ (fun x => x.elim 0 fun p => p.1.1 * p.2.1) rfl

@[simp] theorem fn_ratMul_some (a b : Pt ratAlg) : fn ratMul (some (a, b)) = a.1 * b.1 := rfl

/-- The field `ℚ` (based at `0`) as an S-algebra over based sets. -/
def ratSAlgebra : pointedSmash.SAlgebra where
  carrier := ⟨ratAlg, isSModule ratAlg⟩
  unit := toMk sphere (fun x => x.elim 0 fun _ => 1) rfl
  mul := ratMul
  mul_assoc := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨a, b⟩, h⟩, c⟩
    · rfl
    · exact absurd rfl h
    · change fn ratMul (pair (ofCar (M := ratAlg) (a.1 * b.1)) (ofCar (M := ratAlg) c.1)) =
        fn ratMul (pair (ofCar (M := ratAlg) a.1) (ofCar (M := ratAlg) (b.1 * c.1)))
      rw [ofCar_rat _ (mul_ne_zero a.2 b.2), ofCar_rat _ (mul_ne_zero b.2 c.2), ofCar_val,
        ofCar_val, pair_some, pair_some, fn_ratMul_some, fn_ratMul_some, _root_.mul_assoc]
  unit_mul := hom_ext' fun x => by
    rcases x with _ | ⟨⟨_ | ⟨⟩, h⟩, m⟩
    · rfl
    · exact absurd rfl h
    · change fn ratMul (pair (ofCar (M := ratAlg) 1) (ofCar (M := ratAlg) m.1)) = m.1
      rw [ofCar_rat 1 one_ne_zero, ofCar_val, pair_some, fn_ratMul_some, one_mul]
  mul_unit := hom_ext' fun x => by
    rcases x with _ | ⟨m, ⟨_ | ⟨⟩, h⟩⟩
    · rfl
    · exact absurd rfl h
    · change fn ratMul (pair (ofCar (M := ratAlg) m.1) (ofCar (M := ratAlg) 1)) = m.1
      rw [ofCar_rat 1 one_ne_zero, ofCar_val, pair_some, fn_ratMul_some, mul_one]

/-- The ring map `ℤ → ℚ`, `n ↦ n`, as a map of based sets. -/
def intCast : intAlg ⟶ ratAlg := toMk intAlg (fun n : ℤ => (n : ℚ)) Int.cast_zero

theorem intCast_unit : intSAlgebra.unit ≫ intCast = ratSAlgebra.unit :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟩
    · exact Int.cast_zero
    · exact Int.cast_one

theorem intCast_mul : intSAlgebra.mul ≫ intCast =
    (pointedSmash.smash.map intCast).app intSAlgebra.carrier.obj ≫
      (pointedSmash.smash.obj ratSAlgebra.carrier.obj).map intCast ≫ ratSAlgebra.mul :=
  hom_ext' fun x => by
    rcases x with _ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    · exact Int.cast_zero
    · generalize_proofs
      revert a b
      change ∀ (a : ℤ) (ha : a ≠ 0) (b : ℤ) (hb : b ≠ 0), _
      intro a ha b hb
      have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
      have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
      change ((a * b : ℤ) : ℚ) = fn ratMul ((pair
        (ofCar (M := ratAlg) (a : ℚ)) (fo (𝟙 intAlg) ⟨b, hb⟩)).bind
          fun p => pair (fo (𝟙 ratAlg) p.1) (fo intCast p.2))
      rw [ofCar_rat _ ha', fo_id, pair_some, Option.bind_some, fo_id, fo_val]
      change _ = fn ratMul (pair _ (ofCar (M := ratAlg) (b : ℚ)))
      rw [ofCar_rat _ hb', pair_some, fn_ratMul_some, Int.cast_mul]

/-- The right action of `ℤ` on `ℚ` through `ℤ → ℚ` is `(q, n) ↦ q n`. -/
theorem fn_ratRightAct (q : Pt ratAlg) (n : Pt intAlg) :
    fn (smMap (𝟙 ratAlg) intCast ≫ ratMul) (some (q, n)) = q.1 * (n.1 : ℚ) := by
  change fn ratMul (pair (fo (𝟙 ratAlg) q) (ofCar (M := ratAlg) (n.1 : ℚ))) = _
  rw [ofCar_rat _ (Int.cast_ne_zero.2 n.2), fo_id, pair_some, fn_ratMul_some]

/-- The non-base point `1/2` of `(ℚ, 0)`. -/
def ratHalf : Pt ratAlg := ⟨(1 / 2 : ℚ), by norm_num⟩

/-- The non-base point `1` of `(ℚ, 0)`. -/
def ratOne : Pt ratAlg := ⟨(1 : ℚ), one_ne_zero⟩

/-- A based map out of `ℚ ∧ ℤ` that respects the two actions of `ℤ` takes `(1/2, 2)` and `(1, 1)`
to the same point: `(1/2 · 2) ⊗ 1 = 1/2 ⊗ (2 · 1)`. -/
theorem coeq_half_two {W : Alg} (k : smObj ratAlg intAlg ⟶ W)
    (hk : smMap (smMap (𝟙 ratAlg) intCast ≫ ratMul) (𝟙 intAlg) ≫ k =
      ((assocIso ratAlg intAlg intAlg).hom ≫ smMap (𝟙 ratAlg) intMul) ≫ k) :
    fn k (some (ratHalf, intTwo)) = fn k (some (ratOne, intOne)) := by
  have e1 : fn (smMap (smMap (𝟙 ratAlg) intCast ≫ ratMul) (𝟙 intAlg))
      (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne)) =
        some (ratOne, intOne) := by
    change pair (ofCar (fn (smMap (𝟙 ratAlg) intCast ≫ ratMul) (some (ratHalf, intTwo))))
      (fo (𝟙 intAlg) intOne) = _
    have h : ratHalf.1 * (intTwo.1 : ℚ) = 1 := by norm_num [ratHalf, intTwo]
    rw [fn_ratRightAct, h, fo_id, ofCar_rat 1 one_ne_zero, pair_some]
    rfl
  have e2 : fn ((assocIso ratAlg intAlg intAlg).hom ≫ smMap (𝟙 ratAlg) intMul)
      (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne)) =
        some (ratHalf, intTwo) := by
    change pair (fo (𝟙 ratAlg) ratHalf) (ofCar (fn intMul (some (intTwo, intOne)))) = _
    rw [fo_id, fn_intMul_some, ofCar_int _ (by norm_num [intTwo, intOne]), pair_some]
    congr 2
  have h : fn k (fn ((assocIso ratAlg intAlg intAlg).hom ≫ smMap (𝟙 ratAlg) intMul)
      (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne))) =
      fn k (fn (smMap (smMap (𝟙 ratAlg) intCast ≫ ratMul) (𝟙 intAlg))
        (some (⟨some (ratHalf, intTwo), Option.some_ne_none _⟩, intOne))) :=
    (congrFun (congrArg fn hk) _).symm
  rwa [e1, e2] at h

end RefinedNotions.LSpectrum
