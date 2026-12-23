/-
Automorphisms of the identity functor of lines labelled by the integers.
-/
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Lines labelled by the integers

* `TensorCat.Gauging.autLines`: the lines labelled by the integers, all in degree `1`, with the
  automorphisms of the group of labels acting by relabelling.
* `TensorCat.Gauging.doubledLines k ε`: the lines with the line of label `a` in degree `2 a` and
  braiding `ε ^ (a * b)`.
* `TensorCat.Gauging.twoPow`: the monoidal automorphism `2 ^ a` of the identity functor.
* `TensorCat.Gauging.twoConst`: the automorphism `2` of the identity functor, which is not
  monoidal.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.Gauging

/-- The lines labelled by the integers, all in degree `1`, with the automorphisms of the group
of labels acting by relabelling. -/
def autLines : BraidedGCrossed ℚ (MulAut (Multiplicative ℤ)) (PointedSkel ℚ (Multiplicative ℤ)) :=
  PointedSkel.crossed 1 (MonoidHom.id _) (fun _ _ => 1) (fun g a => by simp)
    (fun a b => by simp [mul_comm]) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => rfl)

/-- The lines labelled by the integers, the line of label `a` in degree `2 a`, with trivial action
and braiding `ε ^ (a * b)`. -/
def doubledLines (k : Type*) [Field k] (ε : kˣ) :
    BraidedGCrossed k (Multiplicative ℤ) (PointedSkel k (Multiplicative ℤ)) :=
  PointedSkel.crossed (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) 1
    (fun a b => ε ^ (a.toAdd * b.toAdd))
    (fun g a => by simp) (fun a b => by simp [mul_comm])
    (fun a b b' => by simp [mul_add, zpow_add]) (fun a a' b => by simp [add_mul, zpow_add])
    (fun _ _ _ => rfl)

/-- The automorphism `2 ^ a` of the line of label `a`. -/
def twoPow : 𝟭 (PointedSkel ℚ (Multiplicative ℤ)) ≅ 𝟭 (PointedSkel ℚ (Multiplicative ℤ)) :=
  PointedSkel.natIsoOfScalars (fun _ => rfl)
    (fun X => Units.mk0 (2 : ℚ) two_ne_zero ^ X.as.toAdd) (fun {X Y} f => by
      by_cases h : X.as = Y.as
      · simp [h, mul_comm]
      · simp [PointedSkel.val_eq_zero f h])

/-- The automorphism `2 ^ a` is monoidal. -/
theorem twoPow_isMonoidal : NatTrans.IsMonoidal twoPow.hom where
  unit := PointedSkel.hom_ext (by
    change (1 : ℚ) * ((Units.mk0 (2 : ℚ) two_ne_zero ^ (0 : ℤ) : ℚˣ) : ℚ) = 1
    simp)
  tensor X Y := PointedSkel.hom_ext (by
    change (1 : ℚ) * ((Units.mk0 (2 : ℚ) two_ne_zero ^ (X.as.toAdd + Y.as.toAdd) : ℚˣ) : ℚ) =
      (((Units.mk0 (2 : ℚ) two_ne_zero ^ X.as.toAdd : ℚˣ) : ℚ) *
        ((Units.mk0 (2 : ℚ) two_ne_zero ^ Y.as.toAdd : ℚˣ) : ℚ)) * 1
    rw [zpow_add, Units.val_mul, one_mul, mul_one])

/-- The automorphism `2` of every line. -/
def twoConst : 𝟭 (PointedSkel ℚ (Multiplicative ℤ)) ≅ 𝟭 (PointedSkel ℚ (Multiplicative ℤ)) :=
  PointedSkel.natIsoOfScalars (fun _ => rfl) (fun _ => Units.mk0 (2 : ℚ) two_ne_zero)
    fun f => mul_comm _ _

end TensorCat.Gauging
