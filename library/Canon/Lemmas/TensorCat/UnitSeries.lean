/-
Invertible power series: the linear term, and two cocycles used as models.
-/
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Invertible power series and cocycles with values in them

* `TensorCat.UnitSeries.linearTerm`: the homomorphism `p ↦ p'(0) / p(0)` from the invertible
  power series to the additive group of the coefficient ring.
* `TensorCat.UnitSeries.onePlusX`: the invertible power series `1 + X`.
* `TensorCat.UnitSeries.cubeSeries`: the function `(a, b, c) ↦ (1 + X) ^ (a₁ b₂ c₃)` on triples
  of elements of `ℕ³` (written multiplicatively).  It satisfies the cocycle identity of an
  associativity constraint and is not of the form
  `m (b, c) * m (a, b c) / (m (a, b) * m (a b, c))`.
* `TensorCat.UnitSeries.signSeries`: the function on triples of elements of `ℤ/2` (written
  multiplicatively) with value `-1` at the triple of generators and `1` elsewhere; it
  satisfies the same cocycle identity.
-/

namespace TensorCat

namespace UnitSeries

open PowerSeries

variable {k : Type*} [CommRing k]

/-- The linear coefficient of a product of power series. -/
theorem coeff_one_mul (p q : PowerSeries k) :
    coeff 1 (p * q) = constantCoeff p * coeff 1 q + coeff 1 p * constantCoeff q := by
  rw [coeff_mul]
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [h, Finset.sum_pair (by decide)]
  simp

/-- The homomorphism `p ↦ p'(0) / p(0)` from the invertible power series to the additive
group of the coefficient ring. -/
noncomputable def linearTerm : (PowerSeries k)ˣ →* Multiplicative k where
  toFun u := Multiplicative.ofAdd
    (coeff 1 (u : PowerSeries k) * constantCoeff (↑u⁻¹ : PowerSeries k))
  map_one' := by simp
  map_mul' u v := by
    have hu : constantCoeff (u : PowerSeries k) * constantCoeff (↑u⁻¹ : PowerSeries k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hv : constantCoeff (v : PowerSeries k) * constantCoeff (↑v⁻¹ : PowerSeries k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [← ofAdd_add]
    congr 1
    rw [Units.val_mul, coeff_one_mul, mul_inv, Units.val_mul, map_mul]
    linear_combination
      (coeff 1 (v : PowerSeries k) * constantCoeff (↑v⁻¹ : PowerSeries k)) * hu +
        (coeff 1 (u : PowerSeries k) * constantCoeff (↑u⁻¹ : PowerSeries k)) * hv

/-- On power series with constant coefficient `1` the linear term is the linear
coefficient. -/
theorem toAdd_linearTerm (u : (PowerSeries k)ˣ)
    (h : constantCoeff (u : PowerSeries k) = 1) :
    Multiplicative.toAdd (linearTerm u) = coeff 1 (u : PowerSeries k) := by
  have h' : constantCoeff (↑u⁻¹ : PowerSeries k) = 1 := by
    have := congrArg constantCoeff (Units.mul_inv u)
    rwa [map_mul, h, one_mul, map_one] at this
  change coeff 1 (u : PowerSeries k) * constantCoeff (↑u⁻¹ : PowerSeries k) = _
  rw [h', mul_one]

variable (k) in
/-- The invertible power series `1 + X`. -/
noncomputable def onePlusX : (PowerSeries k)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp : IsUnit (constantCoeff (1 + X : PowerSeries k)))).unit

theorem val_onePlusX : (onePlusX k : PowerSeries k) = 1 + X := rfl

theorem constantCoeff_onePlusX : constantCoeff (onePlusX k : PowerSeries k) = 1 := by
  rw [val_onePlusX]
  simp

theorem toAdd_linearTerm_onePlusX : Multiplicative.toAdd (linearTerm (onePlusX k)) = 1 := by
  rw [toAdd_linearTerm _ constantCoeff_onePlusX, val_onePlusX]
  simp [coeff_one_X]

theorem toAdd_linearTerm_onePlusX_pow (n : ℕ) :
    Multiplicative.toAdd (linearTerm (onePlusX k ^ n)) = n := by
  rw [map_pow, toAdd_pow, toAdd_linearTerm_onePlusX]
  simp

theorem constantCoeff_onePlusX_pow (n : ℕ) :
    constantCoeff ((onePlusX k ^ n : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  rw [Units.val_pow_eq_pow_val, map_pow, constantCoeff_onePlusX, one_pow]

theorem val_onePlusX_pow (n : ℕ) :
    ((onePlusX k ^ n : (PowerSeries k)ˣ) : PowerSeries k) = (1 + X) ^ n := by
  rw [Units.val_pow_eq_pow_val, val_onePlusX]

/-! ### The cube cocycle on `ℕ³` -/

/-- The exponent `a₁ b₂ c₃` of the cube cocycle. -/
def cubeExp (x y z : Multiplicative (ℕ × ℕ × ℕ)) : ℕ :=
  (Multiplicative.toAdd x).1 * (Multiplicative.toAdd y).2.1 * (Multiplicative.toAdd z).2.2

variable (k) in
/-- The cube cocycle `(a, b, c) ↦ (1 + X) ^ (a₁ b₂ c₃)`. -/
noncomputable def cubeSeries (x y z : Multiplicative (ℕ × ℕ × ℕ)) : (PowerSeries k)ˣ :=
  onePlusX k ^ cubeExp x y z

theorem val_cubeSeries (x y z : Multiplicative (ℕ × ℕ × ℕ)) :
    (cubeSeries k x y z : PowerSeries k) = (1 + X) ^ cubeExp x y z :=
  val_onePlusX_pow _

theorem constantCoeff_cubeSeries (x y z : Multiplicative (ℕ × ℕ × ℕ)) :
    constantCoeff (cubeSeries k x y z : PowerSeries k) = 1 :=
  constantCoeff_onePlusX_pow _

/-- The cube cocycle satisfies the cocycle identity of an associativity constraint. -/
theorem cubeSeries_pentagon (w x y z : Multiplicative (ℕ × ℕ × ℕ)) :
    cubeSeries k w x y * cubeSeries k w (x * y) z * cubeSeries k x y z =
      cubeSeries k (w * x) y z * cubeSeries k w x (y * z) := by
  unfold cubeSeries
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  simp only [cubeExp, toAdd_mul, Prod.fst_add, Prod.snd_add]
  ring

/-- The cube cocycle is trivial when the middle argument is the unit. -/
theorem cubeSeries_one_mid (x y : Multiplicative (ℕ × ℕ × ℕ)) : cubeSeries k x 1 y = 1 := by
  unfold cubeSeries
  have : cubeExp x 1 y = 0 := by simp [cubeExp]
  rw [this, pow_zero]

/-- The cube cocycle is not a coboundary. -/
theorem cubeSeries_not_coboundary [Nontrivial k]
    (m : Multiplicative (ℕ × ℕ × ℕ) → Multiplicative (ℕ × ℕ × ℕ) → (PowerSeries k)ˣ)
    (h : ∀ x y z, m x y * m (x * y) z * cubeSeries k x y z = m y z * m x (y * z)) : False := by
  have key : ∀ x y z, Multiplicative.toAdd (linearTerm (m x y)) +
      Multiplicative.toAdd (linearTerm (m (x * y) z)) + (cubeExp x y z : k) =
      Multiplicative.toAdd (linearTerm (m y z)) +
        Multiplicative.toAdd (linearTerm (m x (y * z))) := by
    intro x y z
    have h1 := congrArg (fun u => Multiplicative.toAdd (linearTerm u)) (h x y z)
    simp only [map_mul, toAdd_mul] at h1
    rw [← h1]
    unfold cubeSeries
    rw [toAdd_linearTerm_onePlusX_pow]
  have h123 := key (Multiplicative.ofAdd (1, 0, 0)) (Multiplicative.ofAdd (0, 1, 0))
    (Multiplicative.ofAdd (0, 0, 1))
  have h132 := key (Multiplicative.ofAdd (1, 0, 0)) (Multiplicative.ofAdd (0, 0, 1))
    (Multiplicative.ofAdd (0, 1, 0))
  have h213 := key (Multiplicative.ofAdd (0, 1, 0)) (Multiplicative.ofAdd (1, 0, 0))
    (Multiplicative.ofAdd (0, 0, 1))
  have h231 := key (Multiplicative.ofAdd (0, 1, 0)) (Multiplicative.ofAdd (0, 0, 1))
    (Multiplicative.ofAdd (1, 0, 0))
  have h312 := key (Multiplicative.ofAdd (0, 0, 1)) (Multiplicative.ofAdd (1, 0, 0))
    (Multiplicative.ofAdd (0, 1, 0))
  have h321 := key (Multiplicative.ofAdd (0, 0, 1)) (Multiplicative.ofAdd (0, 1, 0))
    (Multiplicative.ofAdd (1, 0, 0))
  have c21 : (Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ), (0 : ℕ)) : Multiplicative (ℕ × ℕ × ℕ)) *
      Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ), (0 : ℕ)) =
      Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ), (0 : ℕ)) *
        Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ), (0 : ℕ)) := mul_comm _ _
  have c31 : (Multiplicative.ofAdd ((0 : ℕ), (0 : ℕ), (1 : ℕ)) : Multiplicative (ℕ × ℕ × ℕ)) *
      Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ), (0 : ℕ)) =
      Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ), (0 : ℕ)) *
        Multiplicative.ofAdd ((0 : ℕ), (0 : ℕ), (1 : ℕ)) := mul_comm _ _
  have c32 : (Multiplicative.ofAdd ((0 : ℕ), (0 : ℕ), (1 : ℕ)) : Multiplicative (ℕ × ℕ × ℕ)) *
      Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ), (0 : ℕ)) =
      Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ), (0 : ℕ)) *
        Multiplicative.ofAdd ((0 : ℕ), (0 : ℕ), (1 : ℕ)) := mul_comm _ _
  rw [c21] at h213 h321
  rw [c31] at h231 h312
  rw [c32] at h132 h321
  simp only [cubeExp, toAdd_ofAdd, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
    add_zero] at h123 h132 h213 h231 h312 h321
  have : (1 : k) = 0 := by linear_combination h123 - h132 - h213 + h231 + h312 - h321
  exact one_ne_zero this

/-! ### The sign cocycle on `ℤ/2` -/

/-- The sign cocycle with values in the units of `ℤ`: `-1` at the triple of generators of
`ℤ/2`, and `1` elsewhere. -/
def signUnit (x y z : Multiplicative (ZMod 2)) : ℤˣ :=
  if x = Multiplicative.ofAdd 1 ∧ y = Multiplicative.ofAdd 1 ∧ z = Multiplicative.ofAdd 1
  then -1 else 1

theorem signUnit_pentagon : ∀ w x y z : Multiplicative (ZMod 2),
    signUnit w x y * signUnit w (x * y) z * signUnit x y z =
      signUnit (w * x) y z * signUnit w x (y * z) := by
  decide

theorem signUnit_one_mid : ∀ x y : Multiplicative (ZMod 2), signUnit x 1 y = 1 := by
  decide

variable (k) in
/-- The sign cocycle with values in the invertible power series. -/
noncomputable def signSeries (x y z : Multiplicative (ZMod 2)) : (PowerSeries k)ˣ :=
  Units.map (Int.castRingHom (PowerSeries k)).toMonoidHom (signUnit x y z)

/-- The sign cocycle satisfies the cocycle identity of an associativity constraint. -/
theorem signSeries_pentagon (w x y z : Multiplicative (ZMod 2)) :
    signSeries k w x y * signSeries k w (x * y) z * signSeries k x y z =
      signSeries k (w * x) y z * signSeries k w x (y * z) := by
  unfold signSeries
  rw [← map_mul, ← map_mul, ← map_mul, signUnit_pentagon]

/-- The sign cocycle is trivial when the middle argument is the unit. -/
theorem signSeries_one_mid (x y : Multiplicative (ZMod 2)) : signSeries k x 1 y = 1 := by
  unfold signSeries
  rw [signUnit_one_mid, map_one]

/-- The value of the sign cocycle at the triple of generators is the constant series `-1`. -/
theorem val_signSeries_generator :
    (signSeries k (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) :
      PowerSeries k) = -1 := by
  have h : signUnit (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      = -1 := by decide
  unfold signSeries
  rw [h]
  simp

end UnitSeries

end TensorCat
