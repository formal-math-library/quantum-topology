import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A finite Fourier problem modulo eleven

Let `ψ` be a primitive additive character of `ZMod 11` with complex values and let `φ` be a
non-negative real function on `ZMod 11`, not zero, that vanishes away from the nonzero squares
and satisfies

`(∑ y, φ y * ψ (y / u)) ^ 2 = ψ (-4 * u) * φ (u ^ 2)` for all `u ≠ 0`.

Then `11 * φ (v ^ 2) = 2 - ψ (4 * v) - ψ (-(4 * v))` for all `v`
(`ZMod.eleven_fourier_addChar`, and `ZMod.eleven_fourier` for the character `y ↦ ζ ^ y.val` of
a primitive eleventh root of unity `ζ`).  This is the arithmetic core of the classification of
the modular data of rank five whose Galois group moves the unit through all labels: there `φ`
is the first row of the square of `S / D`, carried to the squares modulo eleven by the twists,
and the equation is an entry of the relation `(s t)³ = 1` together with Galois symmetry.

The proof is a computation with the Fourier transform on `ZMod 11`.  Write `χ` for the
quadratic character and `𝔤` for its Gauss sum, so that `𝔤 ^ 2 = -11`.

* The numbers `b g = (∑ y, φ y * ψ (y / g)) * ψ (2 * g)` have the squares `φ (g ^ 2) ≥ 0`, so
  they are real, and complex conjugation exchanges `b g` and `b (-g)`: the function `b` is
  even, and `o = χ * b` is odd with `o v ^ 2 = φ (v ^ 2)`.
* The hypothesis becomes `∑ v, o v ^ 2 * ψ (v ^ 2 / x) = 2 * χ x * o x * ψ (-(2 * x))` for
  `x ≠ 0`.  Expanding `o` in characters, `11 * o v = ∑ j, a j * ψ (j * v)`, and summing the
  quadratic Gauss sums (`sum_quadratic`) turns this into
  `𝔤 * ∑ s, (a ⋆ a) s * ψ (-(s ^ 2 / 4) * x) = 22 * ∑ j, a j * ψ ((j - 2) * x)`, where `a ⋆ a`
  is the convolution square.
* A function whose Fourier transform vanishes away from zero is constant
  (`const_of_sum_eq_zero`): the numbers `22 * a (e + 2) - 𝔤 * ∑ s with s ^ 2 = -(4 * e), (a ⋆ a) s`
  do not depend on `e`.  For `e` a nonzero square the sum is empty, and `a 0 = 0` as `a` is
  odd, so all these numbers vanish, and `a` vanishes away from `±1`, `±2`.  The equations for
  `e = 6`, `8` and `0` then give `a 1 = 0` and `a 2 = 0` or `a 2 = 𝔤` (`core`).
-/

open Finset

namespace ZMod

namespace ElevenFourier

/-- Eleven is a prime number. -/
private theorem fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

attribute [local instance] fact_prime_eleven

/-- The quadratic character modulo eleven, with complex values. -/
noncomputable def χ : MulChar (ZMod 11) ℂ :=
  (quadraticChar (ZMod 11)).ringHomComp (Int.castRingHom ℂ)

/-- The quadratic Gauss sum of an additive character modulo eleven. -/
noncomputable def 𝔤 (ψ : AddChar (ZMod 11) ℂ) : ℂ :=
  gaussSum χ ψ

variable {ψ : AddChar (ZMod 11) ℂ}

/-- Orthogonality of the characters of `ZMod 11`. -/
theorem sum_char_mul (hψ : ψ.IsPrimitive) (e : ZMod 11) :
    ∑ x, ψ (e * x) = if e = 0 then 11 else 0 := by
  have := AddChar.sum_mulShift e hψ
  simp only [mul_comm _ e, ZMod.card] at this
  rw [this]
  norm_num

/-- Fourier inversion on `ZMod 11`. -/
theorem inversion (hψ : ψ.IsPrimitive) (f : ZMod 11 → ℂ) (v : ZMod 11) :
    ∑ j, (∑ w, f w * ψ (-(j * w))) * ψ (j * v) = 11 * f v := by
  have h1 : ∀ j, (∑ w, f w * ψ (-(j * w))) * ψ (j * v) = ∑ w, f w * ψ ((v - w) * j) := by
    intro j
    rw [Finset.sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_char_mul hψ, sub_eq_zero]
  simp [mul_comm]

/-- A function on `ZMod 11` whose Fourier transform vanishes away from zero is constant. -/
theorem const_of_sum_eq_zero (hψ : ψ.IsPrimitive) (c : ZMod 11 → ℂ)
    (hc : ∀ x, x ≠ 0 → ∑ e, c e * ψ (e * x) = 0) (e : ZMod 11) : 11 * c e = ∑ e', c e' := by
  have h1 : ∑ x, ψ (-(e * x)) * ∑ e', c e' * ψ (e' * x) = 11 * c e := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ e' x, ψ (-(e * x)) * (c e' * ψ (e' * x)) = c e' * ψ ((e' - e) * x) := by
      intro e' x
      rw [mul_left_comm, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [this, ← mul_sum, sum_char_mul hψ, sub_eq_zero]
    simp [mul_comm]
  rw [← h1, sum_eq_single 0]
  · simp
  · intro x _ hx
    rw [hc x hx, mul_zero]
  · simp

/-- The value of `χ` is the value of the quadratic character modulo eleven, as a complex number. -/
theorem χ_apply (v : ZMod 11) : χ v = (quadraticChar (ZMod 11) v : ℂ) :=
  rfl

/-- The quadratic character modulo eleven vanishes at `0`. -/
theorem χ_zero : χ 0 = 0 := by
  rw [χ_apply, MulChar.map_zero, Int.cast_zero]

/-- The characteristic of `ZMod 11` is not two. -/
theorem ringChar_ne_two : ringChar (ZMod 11) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

/-- The square of the quadratic character modulo eleven is `1` at every `v ≠ 0`. -/
theorem χ_sq {v : ZMod 11} (hv : v ≠ 0) : χ v ^ 2 = 1 := by
  rw [χ_apply]
  exact_mod_cast quadraticChar_sq_one hv

/-- The quadratic character modulo eleven is `-1` at `-1`. -/
theorem χ_neg_one : χ (-1) = -1 := by
  rw [χ_apply, show quadraticChar (ZMod 11) (-1) = -1 from by decide]
  norm_num

/-- The quadratic character modulo eleven is odd: `χ (-v) = -χ v`. -/
theorem χ_neg (v : ZMod 11) : χ (-v) = -χ v := by
  rw [← neg_one_mul, map_mul, χ_neg_one, neg_one_mul]

/-- The quadratic character modulo eleven has the same value at `v` and at `v⁻¹`. -/
theorem χ_inv (v : ZMod 11) : χ v⁻¹ = χ v := by
  by_cases hv : v = 0
  · simp [hv]
  · have h1 : χ v⁻¹ * χ v = 1 := by rw [← map_mul, inv_mul_cancel₀ hv, map_one]
    have h2 := χ_sq hv
    have h3 : χ v ≠ 0 := fun h => by
      rw [h] at h2
      norm_num at h2
    apply mul_right_cancel₀ h3
    rw [h1, ← sq, h2]

/-- The quadratic character modulo eleven is `1` at every square other than `0`. -/
theorem χ_of_isSquare {y : ZMod 11} (hy : y ≠ 0) (h : IsSquare y) : χ y = 1 := by
  rw [χ_apply, (quadraticChar_one_iff_isSquare hy).mpr h]
  norm_num

/-- A sum over the squares of `ZMod 11` is a sum over `ZMod 11`, weighted by the number of
square roots. -/
theorem sum_sq (f : ZMod 11 → ℂ) : ∑ v : ZMod 11, f (v ^ 2) = ∑ y, (1 + χ y) * f y := by
  rw [← sum_fiberwise univ (fun v : ZMod 11 => v ^ 2) fun v => f (v ^ 2)]
  refine sum_congr rfl fun y _ => ?_
  have h1 : ∑ v ∈ univ with v ^ 2 = y, f (v ^ 2) = ∑ v ∈ univ with v ^ 2 = y, f y :=
    sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  rw [h1, sum_const, nsmul_eq_mul, χ_apply]
  have h2 := quadraticChar_card_sqrts ringChar_ne_two y
  have h3 : {x : ZMod 11 | x ^ 2 = y}.toFinset = univ.filter fun v : ZMod 11 => v ^ 2 = y := by
    ext v
    simp
  rw [h3] at h2
  have h4 : ((#(univ.filter fun v : ZMod 11 => v ^ 2 = y) : ℕ) : ℂ) =
      ((quadraticChar (ZMod 11) y + 1 : ℤ) : ℂ) := by
    rw [← h2]
    norm_cast
  rw [h4]
  push_cast
  ring

/-- The square of the quadratic Gauss sum modulo eleven is `-11`. -/
theorem 𝔤_sq (hψ : ψ.IsPrimitive) : 𝔤 ψ ^ 2 = -11 := by
  have h1 : χ ≠ 1 := by
    intro h
    have := χ_neg_one
    rw [h, MulChar.one_apply isUnit_one.neg] at this
    norm_num at this
  have h2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod 11)).comp _
  have := gaussSum_sq h1 h2 hψ
  rw [χ_neg_one, ZMod.card] at this
  rw [𝔤, this]
  norm_num

/-- The quadratic Gauss sum of a multiple of the character. -/
theorem sum_χ_mul (ψ : AddChar (ZMod 11) ℂ) {h : ZMod 11} (hh : h ≠ 0) :
    ∑ y, χ y * ψ (h * y) = χ h * 𝔤 ψ := by
  have h1 := gaussSum_mulShift χ ψ (Units.mk0 h hh)
  simp only [gaussSum, AddChar.mulShift_apply, Units.val_mk0] at h1
  rw [𝔤, gaussSum, ← h1, ← mul_assoc, ← sq, χ_sq hh, one_mul]

/-- The Gauss sum of a quadratic polynomial. -/
theorem sum_quadratic (hψ : ψ.IsPrimitive) {h : ZMod 11} (hh : h ≠ 0) (k : ZMod 11) :
    ∑ v, ψ (h * v ^ 2 + k * v) = χ h * 𝔤 ψ * ψ (-(k ^ 2 / (4 * h))) := by
  have h4 : (4 : ZMod 11) ≠ 0 := by decide
  have h2 : (2 : ZMod 11) ≠ 0 := by decide
  have h1 : ∀ v, ψ (h * v ^ 2 + k * v) =
      ψ (-(k ^ 2 / (4 * h))) * ψ (h * (v + k / (2 * h)) ^ 2) := by
    intro v
    rw [← AddChar.map_add_eq_mul]
    congr 1
    field_simp
    ring
  simp_rw [h1, ← mul_sum]
  have h3 : ∑ v, ψ (h * (v + k / (2 * h)) ^ 2) = ∑ w, ψ (h * w ^ 2) :=
    Fintype.sum_equiv (Equiv.addRight (k / (2 * h))) _ _ fun v => rfl
  rw [h3, sum_sq fun y => ψ (h * y)]
  simp_rw [add_mul, one_mul]
  rw [sum_add_distrib, sum_χ_mul ψ hh, sum_char_mul hψ, if_neg hh, zero_add]
  ring

/-- A sum over `ZMod 11`, term by term. -/
theorem sum_eleven (f : ZMod 11 → ℂ) :
    ∑ j, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  rw [show (univ : Finset (ZMod 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} from by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

/-- The Fourier problem for an odd function: an odd function `o` on `ZMod 11` with
`∑ v, o v ^ 2 * ψ (v ^ 2 / x) = 2 * χ x * o x * ψ (-(2 * x))` for all `x ≠ 0` is zero or the
function `v ↦ 𝔤 * (ψ (2 * v) - ψ (-(2 * v))) / 11`. -/
theorem core (hψ : ψ.IsPrimitive) (o : ZMod 11 → ℂ) (hodd : ∀ v, o (-v) = -o v)
    (hst : ∀ x, x ≠ 0 →
      ∑ v, o v ^ 2 * ψ (x⁻¹ * v ^ 2) = 2 * χ x * o x * ψ (-(2 * x))) :
    (∀ v, o v = 0) ∨ ∀ v, 11 * o v = 𝔤 ψ * (ψ (2 * v) - ψ (-(2 * v))) := by
  -- the Fourier transform `a` of `o`, and its convolution square `cv`
  set a : ZMod 11 → ℂ := fun j => ∑ v, o v * ψ (-(j * v)) with ha
  have ha_odd : ∀ j, a (-j) = -a j := by
    intro j
    simp only [ha]
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun v => ?_
    simp [hodd]
  have ha0 : a 0 = 0 := by
    have := ha_odd 0
    rw [neg_zero] at this
    linear_combination this / 2
  have hinv : ∀ v, 11 * o v = ∑ j, a j * ψ (j * v) := fun v => (inversion hψ o v).symm
  set cv : ZMod 11 → ℂ := fun s => ∑ j, a j * a (s - j) with hcv
  have hsq : ∀ v, (11 * o v) ^ 2 = ∑ s, cv s * ψ (s * v) := by
    intro v
    rw [hinv, sq, Finset.sum_mul_sum]
    have : ∀ i, ∑ j, a i * ψ (i * v) * (a j * ψ (j * v)) =
        ∑ s, a i * a (s - i) * ψ (s * v) := by
      intro i
      refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun j => ?_
      simp only [Equiv.coe_addLeft, add_sub_cancel_left]
      rw [add_mul, AddChar.map_add_eq_mul]
      ring
    simp_rw [this]
    rw [sum_comm]
    simp_rw [hcv, Finset.sum_mul]
  -- the equation on the Fourier side
  have hss : ∀ x, x ≠ 0 →
      𝔤 ψ * ∑ s, cv s * ψ (-(s ^ 2 / 4) * x) = 22 * ∑ j, a j * ψ ((j - 2) * x) := by
    intro x hx
    have hχ : χ x ≠ 0 := fun h => by
      have := χ_sq hx
      rw [h] at this
      norm_num at this
    apply mul_left_cancel₀ hχ
    have hL : ∑ v, (11 * o v) ^ 2 * ψ (x⁻¹ * v ^ 2) =
        χ x * (𝔤 ψ * ∑ s, cv s * ψ (-(s ^ 2 / 4) * x)) := by
      simp_rw [hsq, Finset.sum_mul]
      rw [sum_comm]
      have : ∀ s, ∑ v, cv s * ψ (s * v) * ψ (x⁻¹ * v ^ 2) =
          cv s * (χ x * 𝔤 ψ * ψ (-(s ^ 2 / 4) * x)) := by
        intro s
        have h4 : (4 : ZMod 11) ≠ 0 := by decide
        have hq := sum_quadratic hψ (inv_ne_zero hx) s
        rw [χ_inv,
          show -(s ^ 2 / (4 * x⁻¹)) = -(s ^ 2 / 4) * x from by field_simp] at hq
        rw [← hq, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul, add_comm]
      simp_rw [this, mul_sum]
      refine sum_congr rfl fun s _ => by ring
    have hR : ∑ v, (11 * o v) ^ 2 * ψ (x⁻¹ * v ^ 2) =
        χ x * (22 * ∑ j, a j * ψ ((j - 2) * x)) := by
      have h1 : ∑ v, (11 * o v) ^ 2 * ψ (x⁻¹ * v ^ 2) =
          121 * ∑ v, o v ^ 2 * ψ (x⁻¹ * v ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun v _ => by ring
      rw [h1, hst x hx]
      have h2 : ∑ j, a j * ψ ((j - 2) * x) = (∑ j, a j * ψ (j * x)) * ψ (-(2 * x)) := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      rw [h2, ← hinv]
      ring
    rw [← hL, hR]
  -- the coefficients of the equation do not depend on the frequency
  set c : ZMod 11 → ℂ := fun e =>
    22 * a (e + 2) - 𝔤 ψ * ∑ s, if s ^ 2 = -(4 * e) then cv s else 0 with hc
  have hc0 : ∀ x, x ≠ 0 → ∑ e, c e * ψ (e * x) = 0 := by
    intro x hx
    simp only [hc, sub_mul, sum_sub_distrib]
    have h1 : ∑ e, 22 * a (e + 2) * ψ (e * x) = 22 * ∑ j, a j * ψ ((j - 2) * x) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight 2) _ _ fun e => ?_
      simp [mul_assoc]
    have h2 : ∑ e, 𝔤 ψ * (∑ s, if s ^ 2 = -(4 * e) then cv s else 0) * ψ (e * x) =
        𝔤 ψ * ∑ s, cv s * ψ (-(s ^ 2 / 4) * x) := by
      simp_rw [mul_assoc, ← mul_sum, Finset.sum_mul]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      have h4 : (4 : ZMod 11) ≠ 0 := by decide
      have hiff : ∀ e : ZMod 11, s ^ 2 = -(4 * e) ↔ e = -(s ^ 2 / 4) := fun e =>
        ⟨fun h => by rw [h]; field_simp, fun h => by rw [h]; field_simp⟩
      simp [ite_mul, hiff]
    rw [h1, h2, hss x hx, sub_self]
  have hK := const_of_sum_eq_zero hψ c hc0
  -- at the nonzero squares the quadratic term is empty
  have hempty : ∀ e ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), ∀ s : ZMod 11, s ^ 2 ≠ -(4 * e) := by
    decide
  have hc_sq : ∀ e ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)), c e = 22 * a (e + 2) := by
    intro e he
    simp only [hc]
    rw [sum_eq_zero fun s _ => if_neg (hempty e he s), mul_zero, sub_zero]
  have hK0 : ∑ e', c e' = 0 := by
    rw [← hK 9, hc_sq 9 (by decide), show (9 : ZMod 11) + 2 = 0 from by decide, ha0]
    ring
  have hc_zero : ∀ e, c e = 0 := by
    intro e
    have := hK e
    rw [hK0] at this
    simpa using this
  have a3 : a 3 = 0 := by
    have := hc_sq 1 (by decide)
    rw [hc_zero, show (1 : ZMod 11) + 2 = 3 from by decide] at this
    simpa using this.symm
  have a5 : a 5 = 0 := by
    have := hc_sq 3 (by decide)
    rw [hc_zero, show (3 : ZMod 11) + 2 = 5 from by decide] at this
    simpa using this.symm
  have a6 : a 6 = 0 := by
    have := hc_sq 4 (by decide)
    rw [hc_zero, show (4 : ZMod 11) + 2 = 6 from by decide] at this
    simpa using this.symm
  have a7 : a 7 = 0 := by
    have := hc_sq 5 (by decide)
    rw [hc_zero, show (5 : ZMod 11) + 2 = 7 from by decide] at this
    simpa using this.symm
  have a8 : a 8 = 0 := by rw [show (8 : ZMod 11) = -3 from by decide, ha_odd, a3, neg_zero]
  have a4 : a 4 = 0 := by rw [show (4 : ZMod 11) = -7 from by decide, ha_odd, a7, neg_zero]
  have a10 : a 10 = -a 1 := by rw [show (10 : ZMod 11) = -1 from by decide, ha_odd]
  have a9 : a 9 = -a 2 := by rw [show (9 : ZMod 11) = -2 from by decide, ha_odd]
  -- the convolution square of a function supported at `±1`, `±2`
  have cv0 : cv 0 = -2 * a 1 ^ 2 - 2 * a 2 ^ 2 := by
    simp only [hcv, sum_eleven]
    change a 0 * a 0 + a 1 * a 10 + a 2 * a 9 + a 3 * a 8 + a 4 * a 7 + a 5 * a 6 + a 6 * a 5 +
      a 7 * a 4 + a 8 * a 3 + a 9 * a 2 + a 10 * a 1 = _
    rw [ha0, a3, a4, a5, a6, a7, a8, a9, a10]
    ring
  have cv3 : cv 3 = 2 * a 1 * a 2 := by
    simp only [hcv, sum_eleven]
    change a 0 * a 3 + a 1 * a 2 + a 2 * a 1 + a 3 * a 0 + a 4 * a 10 + a 5 * a 9 + a 6 * a 8 +
      a 7 * a 7 + a 8 * a 6 + a 9 * a 5 + a 10 * a 4 = _
    rw [ha0, a3, a4, a5, a6, a7, a8, a9, a10]
    ring
  have cv8 : cv 8 = 2 * a 1 * a 2 := by
    simp only [hcv, sum_eleven]
    change a 0 * a 8 + a 1 * a 7 + a 2 * a 6 + a 3 * a 5 + a 4 * a 4 + a 5 * a 3 + a 6 * a 2 +
      a 7 * a 1 + a 8 * a 0 + a 9 * a 10 + a 10 * a 9 = _
    rw [ha0, a3, a4, a5, a6, a7, a8, a9, a10]
    ring
  have cv1 : cv 1 = -2 * a 1 * a 2 := by
    simp only [hcv, sum_eleven]
    change a 0 * a 1 + a 1 * a 0 + a 2 * a 10 + a 3 * a 9 + a 4 * a 8 + a 5 * a 7 + a 6 * a 6 +
      a 7 * a 5 + a 8 * a 4 + a 9 * a 3 + a 10 * a 2 = _
    rw [ha0, a3, a4, a5, a6, a7, a8, a9, a10]
    ring
  have cv10 : cv 10 = -2 * a 1 * a 2 := by
    simp only [hcv, sum_eleven]
    change a 0 * a 10 + a 1 * a 9 + a 2 * a 8 + a 3 * a 7 + a 4 * a 6 + a 5 * a 5 + a 6 * a 4 +
      a 7 * a 3 + a 8 * a 2 + a 9 * a 1 + a 10 * a 0 = _
    rw [ha0, a3, a4, a5, a6, a7, a8, a9, a10]
    ring
  have hg2 := 𝔤_sq hψ
  have hg : 𝔤 ψ ≠ 0 := fun h => by
    rw [h] at hg2
    norm_num at hg2
  -- the equations at the frequencies `6`, `8` and `0`
  have e6 : a 1 * a 2 = 0 := by
    have := hc_zero 6
    simp only [hc] at this
    rw [← sum_filter, show (univ.filter fun s : ZMod 11 => s ^ 2 = -(4 * 6)) = {3, 8}
      from by decide, sum_pair (by decide), cv3, cv8, show (6 : ZMod 11) + 2 = 8 from by decide,
      a8] at this
    have h : 𝔤 ψ * (a 1 * a 2) = 0 := by linear_combination -this / 4
    exact (mul_eq_zero.mp h).resolve_left hg
  have e8 : a 1 = 0 := by
    have := hc_zero 8
    simp only [hc] at this
    rw [← sum_filter, show (univ.filter fun s : ZMod 11 => s ^ 2 = -(4 * 8)) = {1, 10}
      from by decide, sum_pair (by decide), cv1, cv10, show (8 : ZMod 11) + 2 = 10 from by decide,
      a10] at this
    linear_combination -this / 22 + 2 / 11 * 𝔤 ψ * e6
  have e0 : a 2 * (11 + 𝔤 ψ * a 2) = 0 := by
    have := hc_zero 0
    simp only [hc] at this
    rw [← sum_filter, show (univ.filter fun s : ZMod 11 => s ^ 2 = -(4 * 0)) = {0}
      from by decide, sum_singleton, cv0, show (0 : ZMod 11) + 2 = 2 from by decide, e8] at this
    linear_combination this / 2
  have hfin : ∀ v, 11 * o v = a 2 * (ψ (2 * v) - ψ (-(2 * v))) := by
    intro v
    rw [hinv, sum_eleven, ha0, e8, a3, a4, a5, a6, a7, a8, a9, a10, e8,
      show (9 : ZMod 11) * v = -(2 * v) from by rw [show (9 : ZMod 11) = -2 from by decide]; ring]
    ring
  rcases mul_eq_zero.mp e0 with h | h
  · left
    intro v
    have := hfin v
    rw [h, zero_mul] at this
    simpa using this
  · right
    intro v
    have h2 : a 2 = 𝔤 ψ := by
      apply mul_left_cancel₀ hg
      linear_combination h - hg2
    rw [hfin, h2]

/-- The Fourier problem modulo eleven, with the prime eleven as a local instance. -/
theorem main (hψ : ψ.IsPrimitive) {φ : ZMod 11 → ℝ}
    (h0 : ∀ y, ¬ IsSquare y → φ y = 0) (hz : φ 0 = 0) (hnn : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0)
    (hP : ∀ u : ZMod 11, u ≠ 0 →
      (∑ y, (φ y : ℂ) * ψ (y / u)) ^ 2 = ψ (-4 * u) * φ (u ^ 2)) (v : ZMod 11) :
    (11 : ℂ) * φ (v ^ 2) = 2 - ψ (4 * v) - ψ (-(4 * v)) := by
  set F : ZMod 11 → ℂ := fun h => ∑ y, (φ y : ℂ) * ψ (y * h) with hF
  set b : ZMod 11 → ℂ := fun g => F g⁻¹ * ψ (2 * g) with hb
  have hconjψ : ∀ x, (starRingEnd ℂ) (ψ x) = ψ (-x) := fun x => by
    rw [AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; norm_num), AddChar.inv_apply]
  -- the numbers `b g` are real, and `b` is even
  have hb2 : ∀ g, g ≠ 0 → b g ^ 2 = φ (g ^ 2) := by
    intro g hg
    have h1 := hP g hg
    simp only [div_eq_mul_inv] at h1
    have h2 : ψ (-4 * g) * ψ (2 * g) ^ 2 = 1 := by
      rw [sq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one ψ]
      congr 1
      ring
    change (F g⁻¹ * ψ (2 * g)) ^ 2 = _
    rw [mul_pow]
    change (∑ y, (φ y : ℂ) * ψ (y * g⁻¹)) ^ 2 * _ = _
    rw [h1]
    linear_combination (φ (g ^ 2) : ℂ) * h2
  have hbconj : ∀ g, (starRingEnd ℂ) (b g) = b (-g) := by
    intro g
    simp only [hb, hF, map_mul, map_sum, Complex.conj_ofReal, hconjψ]
    rw [inv_neg]
    congr 1
    · refine sum_congr rfl fun y _ => by rw [mul_neg]
    · rw [mul_neg]
  have hbreal : ∀ g, g ≠ 0 → (starRingEnd ℂ) (b g) = b g := by
    intro g hg
    have h1 := hb2 g hg
    have h2 : (b g - Real.sqrt (φ (g ^ 2))) * (b g + Real.sqrt (φ (g ^ 2))) = 0 := by
      have h3 : ((Real.sqrt (φ (g ^ 2)) : ℝ) : ℂ) ^ 2 = φ (g ^ 2) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hnn _)]
      linear_combination h1 - h3
    rcases mul_eq_zero.mp h2 with h | h
    · rw [sub_eq_zero.mp h, Complex.conj_ofReal]
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_ofReal]
  have hbeven : ∀ g, g ≠ 0 → b (-g) = b g := fun g hg => by rw [← hbconj, hbreal g hg]
  -- the odd function `o`
  set o : ZMod 11 → ℂ := fun v => χ v * b v with ho
  have hodd : ∀ v, o (-v) = -o v := by
    intro v
    by_cases hv : v = 0
    · simp [ho, hv, χ_zero]
    · simp only [ho]
      rw [χ_neg, hbeven v hv]
      ring
  have ho2 : ∀ v, o v ^ 2 = φ (v ^ 2) := by
    intro v
    by_cases hv : v = 0
    · simp [ho, hv, hz, χ_zero]
    · simp only [ho]
      rw [mul_pow, χ_sq hv, one_mul, hb2 v hv]
  have hφχ : ∀ y, (1 + χ y) * (φ y : ℂ) = 2 * φ y := by
    intro y
    by_cases hy : IsSquare y
    · by_cases hy0 : y = 0
      · simp [hy0, hz]
      · rw [χ_of_isSquare hy0 hy]
        ring
    · rw [h0 y hy]
      simp
  have hst : ∀ x, x ≠ 0 →
      ∑ v, o v ^ 2 * ψ (x⁻¹ * v ^ 2) = 2 * χ x * o x * ψ (-(2 * x)) := by
    intro x hx
    simp_rw [ho2]
    rw [sum_sq fun y => (φ y : ℂ) * ψ (x⁻¹ * y)]
    simp_rw [← mul_assoc, hφχ]
    have h1 : χ x * χ x = 1 := by rw [← sq, χ_sq hx]
    have h2 : ψ (2 * x) * ψ (-(2 * x)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h3 : ∑ y, 2 * (φ y : ℂ) * ψ (x⁻¹ * y) = 2 * F x⁻¹ := by
      simp only [hF]
      rw [mul_sum]
      refine sum_congr rfl fun y _ => by rw [mul_comm x⁻¹ y]; ring
    rw [h3]
    change 2 * F x⁻¹ = 2 * χ x * (χ x * (F x⁻¹ * ψ (2 * x))) * ψ (-(2 * x))
    linear_combination (-2 * F x⁻¹) * h1 - 2 * F x⁻¹ * χ x * χ x * h2
  rcases core hψ o hodd hst with h | h
  · exfalso
    apply hne
    funext y
    by_cases hy : IsSquare y
    · obtain ⟨r, rfl⟩ := hy
      have := ho2 r
      rw [h r, sq r] at this
      have h' : (φ (r * r) : ℂ) = 0 := by
        rw [← this]
        ring
      exact_mod_cast h'
    · exact h0 y hy
  · have h1 := ho2 v
    have h2 := h v
    have hg2 := 𝔤_sq hψ
    have h3 : ψ (2 * v) ^ 2 = ψ (4 * v) := by
      rw [sq, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    have h4 : ψ (-(2 * v)) ^ 2 = ψ (-(4 * v)) := by
      rw [sq, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    have h5 : ψ (2 * v) * ψ (-(2 * v)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have h6 : (11 * o v) ^ 2 = -11 * (ψ (4 * v) + ψ (-(4 * v)) - 2) := by
      rw [h2, mul_pow, hg2]
      linear_combination (-11) * h3 + (-11) * h4 + 22 * h5
    linear_combination h6 / 11 - 11 * h1

end ElevenFourier

variable [Fact (Nat.Prime 11)]

/-- A non-negative function `φ` on `ZMod 11`, not zero, that vanishes away from the nonzero
squares and satisfies `(∑ y, φ y * ψ (y / u)) ^ 2 = ψ (-4 * u) * φ (u ^ 2)` for a primitive
additive character `ψ` and all `u ≠ 0`, is given by
`11 * φ (v ^ 2) = 2 - ψ (4 * v) - ψ (-(4 * v))`. -/
theorem eleven_fourier_addChar {ψ : AddChar (ZMod 11) ℂ} (hψ : ψ.IsPrimitive)
    {φ : ZMod 11 → ℝ} (h0 : ∀ y, ¬ IsSquare y → φ y = 0) (hz : φ 0 = 0) (hnn : ∀ y, 0 ≤ φ y)
    (hne : φ ≠ 0)
    (hP : ∀ u : ZMod 11, u ≠ 0 →
      (∑ y, (φ y : ℂ) * ψ (y / u)) ^ 2 = ψ (-4 * u) * φ (u ^ 2)) (v : ZMod 11) :
    (11 : ℂ) * φ (v ^ 2) = 2 - ψ (4 * v) - ψ (-(4 * v)) :=
  ElevenFourier.main hψ h0 hz hnn hne hP v

/-- A non-negative function `φ` on `ZMod 11`, not zero, that vanishes away from the nonzero
squares and satisfies `(∑ y, φ y * ζ ^ (y / u)) ^ 2 = ζ ^ (-4 * u) * φ (u ^ 2)` for a primitive
eleventh root of unity `ζ` and all `u ≠ 0`, is given by
`11 * φ (v ^ 2) = 2 - ζ ^ (4 * v) - ζ ^ (-(4 * v))`. -/
theorem eleven_fourier {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 11) {φ : ZMod 11 → ℝ}
    (h0 : ∀ y, ¬ IsSquare y → φ y = 0) (hz : φ 0 = 0) (hnn : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0)
    (hP : ∀ u : ZMod 11, u ≠ 0 →
      (∑ y, (φ y : ℂ) * ζ ^ (y / u).val) ^ 2 = ζ ^ (-4 * u).val * φ (u ^ 2)) (v : ZMod 11) :
    (11 : ℂ) * φ (v ^ 2) = 2 - ζ ^ (4 * v).val - ζ ^ (-(4 * v)).val :=
  eleven_fourier_addChar (AddChar.zmodChar_primitive_of_primitive_root 11 hζ) h0 hz hnn hne hP v

end ZMod
