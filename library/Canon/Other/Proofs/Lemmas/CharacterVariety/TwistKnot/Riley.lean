import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Riley polynomial of a twist knot

For the group `⟨x, y | w ^ n x = y w ^ n⟩` with `w = y x⁻¹ y⁻¹ x` the representations that send
`x` and `y` to triangular matrices with eigenvalue `m` and off-diagonal entries `1` and `z` are
the roots of one polynomial in `z` and `s = m ^ 2 + m ^ (-2)`. With `r = 2 + z (z + s - 2)` the
trace of `w`, it is `B(r) (z + s - 2) - D(r)` for two polynomials `B` and `D` in one variable,
so the curve is rational, with parameter `r`.

## Main results

* `Canon.CharacterVariety.TwistKnot.monic_rileyPoly`: it is monic in `z`, of the degree
  `rileyDegree n`.
* `Canon.CharacterVariety.TwistKnot.isCoprime_radicand_derivative_mod_two`: the polynomial
  `1 + (r - 2) B D` is separable modulo `2`.
-/

noncomputable section

open Polynomial
open Polynomial.Chebyshev (S)

namespace Canon.CharacterVariety.TwistKnot

/-- The degree in `z` of the Riley polynomial. -/
def rileyDegree (n : ℤ) : ℕ := if 0 < n then 2 * n.natAbs - 1 else 2 * n.natAbs

/-- The coefficient of `w` in `w ^ n`, as a polynomial in the trace of `w`. -/
def traceFactor (n : ℤ) : ℤ[X] := S ℤ (n - 1)

/-- The second polynomial of the parametrisation of the Riley curve. -/
def offFactor (n : ℤ) : ℤ[X] := S ℤ (n - 2) - S ℤ (n - 1)

/-- The Riley polynomial, evaluated at `s` and `z`. -/
def riley {R : Type*} [CommRing R] (n : ℤ) (s z : R) : R :=
  (S R (n - 1)).eval (2 + z * (z + s - 2)) * (s - 1 + z) -
    (S R (n - 2)).eval (2 + z * (z + s - 2))

/-- The Riley polynomial, with outer variable `z` and inner variable `s`. -/
def rileyPoly (n : ℤ) : ℤ[X][X] := riley n (C X) X

variable {R : Type*} [CommRing R]

/-- A ring homomorphism commutes with the Riley polynomial. -/
theorem map_riley {T : Type*} [CommRing T] (f : R →+* T) (n : ℤ) (s z : R) :
    f (riley n s z) = riley n (f s) (f z) := by
  have h : ∀ (k : ℤ) (a : R), f ((S R k).eval a) = (S T k).eval (f a) := fun k a => by
    rw [← Polynomial.Chebyshev.map_S f, eval_map_apply]
  simp [riley, h, map_ofNat]

/-- The Riley polynomial through the two polynomials of the parametrisation. -/
theorem riley_eq (n : ℤ) (s z : R) :
    riley n s z = (traceFactor n).eval₂ (Int.castRingHom R) (2 + z * (z + s - 2)) * (z + s - 2) -
      (offFactor n).eval₂ (Int.castRingHom R) (2 + z * (z + s - 2)) := by
  simp only [riley, traceFactor, offFactor, eval₂_eq_eval_map,
    Polynomial.map_sub, Polynomial.Chebyshev.map_S, eval_sub]
  ring

/-- The identity `D ^ 2 = 1 + (r - 2) B (B + D)`. -/
theorem offFactor_sq (n : ℤ) :
    offFactor n ^ 2 = 1 + (X - 2) * traceFactor n * (traceFactor n + offFactor n) := by
  have h := Polynomial.Chebyshev.S_sq_add_S_sq ℤ (n - 2)
  rw [show n - 2 + 1 = n - 1 by ring] at h
  simp only [offFactor, traceFactor]
  linear_combination h

/-- The two polynomials of the parametrisation are coprime. -/
theorem isCoprime_traceFactor_offFactor (n : ℤ) : IsCoprime (traceFactor n) (offFactor n) :=
  ⟨-((X - 2) * (traceFactor n + offFactor n)), offFactor n,
    by linear_combination offFactor_sq n⟩

/-- Chebyshev's `S k` is monic of degree `k`. -/
theorem monic_S_natCast (k : ℕ) : (S ℤ k).Monic ∧ (S ℤ k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [monic_X]
  | more k ih ih' =>
    have hX : (X * S ℤ (k + 1 : ℕ)).natDegree = k + 2 := by
      rw [monic_X.natDegree_mul ih'.1, natDegree_X, ih'.2]; ring
    have e : S ℤ ((k + 2 : ℕ) : ℤ) = X * S ℤ (k + 1 : ℕ) - S ℤ (k : ℕ) := by
      push_cast; exact Polynomial.Chebyshev.S_add_two ℤ _
    have hlt : (S ℤ (k : ℕ)).degree < (X * S ℤ (k + 1 : ℕ)).degree :=
      degree_lt_degree (by rw [hX, ih.2]; omega)
    exact ⟨e ▸ (monic_X.mul ih'.1).sub_of_left hlt,
      by rw [e, natDegree_sub_eq_left_of_natDegree_lt (by rw [hX, ih.2]; omega), hX]⟩

/-- The degrees of the two polynomials of the parametrisation, `n` positive. -/
theorem natDegree_factors_of_pos (k : ℕ) :
    (traceFactor (k + 1)).Monic ∧ (traceFactor (k + 1)).natDegree = k ∧
      (-offFactor (k + 1)).Monic ∧ (offFactor (k + 1)).natDegree = k := by
  have hk := monic_S_natCast k
  have e : traceFactor (k + 1) = S ℤ k := by simp [traceFactor]
  have e' : -offFactor (k + 1) = S ℤ k - S ℤ ((k : ℤ) - 1) := by
    simp only [offFactor, add_sub_cancel_right]
    rw [show (k : ℤ) + 1 - 2 = k - 1 by ring]
    ring
  refine ⟨e ▸ hk.1, e ▸ hk.2, ?_⟩
  rcases k with _ | j
  · rw [← natDegree_neg (offFactor _), e']
    simp
  · have hj := monic_S_natCast j
    rw [← natDegree_neg (offFactor _), e', show ((j + 1 : ℕ) : ℤ) - 1 = j by simp]
    exact ⟨hk.1.sub_of_left (degree_lt_degree (by rw [hk.2, hj.2]; omega)),
      by rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hk.2, hj.2]; omega), hk.2]⟩

/-- The degrees of the two polynomials of the parametrisation, `n` negative. -/
theorem natDegree_factors_of_neg (k : ℕ) :
    (-traceFactor (-(k + 1))).Monic ∧ (traceFactor (-(k + 1))).natDegree = k ∧
      (-offFactor (-(k + 1))).Monic ∧ (offFactor (-(k + 1))).natDegree = k + 1 := by
  have hk := monic_S_natCast k
  have hk' := monic_S_natCast (k + 1)
  have e : traceFactor (-(k + 1)) = -S ℤ k := by
    rw [traceFactor, show -((k : ℤ) + 1) - 1 = -(k : ℤ) - 2 by ring,
      Polynomial.Chebyshev.S_neg_sub_two]
  have e' : -offFactor (-(k + 1)) = S ℤ (k + 1 : ℕ) - S ℤ k := by
    rw [offFactor, show -((k : ℤ) + 1) - 1 = -(k : ℤ) - 2 by ring,
      show -((k : ℤ) + 1) - 2 = -((k + 1 : ℕ) : ℤ) - 2 by simp,
      Polynomial.Chebyshev.S_neg_sub_two, Polynomial.Chebyshev.S_neg_sub_two]
    ring
  refine ⟨by rw [e, neg_neg]; exact hk.1, by rw [e, natDegree_neg, hk.2], ?_, ?_⟩
  · exact e' ▸ hk'.1.sub_of_left (degree_lt_degree (by rw [hk.2, hk'.2]; omega))
  · rw [← natDegree_neg, e', natDegree_sub_eq_left_of_natDegree_lt (by rw [hk.2, hk'.2]; omega),
      hk'.2]

/-- For `n ≠ 0` the product of the two polynomials has degree one below that of the Riley
polynomial, and a unit as leading coefficient. -/
theorem natDegree_factor_mul {n : ℤ} (hn : n ≠ 0) :
    (traceFactor n * offFactor n).natDegree + 1 = rileyDegree n ∧
      IsUnit (traceFactor n * offFactor n).leadingCoeff := by
  have hu : ∀ p : ℤ[X], p.Monic ∨ (-p).Monic → p ≠ 0 ∧ IsUnit p.leadingCoeff := by
    intro p hp
    rcases hp with hp | hp
    · exact ⟨hp.ne_zero, by simp [hp.leadingCoeff]⟩
    · refine ⟨fun h => hp.ne_zero (by simp [h]), ?_⟩
      have h := hp.leadingCoeff
      rw [leadingCoeff_neg, neg_eq_iff_eq_neg] at h
      simp [h]
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = k + 1 ∨ n = -(k + 1) :=
    ⟨n.natAbs - 1, by omega⟩
  · obtain ⟨h1, h2, h3, h4⟩ := natDegree_factors_of_pos k
    obtain ⟨b0, bu⟩ := hu _ (.inl h1)
    obtain ⟨d0, du⟩ := hu _ (.inr h3)
    rw [natDegree_mul b0 d0, h2, h4, leadingCoeff_mul]
    exact ⟨by rw [rileyDegree, if_pos (by omega)]; omega, bu.mul du⟩
  · obtain ⟨h1, h2, h3, h4⟩ := natDegree_factors_of_neg k
    obtain ⟨b0, bu⟩ := hu _ (.inr h1)
    obtain ⟨d0, du⟩ := hu _ (.inr h3)
    rw [natDegree_mul b0 d0, h2, h4, leadingCoeff_mul]
    exact ⟨by rw [rileyDegree, if_neg (by omega)]; omega, bu.mul du⟩

/-- The Riley polynomial is monic in `z` of degree `rileyDegree n`. -/
theorem monic_rileyPoly {n : ℤ} (hn : n ≠ 0) :
    (rileyPoly n).Monic ∧ (rileyPoly n).natDegree = rileyDegree n := by
  set u : ℤ[X][X] := X + C (X - 2) with hu
  set t : ℤ[X][X] := C 2 + X * u with ht
  have hum : u.Monic := monic_X_add_C _
  have hud : u.natDegree = 1 := natDegree_X_add_C _
  have hXu : (X * u).natDegree = 2 := by rw [monic_X.natDegree_mul hum, natDegree_X, hud]
  have htm : t.Monic := by
    rw [ht, add_comm]
    exact (monic_X.mul hum).add_of_left (degree_lt_degree (by rw [natDegree_C, hXu]; omega))
  have htd : t.natDegree = 2 := by
    rw [ht, natDegree_C_add, hXu]
  -- the composite of a polynomial in one variable with `t`
  have hcomp : ∀ p : ℤ[X], (p.eval₂ (Int.castRingHom ℤ[X][X]) t).natDegree = 2 * p.natDegree ∧
      (p.Monic → (p.eval₂ (Int.castRingHom ℤ[X][X]) t).Monic) := fun p => by
    have e : p.eval₂ (Int.castRingHom ℤ[X][X]) t = (p.map (Int.castRingHom ℤ[X])).comp t := by
      rw [comp, eval₂_map]
      congr 1
    have hinj : Function.Injective (Int.castRingHom ℤ[X]) := by
      simpa using (Int.cast_injective (α := ℤ[X]))
    rw [e, natDegree_comp, htd, natDegree_map_eq_of_injective hinj, mul_comm]
    exact ⟨rfl, fun hp => (hp.map _).comp htm (by rw [htd]; omega)⟩
  have e : rileyPoly n = (traceFactor n).eval₂ (Int.castRingHom _) t * u -
      (offFactor n).eval₂ (Int.castRingHom _) t := by
    rw [rileyPoly, riley_eq, ht, hu]
    simp only [map_sub, map_ofNat]
    ring_nf
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = k + 1 ∨ n = -(k + 1) :=
    ⟨n.natAbs - 1, by omega⟩
  · obtain ⟨h1, h2, -, h4⟩ := natDegree_factors_of_pos k
    have hm := ((hcomp _).2 h1).mul hum
    have hd : ((traceFactor (k + 1)).eval₂ (Int.castRingHom _) t * u).natDegree = 2 * k + 1 := by
      rw [((hcomp _).2 h1).natDegree_mul hum, (hcomp _).1, h2, hud]
    refine ⟨e ▸ hm.sub_of_left (degree_lt_degree (by rw [hd, (hcomp _).1, h4]; omega)), ?_⟩
    rw [e, natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, (hcomp _).1, h4]; omega), hd,
      rileyDegree, if_pos (by omega)]
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := natDegree_factors_of_neg k
    have hB : ((traceFactor (-(k + 1))).eval₂ (Int.castRingHom _) t * u).natDegree <
        ((-offFactor (-(k + 1))).eval₂ (Int.castRingHom _) t).natDegree := by
      refine natDegree_mul_le.trans_lt ?_
      rw [(hcomp _).1, (hcomp _).1, natDegree_neg, h2, h4, hud]
      omega
    have e' : rileyPoly (-(k + 1)) = (-offFactor (-(k + 1))).eval₂ (Int.castRingHom _) t +
        (traceFactor (-(k + 1))).eval₂ (Int.castRingHom _) t * u := by
      rw [e, eval₂_neg]; ring
    rw [e']
    refine ⟨((hcomp _).2 h3).add_of_left (degree_lt_degree hB), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hB, (hcomp _).1, natDegree_neg, h4, rileyDegree,
      if_neg (by omega)]
    omega

/-- The Riley polynomial at the trivial character with `m = 1`. -/
theorem riley_two_zero (n : ℤ) : riley n (2 : R) 0 = 1 := by
  simp [riley]
  ring

/-- The Riley polynomial at `m ^ 2 = -1`, `z = 2`. -/
theorem riley_neg_two_two (n : ℤ) : IsUnit (riley n (-2 : R) 2) := by
  have e : riley n (-2 : R) 2 = (n.negOnePow : ℤ) := by
    simp only [riley, show (2 : R) + 2 * (2 + -2 - 2) = -2 by ring,
      Polynomial.Chebyshev.S_eval_neg_two, Int.negOnePow_sub, Int.negOnePow_one,
      show Int.negOnePow 2 = 1 by decide]
    push_cast
    ring
  rw [e]
  exact (n.negOnePow.isUnit).map (Int.castRingHom R)

/-- Modulo `2` the polynomial `1 + (r - 2) B D` is coprime to its derivative. -/
theorem isCoprime_radicand_derivative_mod_two (n : ℤ) :
    let p := (1 + (X - 2) * (traceFactor n * offFactor n)).map (Int.castRingHom (ZMod 2))
    IsCoprime p (derivative p) := by
  intro p
  set B := (traceFactor n).map (Int.castRingHom (ZMod 2))
  set D := (offFactor n).map (Int.castRingHom (ZMod 2))
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hp : p = D ^ 2 + B ^ 2 * X := by
    have h := congrArg (Polynomial.map (Int.castRingHom (ZMod 2))) (offFactor_sq n)
    simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_sub, map_X, Polynomial.map_ofNat, h2, sub_zero] at h
    simp only [p, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_sub, map_X, Polynomial.map_ofNat, h2, sub_zero]
    linear_combination -h - (B ^ 2 * X) * h2
  have hd : derivative p = B ^ 2 := by
    rw [hp, derivative_add, derivative_mul, derivative_X, mul_one, derivative_sq, derivative_sq]
    simp only [map_ofNat, h2, zero_mul, zero_add]
  rw [hd, hp]
  refine IsCoprime.pow_right ?_
  rw [show B ^ 2 * X = B * (B * X) by ring]
  refine IsCoprime.add_mul_left_left (IsCoprime.pow_left ?_) _
  exact ((isCoprime_traceFactor_offFactor n).map (mapRingHom (Int.castRingHom (ZMod 2)))).symm

end Canon.CharacterVariety.TwistKnot

end
