/-
The disc factors of two legs with weights in the place of a winding are continued.
-/
import Canon.Lemmas.Homfly.FangZong.Legs
import Canon.Lemmas.TopologicalVertex.Continuation.RationalPair

/-!
# Polynomial vertex integrals on adjacent legs

For weights `a + b + c = 0` the rational function `y / (1 - y)` gives, at the puncture `0` with
framing `c / a`, the disc factor of that framing, and at `∞` that of framing `c / b` times `a / b`.
Hence the numbers `P(n / a) L_(c/a)(n) / a` and `P(n / b) L_(c/b)(n) / b` are continued into each
other for every polynomial `P`: this is the Hodge side of a vertex with the other markings fixed,
its integrals being polynomials in the ratios of the windings and the weights.

## Main results

* `TopologicalVertex.HodgeSide.isContinued_legFactor`: the disc factors.
* `TopologicalVertex.HodgeSide.isContinued_polynomial_leg`: with a polynomial in `n / w`.
-/

noncomputable section

open Finset Homfly.TorusKnot TopologicalVertex.Continuation

namespace TopologicalVertex.HodgeSide

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The coefficients of `(1 - y)^(-(a + 1))`. -/
theorem coeff_powOneSub_neg (a : K) (n : ℕ) :
    PowerSeries.coeff n (powOneSub (-(a + 1))) =
      (∏ t ∈ Ico 1 (n + 1), (a + t)) / (n.factorial : K) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  induction n with
  | zero => simp
  | succ n ih =>
    set P := powOneSub (-(a + 1)) with hP
    have h : (1 - PowerSeries.X) * PowerSeries.derivative K P = PowerSeries.C (a + 1) * P := by
      rw [hP, derivative_powOneSub, mul_left_comm, ← powOneSub_one, ← powOneSub_add,
        add_sub_cancel, neg_neg]
    have hn := congrArg (PowerSeries.coeff n) h
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      show PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative K P) =
        (n : K) * PowerSeries.coeff n P by
        rcases n with _ | n
        · simp
        · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm],
      ih] at hn
    have h0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h1 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [prod_Ico_succ_top (by omega : 1 ≤ n + 1), Nat.factorial_succ]
    push_cast
    field_simp at hn ⊢
    linear_combination hn

omit [Algebra ℚ K] in
/-- The expansion at `0` of `y / (1 - y)`. -/
theorem expandZero_X_div_one_sub :
    expandZero (RatFunc.X / (1 - RatFunc.X) : RatFunc K) = toLaurent geomTail := by
  rw [map_div₀, map_sub, map_one expandZero, expandZero_X, toLaurent_geomTail]

/-- The expansion at `∞` of `y / (1 - y)`. -/
theorem expandInfty_X_div_one_sub :
    expandInfty (RatFunc.X / (1 - RatFunc.X) : RatFunc K) =
      -toLaurent (powOneSub (-1 : K)) := by
  have hx : (1 : LaurentSeries K) - HahnSeries.single 1 1 ≠ 0 := fun h => by
    have := congrArg (fun F : LaurentSeries K => F.coeff 0) h
    simp [HahnSeries.coeff_single_of_ne (show (0 : ℤ) ≠ 1 by omega)] at this
  have hu := congrArg toLaurent
    (show powOneSub (-1 : K) * (1 - PowerSeries.X) = 1 by
      rw [← powOneSub_one, ← powOneSub_add, neg_add_cancel, powOneSub_zero])
  rw [map_mul toLaurent, map_sub toLaurent, map_one toLaurent,
    show toLaurent (PowerSeries.X : PowerSeries K) = HahnSeries.single 1 1 from
      HahnSeries.ofPowerSeries_X] at hu
  have hu' : toLaurent (powOneSub (-1 : K)) = (1 - HahnSeries.single 1 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left hu
  have hinv : HahnSeries.single (-1 : ℤ) (1 : K) = (HahnSeries.single 1 1)⁻¹ := by
    rw [HahnSeries.inv_single, inv_one]
  have hs : HahnSeries.single (1 : ℤ) (1 : K) ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hx' : HahnSeries.single (1 : ℤ) (1 : K) - 1 ≠ 0 := fun h => hx (by linear_combination -h)
  rw [map_div₀, map_sub, map_one expandInfty, expandInfty_X, hinv, hu']
  field_simp
  ring

/-- `y / (1 - y)` gives the disc factor at `0`. -/
theorem framedCoeff_expandZero_leg (β : K) {n : ℕ} (hn : 0 < n) :
    framedCoeff β n (expandZero (RatFunc.X / (1 - RatFunc.X))) = legFactor β n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg : geomTail = PowerSeries.X * powOneSub (-1 : K) := by
    have h := one_sub_X_mul_geomTail (R := K)
    have hu : powOneSub (-1 : K) * (1 - PowerSeries.X) = 1 := by
      rw [← powOneSub_one, ← powOneSub_add, neg_add_cancel, powOneSub_zero]
    linear_combination (powOneSub (-1 : K)) * h - geomTail * hu
  rw [expandZero_X_div_one_sub, framedCoeff_apply, ← map_mul, hg, mul_assoc, ← powOneSub_add,
    show (-1 : K) + -(β * ((m + 1 : ℕ) : ℤ)) = -(β * (m + 1 : ℕ) + 1) by push_cast; ring,
    PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast, PowerSeries.coeff_succ_X_mul,
    coeff_powOneSub_neg, legFactor_eq_div, Nat.add_sub_cancel]
  congr 1
  exact prod_congr rfl fun t _ => by rw [mul_comm]

/-- `y / (1 - y)` gives the disc factor of the framing `β` at `∞`, up to `-(1 + β)`. -/
theorem framedCoeff_expandInfty_leg (β : K) {n : ℕ} (hn : 0 < n) :
    framedCoeff β n (expandInfty (RatFunc.X / (1 - RatFunc.X))) =
      -(1 + β) * legFactor β n := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [expandInfty_X_div_one_sub, map_neg, framedCoeff_apply, ← map_mul, ← powOneSub_add,
    show (-1 : K) + -(β * ((m + 1 : ℕ) : ℤ)) = -(β * (m + 1 : ℕ) + 1) by push_cast; ring,
    PowerSeries.coeff_coe, if_neg (by omega), Int.natAbs_natCast,
    coeff_powOneSub_neg, prod_Ico_succ_top (by omega : 1 ≤ m + 1), legFactor_eq_div,
    Nat.add_sub_cancel, Nat.factorial_succ,
    prod_congr rfl fun t (_ : t ∈ Ico 1 (m + 1)) =>
      show β * (m + 1 : ℕ) + (t : K) = (m + 1 : ℕ) * β + (t : K) by rw [mul_comm]]
  have hm : ((m : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  push_cast
  field_simp
  ring

variable {a b c : K}

/-- **The disc factors of adjacent legs are continued.** -/
theorem isContinued_legFactor (ha : a ≠ 0) (hb : b ≠ 0) (h : a + b + c = 0) :
    IsContinued (c / a) (fun n => legFactor (c / a) n / a) fun n => legFactor (c / b) n / b := by
  have hc : c = -a - b := by linear_combination h
  have hne : 1 + c / a ≠ 0 := by
    rw [hc]; field_simp; ring_nf; simp [ha, hb]
  have hnext : nextFraming (c / a) = c / b := by
    rw [nextFraming, div_eq_div_iff hne hb, hc]; field_simp; ring
  refine ⟨RatFunc.C a⁻¹ * (RatFunc.X / (1 - RatFunc.X)), fun n hn => ⟨?_, ?_⟩⟩
  · show legFactor (c / a) n / a = _
    rw [map_mul, expandZero_C, framedCoeff_C_mul, framedCoeff_expandZero_leg _ hn, inv_mul_eq_div]
  · show legFactor (c / b) n / b = _
    rw [map_mul, expandInfty_C, framedCoeff_C_mul, hnext, framedCoeff_expandInfty_leg _ hn, hc]
    field_simp
    ring

/-- **A polynomial vertex integral is continued**: `P(n / w) L(n) / w` on adjacent legs. -/
theorem isContinued_polynomial_leg (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b + c = 0)
    (P : Polynomial K) :
    IsContinued (c / a) (fun n => P.eval ((n : K) / a) * (legFactor (c / a) n / a))
      fun n => P.eval ((n : K) / b) * (legFactor (c / b) n / b) := by
  have hne : 1 + c / a ≠ 0 := by
    rw [show c = -a - b by linear_combination h]; field_simp; ring_nf; simp [ha, hb]
  have hnext : nextFraming (c / a) = c / b := by
    rw [nextFraming, div_eq_div_iff hne hb, show c = -a - b by linear_combination h]
    field_simp; ring
  refine ((isContinued_legFactor ha hb h).mul_polynomial hne
    (P.comp (Polynomial.C c⁻¹ * Polynomial.X))).congr (fun n _ => ?_) fun n _ => ?_ <;>
    simp only [hnext, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] <;> congr 2 <;> field_simp

end TopologicalVertex.HodgeSide
