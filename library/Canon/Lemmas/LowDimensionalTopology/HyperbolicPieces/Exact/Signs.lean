/-
Exact signs of integer polynomials at a real algebraic number.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Coefficients
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Exact signs at an algebraic number

A real algebraic number is given by a list of coefficients and a rational interval at whose ends
the polynomial has opposite signs.  A multiple of the polynomial shows that an expression
vanishes at every such number, and a box that avoids zero shows a strict inequality.  For an
algebraic number all true equations and strict inequalities are shown so, with one interval for
finitely many inequalities.

## Main definitions

* `LowDimensionalTopology.Exact.rootTest`, `LowDimensionalTopology.Exact.zeroTest`, `LowDimensionalTopology.Exact.posTest`.

## Main results

* `LowDimensionalTopology.Exact.exists_root_of_rootTest`, `LowDimensionalTopology.Exact.polyVal_eq_zero_of_zeroTest`,
  `LowDimensionalTopology.Exact.polyVal_pos_of_posTest`.
* `LowDimensionalTopology.Exact.exists_exact_of_isAlgebraic`.
-/

open Filter Topology Polynomial

namespace LowDimensionalTopology.Exact

/-- An interval with rational ends of one denominator. -/
abbrev Ends : Type := ℤ × ℤ × ℕ

/-- A point is in the interval. -/
def InEnds (I : Ends) (x : ℝ) : Prop :=
  (I.1 : ℝ) / I.2.2 ≤ x ∧ x ≤ (I.2.1 : ℝ) / I.2.2

/-- The polynomial changes its sign on the interval. -/
def rootTest (p : List ℤ) (I : Ends) : Bool :=
  decide (0 < I.2.2) && (decide (I.1 < I.2.1) &&
    decide ((intBox I.1 I.1 I.2.2 p).1 * (intBox I.2.1 I.2.1 I.2.2 p).1 < 0))

/-- A non-zero multiple of the expression is a multiple of the polynomial. -/
def zeroTest (p q : List ℤ) (c : ℤ × List ℤ) : Bool :=
  !decide (c.1 = 0) && samePoly (polyScale c.1 q) (polyMul p c.2)

/-- The box of the expression on the interval is positive. -/
def posTest (I : Ends) (q : List ℤ) : Bool :=
  decide (0 < I.2.2) && decide (0 < (intBox I.1 I.2.1 I.2.2 q).1)

/-- The value at an end is read from the integer box. -/
theorem intBox_fst_eq (a : ℤ) {d : ℕ} (hd : 0 < d) (p : List ℤ) :
    ((intBox a a d p).1 : ℝ) = polyVal p (a / d) * (d : ℝ) ^ p.length := by
  rw [(intBox_cast a a hd p).1, boxVal_self]

/-- The value is continuous in the point. -/
theorem continuous_polyVal : ∀ p : List ℤ, Continuous fun x => polyVal p x
  | [] => continuous_const
  | _ :: t => continuous_const.add (continuous_id.mul (continuous_polyVal t))

/-- **An interval with a change of sign holds a root.** -/
theorem exists_root_of_rootTest {p : List ℤ} {I : Ends} (h : rootTest p I = true) :
    ∃ θ, InEnds I θ ∧ polyVal p θ = 0 := by
  simp only [rootTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hab, hneg⟩ := h
  have hpow : (0 : ℝ) < (I.2.2 : ℝ) ^ p.length := by positivity
  have hprod : polyVal p (I.1 / I.2.2) * polyVal p (I.2.1 / I.2.2) < 0 := by
    have h' : ((intBox I.1 I.1 I.2.2 p).1 : ℝ) * (intBox I.2.1 I.2.1 I.2.2 p).1 < 0 := by
      exact_mod_cast hneg
    rw [intBox_fst_eq _ hd, intBox_fst_eq _ hd] at h'
    nlinarith [mul_pos hpow hpow]
  have hle : (I.1 : ℝ) / I.2.2 ≤ I.2.1 / I.2.2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab.le) (by positivity)
  have hc : ContinuousOn (fun x => polyVal p x) (Set.Icc ((I.1 : ℝ) / I.2.2) (I.2.1 / I.2.2)) := by
    exact (continuous_polyVal p).continuousOn
  rcases mul_neg_iff.1 hprod with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨θ, hθ, h0⟩ := intermediate_value_Icc' hle hc ⟨h₂.le, h₁.le⟩
    exact ⟨θ, hθ, h0⟩
  · obtain ⟨θ, hθ, h0⟩ := intermediate_value_Icc hle hc ⟨h₁.le, h₂.le⟩
    exact ⟨θ, hθ, h0⟩

/-- **A passing multiple shows that the expression vanishes at every root.** -/
theorem polyVal_eq_zero_of_zeroTest {p q : List ℤ} {c : ℤ × List ℤ}
    (h : zeroTest p q c = true) {θ : ℝ} (hθ : polyVal p θ = 0) : polyVal q θ = 0 := by
  simp only [zeroTest, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    samePoly_iff] at h
  have := congrArg (aeval θ) h.2
  rw [← polyVal_eq_aeval, ← polyVal_eq_aeval, polyVal_polyScale, polyVal_polyMul, hθ,
    zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 h.1)

/-- **A positive box shows that the expression is positive on the interval.** -/
theorem polyVal_pos_of_posTest {q : List ℤ} {I : Ends} (h : posTest I q = true) {x : ℝ}
    (hx : InEnds I x) : 0 < polyVal q x := by
  simp only [posTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlo : (0 : ℝ) < ((intBox I.1 I.2.1 I.2.2 q).1 : ℝ) := by exact_mod_cast h.2
  rw [(intBox_cast _ _ h.1 q).1] at hlo
  exact (pos_of_mul_pos_left hlo (by positivity)).trans_le (polyVal_mem_boxVal q hx.1 hx.2).1

/-- Rational ends on both sides near a point, with one denominator. -/
theorem exists_ends_near {θ a b : ℝ} (ha : a < θ) (hb : θ < b) :
    ∃ I : Ends, 0 < I.2.2 ∧ I.1 < I.2.1 ∧ a < (I.1 : ℝ) / I.2.2 ∧ (I.1 : ℝ) / I.2.2 < θ ∧
      θ < (I.2.1 : ℝ) / I.2.2 ∧ (I.2.1 : ℝ) / I.2.2 < b := by
  obtain ⟨u, hau, huθ⟩ := exists_rat_btwn ha
  obtain ⟨v, hθv, hvb⟩ := exists_rat_btwn hb
  have hd : (0 : ℝ) < (u.den * v.den : ℕ) := by exact_mod_cast Nat.mul_pos u.den_pos v.den_pos
  have hu : ((u.num * v.den : ℤ) : ℝ) / (u.den * v.den : ℕ) = u := by
    rw [Rat.cast_def]
    field_simp
    push_cast
    ring
  have hv : ((v.num * u.den : ℤ) : ℝ) / (u.den * v.den : ℕ) = v := by
    rw [Rat.cast_def]
    field_simp
    push_cast
    ring
  refine ⟨(u.num * v.den, v.num * u.den, u.den * v.den), Nat.mul_pos u.den_pos v.den_pos, ?_,
    by rwa [hu], by rwa [hu], by rwa [hv], by rwa [hv]⟩
  have huv := (div_lt_div_iff_of_pos_right hd).1 (hu.symm ▸ hv.symm ▸ huθ.trans hθv)
  exact_mod_cast huv

/-- Where the value is positive a small enough interval shows it. -/
theorem eventually_boxVal_pos {q : List ℤ} {θ : ℝ} (h : 0 < polyVal q θ) :
    ∀ᶠ e : ℝ × ℝ in 𝓝 (θ, θ), 0 < (boxVal q e.1 e.2).1 := by
  have hc : Continuous fun e : ℝ × ℝ => (boxVal q e.1 e.2).1 :=
    continuous_fst.comp (continuous_boxVal q)
  exact continuousAt_const.eventually_lt hc.continuousAt (by simpa [boxVal_self] using h)

/-- **At a real algebraic number all equations and strict inequalities have certificates.**  One
list of coefficients serves all equations, and any finite list of positive expressions shares an
interval. -/
theorem exists_exact_of_isAlgebraic {θ : ℝ} (hθ : IsAlgebraic ℚ θ) :
    ∃ p : List ℤ, polyVal p θ = 0 ∧
      (∀ q, polyVal q θ = 0 → ∃ c, zeroTest p q c = true) ∧
      ∀ qs : List (List ℤ), (∀ q ∈ qs, 0 < polyVal q θ) → ∀ δ > 0,
        ∃ I : Ends, rootTest p I = true ∧ InEnds I θ ∧ (∀ q ∈ qs, posTest I q = true) ∧
          ∀ x, InEnds I x → |x - θ| < δ := by
  have hint : IsIntegral ℚ θ := hθ.isIntegral
  obtain ⟨m, p, hm, hp⟩ := exists_list_of_ratPoly (minpoly ℚ θ)
  have hval : ∀ x : ℝ, polyVal p x = m * aeval x (minpoly ℚ θ) := fun x => by
    rw [polyVal_eq_aeval, ← aeval_map_algebraMap ℚ x (toPoly p),
      show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hp]
    simp
  have hp0 : polyVal p θ = 0 := by simp [hval]
  refine ⟨p, hp0, fun q hq => ?_, fun qs hqs δ hδ => ?_⟩
  · have hq' : aeval θ ((toPoly q).map (Int.castRingHom ℚ)) = 0 := by
      rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap,
        ← polyVal_eq_aeval, hq]
    obtain ⟨H, hH⟩ := minpoly.dvd ℚ θ hq'
    obtain ⟨n, h, hn, hh⟩ := exists_list_of_ratPoly H
    refine ⟨((m * n : ℕ), h), ?_⟩
    simp only [zeroTest, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, samePoly_iff]
    refine ⟨by positivity, map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
    rw [toPoly_polyScale, toPoly_polyMul, Polynomial.map_mul, Polynomial.map_mul, hp, hh, hH,
      map_C]
    simp only [Nat.cast_mul, map_mul, map_natCast]
    ring
  · set g : ℝ[X] := (minpoly ℚ θ).map (algebraMap ℚ ℝ) with hg
    have hge : ∀ x, g.eval x = aeval x (minpoly ℚ θ) := fun x => by
      rw [hg, eval_map_algebraMap]
    have hg0 : g.eval θ = 0 := by simp [hge]
    have hd : g.derivative.eval θ ≠ 0 := by
      rw [hg, derivative_map, eval_map_algebraMap]
      exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    have hsimple : ∀ᶠ x in 𝓝[≠] θ, 0 < g.eval x * g.derivative.eval θ * (x - θ) := by
      have hs := hasDerivAt_iff_tendsto_slope.1 (g.hasDerivAt θ)
      filter_upwards [(hs.mul_const (g.derivative.eval θ)).eventually_const_lt (mul_self_pos.2 hd),
        self_mem_nhdsWithin] with x hx hne
      have hne : x - θ ≠ 0 := sub_ne_zero.2 hne
      simp only [slope_def_field, hg0, sub_zero] at hx
      have := mul_pos hx (mul_self_pos.2 hne)
      rwa [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc,
        div_self hne, mul_one] at this
    have hall : ∀ᶠ e : ℝ × ℝ in 𝓝 (θ, θ), ∀ q ∈ qs, 0 < (boxVal q e.1 e.2).1 := by
      refine (Filter.eventually_all_finite qs.finite_toSet).2 fun q hq => ?_
      exact eventually_boxVal_pos (hqs q hq)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hall
    obtain ⟨η, hη, hside⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hsimple)
    set r := min (min ε η) δ with hr
    have hr0 : 0 < r := lt_min (lt_min hε hη) hδ
    have hrε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hrη : r ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨I, hI, hab, ha, haθ, hθb, hb⟩ :=
      exists_ends_near (sub_lt_self θ hr0) (lt_add_of_pos_right θ hr0)
    have hnear : ∀ x, InEnds I x → |x - θ| < r := fun x hx =>
      abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨I, ?_, ⟨haθ.le, hθb.le⟩, fun q hq => ?_,
      fun x hx => (hnear x hx).trans_le (min_le_right _ _)⟩
    · have hsa := hside (y := (I.1 : ℝ) / I.2.2) (by
        rw [Real.dist_eq]; exact (hnear _ ⟨le_rfl, (haθ.trans hθb).le⟩).trans_le hrη) haθ.ne
      have hsb := hside (y := (I.2.1 : ℝ) / I.2.2) (by
        rw [Real.dist_eq]; exact (hnear _ ⟨(haθ.trans hθb).le, le_rfl⟩).trans_le hrη) hθb.ne'
      simp only [rootTest, hI, hab, decide_true, Bool.true_and, decide_eq_true_eq]
      have key : polyVal p (I.1 / I.2.2) * polyVal p (I.2.1 / I.2.2) < 0 := by
        rw [hval, hval, ← hge, ← hge]
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have h1 : g.eval ((I.1 : ℝ) / I.2.2) * g.derivative.eval θ < 0 :=
          neg_of_mul_pos_left hsa (by linarith)
        have h2 : 0 < g.eval ((I.2.1 : ℝ) / I.2.2) * g.derivative.eval θ :=
          pos_of_mul_pos_left hsb (by linarith)
        nlinarith [mul_neg_of_neg_of_pos h1 h2, mul_self_pos.2 hd, mul_pos hm' hm']
      have hint' : ((intBox I.1 I.1 I.2.2 p).1 : ℝ) * (intBox I.2.1 I.2.1 I.2.2 p).1 < 0 := by
        rw [intBox_fst_eq _ hI, intBox_fst_eq _ hI]
        have hpow : (0 : ℝ) < (I.2.2 : ℝ) ^ p.length := by positivity
        nlinarith [mul_pos hpow hpow]
      exact_mod_cast hint'
    · simp only [posTest, hI, decide_true, Bool.true_and, decide_eq_true_eq]
      have hlo : (0 : ℝ) < ((intBox I.1 I.2.1 I.2.2 q).1 : ℝ) := by
        rw [(intBox_cast _ _ hI q).1]
        refine mul_pos ?_ (by positivity)
        refine hball (y := ((I.1 : ℝ) / I.2.2, (I.2.1 : ℝ) / I.2.2)) ?_ q hq
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨(hnear _ ⟨le_rfl, (haθ.trans hθb).le⟩).trans_le hrε,
          (hnear _ ⟨(haθ.trans hθb).le, le_rfl⟩).trans_le hrε⟩
      exact_mod_cast hlo

section Computability

open Primrec

/-- The test of a root is primitive recursive. -/
theorem primrec_rootTest : Primrec₂ rootTest := by
  have ha : Primrec fun q : List ℤ × Ends => (intBox q.2.1 q.2.1 q.2.2.2 q.1).1 :=
    fst.comp (primrec_intBox.comp (Primrec.pair (Primrec.pair (fst.comp snd)
      (Primrec.pair (fst.comp snd) (snd.comp (snd.comp snd)))) fst))
  have hb : Primrec fun q : List ℤ × Ends => (intBox q.2.2.1 q.2.2.1 q.2.2.2 q.1).1 :=
    fst.comp (primrec_intBox.comp (Primrec.pair (Primrec.pair (fst.comp (snd.comp snd))
      (Primrec.pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))) fst))
  exact (Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.const 0) (snd.comp (snd.comp snd))).decide
    (Primrec.and.comp
      (StandardForms.JonesTail.primrecRel_int_lt.comp (fst.comp snd)
        (fst.comp (snd.comp snd))).decide
      (StandardForms.JonesTail.primrecRel_int_lt.comp
        (StandardForms.JonesTail.primrec_int_mul.comp ha hb) (Primrec.const 0)).decide)).to₂

/-- The test of a multiple is primitive recursive. -/
theorem primrec_zeroTest : Primrec fun q : (List ℤ × List ℤ) × (ℤ × List ℤ) =>
    zeroTest q.1.1 q.1.2 q.2 :=
  Primrec.and.comp (Primrec.not.comp (Primrec.eq.comp (fst.comp snd) (Primrec.const 0)).decide)
    (primrec_samePoly.comp (primrec_polyScale.comp (fst.comp snd) (snd.comp fst))
      (primrec_polyMul.comp (fst.comp fst) (snd.comp snd)))

/-- The test of a positive box is primitive recursive. -/
theorem primrec_posTest : Primrec₂ posTest :=
  (Primrec.and.comp (Primrec.nat_lt.comp (Primrec.const 0) (snd.comp (snd.comp fst))).decide
    (StandardForms.JonesTail.primrecRel_int_lt.comp (Primrec.const 0)
      (fst.comp (primrec_intBox.comp (Primrec.pair fst snd)))).decide).to₂

end Computability

end LowDimensionalTopology.Exact
