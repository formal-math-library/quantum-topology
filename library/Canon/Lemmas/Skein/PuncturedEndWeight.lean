/-
The half-plane without the origin: a gauge of the ends over its two boundary edges, and the
gauged end weights of the arcs around the origin.
-/
import Canon.Lemmas.Skein.GaugedEndWeight
import Canon.Lemmas.Skein.PuncturedEdges
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A gauge of the ends of the half-plane without the origin

The boundary of the half-plane without the origin has two connected components, the open
half-lines `x₀ = 0`, `x₁ > 0` and `x₀ = 0`, `x₁ < 0`.  For a sign `s`, the gauge
`Skein.PuncturedHalfPlane.gauge s` places all ends over the first half-line above all ends over
the second, keeping the order of the heights over each of them, and gives the sign `s` to the
first half-line and the sign `1` to the second.

## Main definitions and statements

* `Skein.PuncturedHalfPlane.gauge s`: the gauge.
* `Skein.PuncturedHalfPlane.gaugedEndWeight_cornerTangle`: the gauged end weight of the arc
  around the origin with the labels `μ`, `ν` is `ρ(1) ρ(s) c₀ (μ - s ν)`.
* `Skein.PuncturedHalfPlane.edgeWeight s`: when `3 = 0` and `r² = -1` in the ring of
  coefficients, the gauged end weight is a linear form on the stated skein module of the
  half-plane without the origin.
* `Skein.PuncturedHalfPlane.edgeWeight_neg_one_mk_cornerTangle`,
  `Skein.PuncturedHalfPlane.edgeWeight_one_mk_cornerTangle`: its values on the arc around the
  origin with the states `μ`, `ν` are `μ + ν` for `s = -1` and `r⁻¹ (μ - ν)` for `s = 1`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace PuncturedHalfPlane

/-- The quotient `x₁ / |x₁|` of the second coordinate of a boundary point is `1` on the edge
`x₁ > 0` and `-1` on the edge `x₁ < 0`. -/
theorem val_one_div_abs {y : puncturedHalfPlane}
    (hy : y ∈ (𝓡∂ 2).boundary puncturedHalfPlane) :
    (y : EuclideanHalfSpace 2).val 1 / |(y : EuclideanHalfSpace 2).val 1| =
      if 0 < (y : EuclideanHalfSpace 2).val 1 then 1 else -1 := by
  by_cases hpos : 0 < (y : EuclideanHalfSpace 2).val 1
  · rw [if_pos hpos, abs_of_pos hpos, div_self hpos.ne']
  · have hn : (y : EuclideanHalfSpace 2).val 1 < 0 :=
      lt_of_le_of_ne (not_lt.1 hpos) (val_one_ne_zero_of_mem_boundary hy)
    rw [if_neg hpos, abs_of_neg hn, div_neg, div_self hn.ne]

/-- **A gauge of the ends of the half-plane without the origin.**  The gauged height of a point
at the height `t` over the boundary edge `x₁ > 0` is `2 + arctan t`, and over the boundary edge
`x₁ < 0` it is `-2 + arctan t`: all ends over the first edge lie above all ends over the second.
The sign of the first edge is `s`, that of the second is `1`. -/
def gauge (s : ℤˣ) : EndGauge ((𝓡∂ 2).boundary puncturedHalfPlane) where
  height p := 2 * ((p.1 : EuclideanHalfSpace 2).val 1 / |(p.1 : EuclideanHalfSpace 2).val 1|) +
    Real.arctan p.2
  sign y := if 0 < (y : EuclideanHalfSpace 2).val 1 then s else 1
  continuousOn_height := by
    have hf : Continuous fun p : puncturedHalfPlane × ℝ => (p.1 : EuclideanHalfSpace 2).val 1 :=
      continuous_val_one.comp (continuous_subtype_val.comp continuous_fst)
    refine ContinuousOn.add (ContinuousOn.mul continuousOn_const
      (hf.continuousOn.div hf.abs.continuousOn fun p hp =>
        abs_ne_zero.2 (val_one_ne_zero_of_mem_boundary hp.1)))
      (Real.continuous_arctan.comp continuous_snd).continuousOn
  height_lt_iff := by
    intro x hx y hy hcc t u
    have h := (connectedComponentIn_eq_iff hx hy).1 hcc
    change 2 * _ + Real.arctan t < 2 * _ + Real.arctan u ↔ t < u
    rw [val_one_div_abs hx, val_one_div_abs hy, if_congr h rfl rfl, add_lt_add_iff_left,
      Real.arctan_lt_arctan_iff]
  height_ne := by
    intro x hx y hy hcc t u
    have h : ¬(0 < (x : EuclideanHalfSpace 2).val 1 ↔ 0 < (y : EuclideanHalfSpace 2).val 1) :=
      fun h => hcc ((connectedComponentIn_eq_iff hx hy).2 h)
    change 2 * _ + Real.arctan t ≠ 2 * _ + Real.arctan u
    rw [val_one_div_abs hx, val_one_div_abs hy]
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.neg_pi_div_two_lt_arctan u
    have h4 := Real.arctan_lt_pi_div_two u
    have h5 := Real.pi_le_four
    by_cases hxp : 0 < (x : EuclideanHalfSpace 2).val 1
    · have hyp : ¬0 < (y : EuclideanHalfSpace 2).val 1 := fun hyp => h ⟨fun _ => hyp, fun _ => hxp⟩
      rw [if_pos hxp, if_neg hyp]
      intro e
      linarith
    · have hyp : 0 < (y : EuclideanHalfSpace 2).val 1 := by
        by_contra hyp
        exact h ⟨fun hx' => absurd hx' hxp, fun hy' => absurd hy' hyp⟩
      rw [if_neg hxp, if_pos hyp]
      intro e
      linarith
  sign_eq := by
    intro x hx y hy hcc
    exact if_congr ((connectedComponentIn_eq_iff hx hy).1 hcc) rfl rfl

variable {R : Type*} [CommRing R]

/-- The sign of a boundary point on the edge `x₁ > 0`. -/
theorem gauge_sign_of_pos (s : ℤˣ) {y : puncturedHalfPlane}
    (hy : 0 < (y : EuclideanHalfSpace 2).val 1) : (gauge s).sign y = s :=
  if_pos hy

/-- The sign of a boundary point on the edge `x₁ < 0`. -/
theorem gauge_sign_of_neg (s : ℤˣ) {y : puncturedHalfPlane}
    (hy : (y : EuclideanHalfSpace 2).val 1 < 0) : (gauge s).sign y = 1 :=
  if_neg (not_lt.2 hy.le)

/-- **The gauged end weight of the arc around the origin.**  The arc of parabola around the
origin with the label `μ` on its end over `(0, -1)` and the label `ν` on its end over `(0, 1)`
has the gauged end weight `ρ(1) ρ(s) c₀ (μ - s ν)`. -/
theorem gaugedEndWeight_cornerTangle (s : ℤˣ) (ρ : ℤˣ → R) (c₀ : R) (μ ν : ℤˣ) :
    (cornerTangle μ ν).gaugedEndWeight (gauge s) ρ c₀ =
      ρ 1 * ρ s * (c₀ * (((μ : ℤ) : R) - ((s : ℤ) : R) * ((ν : ℤ) : R))) := by
  have h0 : ((curve 0 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 = -1 := by
    change (arch (fun t => 2 * t - 1) 0).val 1 = -1
    rw [arch_val_one]
    norm_num
  have h1 : ((curve 1 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 = 1 := by
    change (arch (fun t => 2 * t - 1) 1).val 1 = 1
    rw [arch_val_one]
    norm_num
  have hs0 : (gauge s).sign (curve 0) = 1 := gauge_sign_of_neg s (by rw [h0]; norm_num)
  have hs1 : (gauge s).sign (curve 1) = s := gauge_sign_of_pos s (by rw [h1]; norm_num)
  have hh0 : (gauge s).height (curve 0, 0) = -2 := by
    change 2 * (((curve 0 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 /
      |((curve 0 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1|) + Real.arctan 0 = -2
    rw [h0, Real.arctan_zero]
    norm_num
  have hh1 : 0 < (gauge s).height (curve 1, 1) := by
    change 0 < 2 * (((curve 1 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 /
      |((curve 1 : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1|) + Real.arctan 1
    rw [h1, abs_one, div_one, mul_one]
    have := Real.neg_pi_div_two_lt_arctan 1
    have := Real.pi_le_four
    linarith
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  rw [(cornerTangle μ ν).gaugedEndWeight_eq (gauge s) ρ c₀ isTangleParam_cornerArc rfl
      (σ := fun _ b => bif b then ν else μ) rfl,
    EndGauge.paramWeight, EndGauge.endFactor, Fintype.prod_prod_type, Fin.prod_univ_one,
    Fintype.prod_bool, EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero]
  simp only [EndGauge.endHeight, EndGauge.endLabel, verticalBand, endParam, cond_true,
    cond_false, mul_zero, add_zero, hs0, hs1, hh0, one_mul, mul_one]
  have hsgn : SignType.sign ((gauge s).height (curve 1, 1) - -2) = 1 :=
    sign_pos (by linarith)
  rw [hsgn]
  simp only [SignType.coe_one, Int.cast_one, Units.val_mul, Int.cast_mul, mul_one]
  ring

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- A function on the signs with `ρ(s)² s = 1`, for a unit `r` with `r² = -1`: its value is `1`
at the sign `1` and `r` at the sign `-1`. -/
def signRoot (r : Rˣ) (s : ℤˣ) : R :=
  if s = 1 then 1 else r

/-- The value of the function at the sign `1` is `1`. -/
theorem signRoot_one (r : Rˣ) : signRoot r 1 = 1 :=
  if_pos rfl

/-- The value of the function at the sign `-1` is `r`. -/
theorem signRoot_neg_one (r : Rˣ) : signRoot r (-1) = r :=
  if_neg (by decide)

/-- The square of the value of the function at a sign `s`, times `s`, is `1`. -/
theorem signRoot_sq_mul {r : Rˣ} (hr : (r : R) ^ 2 = -1) (s : ℤˣ) :
    signRoot r s ^ 2 * ((s : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [signRoot_one]
    simp
  · rw [signRoot_neg_one, hr]
    simp

variable {r : Rˣ}

/-- **The linear forms on the stated skein module of the half-plane without the origin**, over
a ring with `3 = 0` and for a unit `r` with `r² = -1`: the gauged end weight for the gauge that
places the ends over the boundary edge `x₁ > 0` above the ends over the boundary edge `x₁ < 0`
and gives the sign `s` to the first edge and the sign `1` to the second. -/
def edgeWeight (s : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r →ₗ[R] R :=
  StatedSkein.gaugedEndWeightFunctional _ (gauge s) (signRoot r) (signRoot_sq_mul hr) r h3 hr

/-- The value of the linear forms on the class of the arc around the origin with the states
`μ`, `ν`. -/
theorem edgeWeight_mk_cornerTangle (s : ℤˣ) (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) :
    edgeWeight s h3 hr (StatedSkein.mk _ R r (cornerTangle μ ν)) =
      signRoot r s * (((r⁻¹ : Rˣ) : R) * (((μ : ℤ) : R) - ((s : ℤ) : R) * ((ν : ℤ) : R))) := by
  rw [edgeWeight, StatedSkein.gaugedEndWeightFunctional_mk, gaugedEndWeight_cornerTangle,
    signRoot_one, one_mul]

/-- For the sign `-1`, the value of the linear form on the class of the arc around the origin
with the states `μ`, `ν` is `μ + ν`. -/
theorem edgeWeight_neg_one_mk_cornerTangle (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) :
    edgeWeight (-1) h3 hr (StatedSkein.mk _ R r (cornerTangle μ ν)) =
      ((μ : ℤ) : R) + ((ν : ℤ) : R) := by
  rw [edgeWeight_mk_cornerTangle, signRoot_neg_one, ← mul_assoc, Units.mul_inv, one_mul]
  simp

/-- For the sign `1`, the value of the linear form on the class of the arc around the origin
with the states `μ`, `ν` is `r⁻¹ (μ - ν)`. -/
theorem edgeWeight_one_mk_cornerTangle (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) :
    edgeWeight 1 h3 hr (StatedSkein.mk _ R r (cornerTangle μ ν)) =
      ((r⁻¹ : Rˣ) : R) * (((μ : ℤ) : R) - ((ν : ℤ) : R)) := by
  rw [edgeWeight_mk_cornerTangle, signRoot_one, one_mul]
  simp

end PuncturedHalfPlane

end Skein
