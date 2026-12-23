/-
Smoothly rounded corners of polygons.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftMax
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Module

/-!
# Rounded corners

A corner between two straight edges is replaced by a convex arc.  The arc is smooth and immersed,
agrees with the two edges outside a parameter interval of length `2 ε` and meets a straight line
at most twice, so rounding keeps the number of crossings of a polygon quadratic in its edges.

## Main results

* `LowDimensionalTopology.cornerArc`: the arc, for a vertex and the two edge vectors.
* `LowDimensionalTopology.deriv_cornerArc_ne_zero`, `LowDimensionalTopology.cornerArc_injective`.
* `LowDimensionalTopology.ncard_cornerArc_level_le_two`: a line meets the arc at most twice.
-/

open Set HandleCalculus
open scoped ContDiff

noncomputable section

namespace LowDimensionalTopology

/-- The smooth ramp: zero left of `-ε`, the identity right of `ε`, with slope between zero and
one. -/
def cornerRamp (ε x : ℝ) : ℝ := (x + softAbs ε x) / 2

/-- The ramp has the derivative `(1 + softSign ε x) / 2`. -/
theorem hasDerivAt_cornerRamp (ε x : ℝ) :
    HasDerivAt (cornerRamp ε) ((1 + softSign ε x) / 2) x :=
  ((hasDerivAt_id x).add (hasDerivAt_softAbs ε x)).div_const 2

/-- The ramp is smooth. -/
theorem contDiff_cornerRamp (ε : ℝ) : ContDiff ℝ ∞ (cornerRamp ε) :=
  (contDiff_id.add (contDiff_softAbs ε)).div_const 2

/-- The ramp vanishes left of `-ε`. -/
theorem cornerRamp_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) : cornerRamp ε x = 0 := by
  rw [cornerRamp, softAbs_of_le hε hx]; ring

/-- The ramp is the identity right of `ε`. -/
theorem cornerRamp_of_ge {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : cornerRamp ε x = x := by
  rw [cornerRamp, softAbs_eq_abs hε (hx.trans (le_abs_self x)), abs_of_nonneg (hε.le.trans hx)]
  ring

/-- The slope of the ramp lies between zero and one. -/
theorem cornerRamp_slope_mem (ε x : ℝ) : (1 + softSign ε x) / 2 ∈ Icc (0 : ℝ) 1 := by
  have := abs_le.1 (abs_softSign_le_one ε x)
  constructor <;> linarith

/-- The ramp is convex. -/
theorem convexOn_cornerRamp {ε : ℝ} (hε : 0 < ε) : ConvexOn ℝ univ (cornerRamp ε) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun x => (hasDerivAt_cornerRamp ε x).differentiableAt) fun x y hxy => ?_
  rw [(hasDerivAt_cornerRamp ε x).deriv, (hasDerivAt_cornerRamp ε y).deriv, softSign, softSign]
  have h₁ := Real.smoothTransition.monotone
    (show (x + ε) / (2 * ε) ≤ (y + ε) / (2 * ε) by gcongr)
  have h₂ := Real.smoothTransition.monotone
    (show (-y + ε) / (2 * ε) ≤ (-x + ε) / (2 * ε) by gcongr)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rounded corner at `v` between the edge arriving with vector `e` and the edge leaving with
vector `f`. -/
def cornerArc (ε : ℝ) (v e f : E) (x : ℝ) : E := v + x • e + cornerRamp ε x • (f - e)

/-- The rounded corner is smooth. -/
theorem contDiff_cornerArc (ε : ℝ) (v e f : E) : ContDiff ℝ ∞ (cornerArc ε v e f) :=
  (contDiff_const.add (contDiff_id.smul contDiff_const)).add
    ((contDiff_cornerRamp ε).smul contDiff_const)

/-- Before the corner the arc runs along the arriving edge. -/
theorem cornerArc_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) (v e f : E) :
    cornerArc ε v e f x = v + x • e := by
  rw [cornerArc, cornerRamp_of_le hε hx, zero_smul, add_zero]

/-- After the corner the arc runs along the leaving edge. -/
theorem cornerArc_of_ge {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) (v e f : E) :
    cornerArc ε v e f x = v + x • f := by
  rw [cornerArc, cornerRamp_of_ge hε hx, smul_sub]; abel

/-- The velocity of the rounded corner is a convex combination of the two edge vectors. -/
theorem hasDerivAt_cornerArc (ε : ℝ) (v e f : E) (x : ℝ) :
    HasDerivAt (cornerArc ε v e f)
      ((1 - (1 + softSign ε x) / 2) • e + ((1 + softSign ε x) / 2) • f) x := by
  have h := (((hasDerivAt_id x).smul_const e).const_add v).add
    ((hasDerivAt_cornerRamp ε x).smul_const (f - e))
  exact h.congr_deriv (by module)

/-- The rounded corner is immersed if zero is no convex combination of the two edge vectors. -/
theorem deriv_cornerArc_ne_zero {v e f : E} (h : (0 : E) ∉ segment ℝ e f) (ε x : ℝ) :
    deriv (cornerArc ε v e f) x ≠ 0 := by
  rw [(hasDerivAt_cornerArc ε v e f x).deriv]
  intro h0
  have hm := cornerRamp_slope_mem ε x
  exact h ⟨_, _, by linarith [hm.2], hm.1, by ring, h0⟩

/-- Between independent edge vectors the rounded corner does not meet itself. -/
theorem cornerArc_injective {v e f : E} (h : LinearIndependent ℝ ![e, f]) (ε : ℝ) :
    Function.Injective (cornerArc ε v e f) := by
  intro x y hxy
  have h0 : ((x - cornerRamp ε x) - (y - cornerRamp ε y)) • e +
      (cornerRamp ε x - cornerRamp ε y) • f = 0 := by
    have := sub_eq_zero.2 hxy
    simp only [cornerArc] at this
    rw [← this]
    module
  have h₁ := LinearIndependent.pair_iff.1 h _ _ h0
  linarith [h₁.1, h₁.2]

/-- A convex function on the line takes a value at most twice, if it takes it finitely often. -/
theorem ncard_level_le_two_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {c : ℝ}
    (hfin : {x | g x = c}.Finite) : {x | g x = c}.ncard ≤ 2 := by
  by_contra hlt
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := (Set.two_lt_ncard_iff hfin).1 (not_le.1 hlt)
  -- sort the three points
  have key : ∀ a b d : ℝ, g a = c → g b = c → g d = c → a < b → b < d → False := by
    intro a b d ha hb hd hab hbd
    refine Icc_infinite hbd (hfin.subset fun x hx => ?_)
    rcases hx.1.eq_or_lt with rfl | hbx
    · exact hb
    rcases hx.2.eq_or_lt with rfl | hxd
    · exact hd
    have h₁ := hg.slope_mono_adjacent (mem_univ a) (mem_univ x) hab hbx
    have h₂ := hg.slope_mono_adjacent (mem_univ b) (mem_univ d) hbx hxd
    rw [ha, hb, sub_self, zero_div, le_div_iff₀ (by linarith), zero_mul] at h₁
    rw [hb, hd, div_le_div_iff₀ (by linarith) (by linarith)] at h₂
    exact le_antisymm (by nlinarith) (by linarith)
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne had with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hbd with h₃ | h₃
  all_goals first
    | exact key a b d ha hb hd (by linarith) (by linarith)
    | exact key a d b ha hd hb (by linarith) (by linarith)
    | exact key b a d hb ha hd (by linarith) (by linarith)
    | exact key b d a hb hd ha (by linarith) (by linarith)
    | exact key d a b hd ha hb (by linarith) (by linarith)
    | exact key d b a hd hb ha (by linarith) (by linarith)

/-- **A straight line meets a rounded corner at most twice**, if it meets it finitely often. -/
theorem ncard_cornerArc_level_le_two {ε : ℝ} (hε : 0 < ε) (φ : E →ₗ[ℝ] ℝ) (v e f : E) {c : ℝ}
    (hfin : {x | φ (cornerArc ε v e f x) = c}.Finite) :
    {x | φ (cornerArc ε v e f x) = c}.ncard ≤ 2 := by
  have hval : ∀ x, φ (cornerArc ε v e f x) = φ v + x * φ e + cornerRamp ε x * φ (f - e) :=
    fun x => by simp [cornerArc]
  rcases le_total 0 (φ (f - e)) with hδ | hδ
  · refine ncard_level_le_two_of_convexOn (g := fun x => φ (cornerArc ε v e f x)) ?_ hfin
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := mul_le_mul_of_nonneg_right
      ((convexOn_cornerRamp hε).2 (mem_univ x) (mem_univ y) ha hb hab) hδ
    simp only [hval, smul_eq_mul] at this ⊢
    obtain rfl : b = 1 - a := by linarith
    linarith
  · have e' : {x | φ (cornerArc ε v e f x) = c} = {x | -φ (cornerArc ε v e f x) = -c} := by
      ext x; simp
    rw [e'] at hfin ⊢
    refine ncard_level_le_two_of_convexOn (g := fun x => -φ (cornerArc ε v e f x)) ?_ hfin
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have := mul_le_mul_of_nonpos_right
      ((convexOn_cornerRamp hε).2 (mem_univ x) (mem_univ y) ha hb hab) hδ
    simp only [hval, smul_eq_mul] at this ⊢
    obtain rfl : b = 1 - a := by linarith
    linarith

end LowDimensionalTopology
