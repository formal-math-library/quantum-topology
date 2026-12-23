/-
Strips beside an arc on the rim of the closed disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strips beside an arc of the rim

Beside an arc of the rim of the closed disc from the angle `a` to the angle `b` lies a strip
`I × [0, 2]`: at depth `v` the curve at height `v t (1 - t)` below the rim, over the angles of the
arc lengthened by `v δ` at both ends.  So the two short sides of the strip run along the rim, and
the part of depth less than `V` is the relatively open cap cut off by the curve of depth `V`.

## Main definitions

* `SkeinStructure.Guts.arcStrip`: the strip.
* `SkeinStructure.Guts.arcCap`: the open cap of a given depth.

## Main results

* `SkeinStructure.Guts.injOn_arcStrip`: the strip is embedded.
* `SkeinStructure.Guts.arcStrip_image_eq_arcCap`: its part of smaller depth is the cap.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The point of the closed disc at distance `r` from the centre in the direction `θ`. -/
def polarPoint (r : I) (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨(r : ℝ) • (Circle.exp θ : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg r.2.1]
    exact r.2.2⟩

/-- The point of polar coordinates depends continuously on them. -/
theorem continuous_polarPoint : Continuous fun p : I × ℝ => polarPoint p.1 p.2 :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))).subtype_mk _

/-- The distance of a point of polar coordinates from the centre. -/
theorem norm_polarPoint (r : I) (θ : ℝ) : ‖(polarPoint r θ : ℂ)‖ = r := by
  simp [polarPoint, abs_of_nonneg r.2.1]

/-- At distance one the point is the point of the angle. -/
theorem polarPoint_one (θ : ℝ) : polarPoint 1 θ = anglePoint θ :=
  Subtype.ext (by simp [polarPoint, anglePoint])

/-- Points off the centre with the same polar point have the same radius and direction. -/
theorem polarPoint_eq {r r' : I} {θ θ' : ℝ} (hr : r ≠ 0) (h : polarPoint r θ = polarPoint r' θ') :
    r = r' ∧ anglePoint θ = anglePoint θ' := by
  have hrr : r = r' := Subtype.ext (by
    simpa [norm_polarPoint] using congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h)
  subst hrr
  refine ⟨rfl, Subtype.ext ?_⟩
  have h' := congrArg Subtype.val h
  simp only [polarPoint] at h'
  exact smul_right_injective ℂ (fun e => hr (Subtype.ext e)) h'

/-- The distance in angle of a point of the disc from the angle `m`. -/
def angleDist (m : ℝ) (z : closedBall (0 : ℂ) 1) : ℝ :=
  Real.arccos (((z : ℂ) * (Circle.exp (-m) : ℂ)).re / ‖(z : ℂ)‖)

/-- The distance in angle is continuous off the centre. -/
theorem continuousAt_angleDist {m : ℝ} {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ≠ 0) :
    ContinuousAt (angleDist m) z :=
  Real.continuous_arccos.continuousAt.comp (f := fun w : closedBall (0 : ℂ) 1 =>
      ((w : ℂ) * (Circle.exp (-m) : ℂ)).re / ‖(w : ℂ)‖)
    ((Complex.continuous_re.comp (continuous_subtype_val.mul continuous_const)).continuousAt.div
      continuous_subtype_val.norm.continuousAt (norm_ne_zero_iff.2 hz))

/-- The distance in angle within half a turn. -/
theorem angleDist_polarPoint {m θ : ℝ} {r : I} (hr : r ≠ 0) (h : |θ - m| ≤ π) :
    angleDist m (polarPoint r θ) = |θ - m| := by
  have hr' : (r : ℝ) ≠ 0 := fun e => hr (Subtype.ext e)
  rw [angleDist, norm_polarPoint]
  have : ((polarPoint r θ : ℂ) * (Circle.exp (-m) : ℂ)).re = r * Real.cos (θ - m) := by
    rw [polarPoint, smul_mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, Complex.smul_re,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, smul_eq_mul, sub_eq_add_neg]
  rw [this, mul_div_cancel_left₀ _ hr', ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

/-- Every point has polar coordinates within half a turn of any angle. -/
theorem exists_polarPoint_eq (z : closedBall (0 : ℂ) 1) (m : ℝ) :
    ∃ θ, |θ - m| ≤ π ∧
      z = polarPoint ⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩ θ := by
  obtain ⟨n, hn⟩ := exists_int_add_mem_Ico (Complex.arg z) (m - π)
  refine ⟨Complex.arg z + n * (2 * π), abs_le.2 ⟨by linarith [hn.1], by linarith [hn.2]⟩,
    Subtype.ext ?_⟩
  have he : (Circle.exp (Complex.arg z + n * (2 * π)) : ℂ) = Circle.exp (Complex.arg z) := by
    rw [Circle.exp_eq_exp.2 ⟨n, rfl⟩]
  simp only [polarPoint, Complex.real_smul]
  rw [he, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

variable (a b δ : ℝ)

/-- Half the arc, signed, lengthened by `v δ`. -/
def halfWidth (v : ℝ) : ℝ :=
  (b - a) / 2 + v * δ * ((b - a) / |b - a|)

/-- The point `(t, v)` of the strip beside the arc from `a` to `b`. -/
def arcStrip (p : I × ℝ) : closedBall (0 : ℂ) 1 :=
  polarPoint (projIcc (0 : ℝ) 1 zero_le_one (1 - p.2 * (p.1 * (1 - p.1))))
    ((a + b) / 2 + (2 * (p.1 : ℝ) - 1) * halfWidth a b δ p.2)

/-- The open cap of depth `V` beside the arc. -/
def arcCap (V : ℝ) : Set (closedBall (0 : ℂ) 1) :=
  {z | 1 / 2 < ‖(z : ℂ)‖ ∧
    1 - ‖(z : ℂ)‖ < V / 4 * (1 - (angleDist ((a + b) / 2) z / (|b - a| / 2 + V * δ)) ^ 2)}

/-- The strip is continuous. -/
theorem continuous_arcStrip : Continuous (arcStrip a b δ) :=
  continuous_polarPoint.comp (f := fun p : I × ℝ =>
      ((projIcc (0 : ℝ) 1 zero_le_one (1 - p.2 * (p.1 * (1 - p.1))),
        (a + b) / 2 + (2 * (p.1 : ℝ) - 1) * halfWidth a b δ p.2) : I × ℝ))
    ((continuous_projIcc.comp (by fun_prop)).prodMk (by unfold halfWidth; fun_prop))

/-- The cap is open. -/
theorem isOpen_arcCap (V : ℝ) : IsOpen (arcCap a b δ V) := by
  let S : Set (closedBall (0 : ℂ) 1) := {z | 1 / 2 < ‖(z : ℂ)‖}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_subtype_val.norm
  have hc : ContinuousOn (fun z : closedBall (0 : ℂ) 1 => 1 - ‖(z : ℂ)‖ - V / 4 *
      (1 - (angleDist ((a + b) / 2) z / (|b - a| / 2 + V * δ)) ^ 2)) S := by
    intro z hz
    have hd : ContinuousAt (angleDist ((a + b) / 2)) z := continuousAt_angleDist fun e => by
      simp only [S, mem_ofPred_eq, e, norm_zero] at hz
      norm_num at hz
    exact (((continuousAt_const.sub continuous_subtype_val.norm.continuousAt).sub
      (continuousAt_const.mul (continuousAt_const.sub
        ((hd.div_const _).pow 2))))).continuousWithinAt
  convert hc.isOpen_inter_preimage hS (isOpen_Iio (a := (0 : ℝ))) using 1
  ext z
  simp only [arcCap, S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, sub_neg]

variable {a b δ}

/-- The lengthened half arc has the length it should have. -/
theorem abs_halfWidth (hab : a ≠ b) (hδ : 0 ≤ δ) {v : ℝ} (hv : 0 ≤ v) :
    |halfWidth a b δ v| = |b - a| / 2 + v * δ := by
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have h0 : 0 < |b - a| := abs_pos.2 hne
  have : halfWidth a b δ v = (b - a) / |b - a| * (|b - a| / 2 + v * δ) := by
    rw [halfWidth]
    field_simp
  rw [this, abs_mul, abs_div, abs_abs, div_self h0.ne', one_mul,
    abs_of_nonneg (by positivity)]

/-- The distance of a point of the strip below the rim. -/
theorem depth_mem {p : I × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    0 ≤ p.2 * (p.1 * (1 - p.1)) ∧ p.2 * (p.1 * (1 - p.1)) ≤ 1 / 2 := by
  have h1 : 0 ≤ (p.1 : ℝ) * (1 - p.1) := mul_nonneg p.1.2.1 (by linarith [p.1.2.2])
  have h2 : (p.1 : ℝ) * (1 - p.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * (p.1 : ℝ) - 1)]
  exact ⟨mul_nonneg hp.1 h1, by nlinarith [hp.1, hp.2]⟩

/-- The distance of a point of the strip from the centre. -/
theorem norm_arcStrip {p : I × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    ‖(arcStrip a b δ p : ℂ)‖ = 1 - p.2 * (p.1 * (1 - p.1)) := by
  obtain ⟨h0, h1⟩ := depth_mem hp
  rw [arcStrip, norm_polarPoint, coe_projIcc, max_eq_right (le_min zero_le_one (by linarith)),
    min_eq_right (by linarith)]

/-- Points of the strip stay off the centre. -/
theorem arcStrip_radius_ne_zero {p : I × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    projIcc (0 : ℝ) 1 zero_le_one (1 - p.2 * (p.1 * (1 - p.1))) ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  rw [coe_projIcc, max_eq_right (le_min zero_le_one (by linarith [(depth_mem hp).2])),
    min_eq_right (by linarith [(depth_mem hp).1]), Icc.coe_zero] at h'
  linarith [(depth_mem hp).2]

/-- At depth zero the strip is the arc. -/
theorem arcStrip_zero (t : I) : arcStrip a b δ (t, 0) = rimArc a b t := by
  rw [rimArc, ← polarPoint_one, arcStrip]
  congr 1
  · simp
  · simp only [halfWidth]
    ring

/-- The offset of a point of the strip from the middle of the arc. -/
theorem abs_strip_offset (hab : a ≠ b) (hδ : 0 ≤ δ) {p : I × ℝ} (hv : 0 ≤ p.2) :
    |(2 * (p.1 : ℝ) - 1) * halfWidth a b δ p.2| =
      |2 * (p.1 : ℝ) - 1| * (|b - a| / 2 + p.2 * δ) := by
  rw [abs_mul, abs_halfWidth hab hδ hv]

/-- The distance in angle of a point of the strip from the middle of the arc. -/
theorem angleDist_arcStrip (hab : a ≠ b) (hδ : 0 ≤ δ) (hfit : |b - a| / 2 + 2 * δ < π)
    {p : I × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    angleDist ((a + b) / 2) (arcStrip a b δ p) = |2 * (p.1 : ℝ) - 1| * (|b - a| / 2 + p.2 * δ) := by
  have hle : |2 * (p.1 : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
  rw [arcStrip, angleDist_polarPoint (arcStrip_radius_ne_zero hp),
    add_sub_cancel_left, abs_strip_offset hab hδ hp.1]
  rw [add_sub_cancel_left, abs_strip_offset hab hδ hp.1]
  calc |2 * (p.1 : ℝ) - 1| * (|b - a| / 2 + p.2 * δ) ≤ 1 * (|b - a| / 2 + 2 * δ) := by
        refine mul_le_mul hle (by nlinarith [hp.2]) ?_ zero_le_one
        nlinarith [abs_nonneg (b - a), hp.1]
    _ ≤ π := by linarith

/-- The strip of depth at most two is embedded. -/
theorem injOn_arcStrip (hab : a ≠ b) (hδ : 0 < δ) (hfit : |b - a| / 2 + 2 * δ < π) :
    InjOn (arcStrip a b δ) (univ ×ˢ Icc (0 : ℝ) 2) := by
  rintro ⟨t, v⟩ ⟨-, hv⟩ ⟨t', v'⟩ ⟨-, hv'⟩ h
  have hn : v * (t * (1 - t)) = v' * (t' * (1 - t')) := by
    have := congrArg (fun z : closedBall (0 : ℂ) 1 => ‖(z : ℂ)‖) h
    simpa [norm_arcStrip hv, norm_arcStrip hv'] using this
  have hd : |2 * (t : ℝ) - 1| * (|b - a| / 2 + v * δ) =
      |2 * (t' : ℝ) - 1| * (|b - a| / 2 + v' * δ) := by
    rw [← angleDist_arcStrip hab hδ.le hfit (p := (t, v)) hv,
      ← angleDist_arcStrip hab hδ.le hfit (p := (t', v')) hv', h]
  have hH : 0 < |b - a| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hab.symm))
  -- the deeper of two points is the less far along, which the heights forbid
  have key : ∀ (s s' : I) (u u' : ℝ), 0 ≤ u → u < u' →
      u * (s * (1 - s)) = u' * (s' * (1 - s')) →
      |2 * (s : ℝ) - 1| * (|b - a| / 2 + u * δ) =
        |2 * (s' : ℝ) - 1| * (|b - a| / 2 + u' * δ) → False := by
    intro s s' u u' hu huu hn hd
    set x := |2 * (s : ℝ) - 1|
    set x' := |2 * (s' : ℝ) - 1|
    have hx : x ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have hA : 0 < |b - a| / 2 + u * δ := by positivity
    have hAA : |b - a| / 2 + u * δ < |b - a| / 2 + u' * δ := by nlinarith
    have hx' : 0 ≤ x' := abs_nonneg _
    have hxx : x' ≤ x := by nlinarith
    have hn' : u * (1 - x ^ 2) = u' * (1 - x' ^ 2) := by
      simp only [x, x', sq_abs]
      linarith
    rcases hxx.lt_or_eq with hlt | heq
    · have h1 : 1 - x ^ 2 < 1 - x' ^ 2 := by nlinarith
      have h2 : 0 ≤ 1 - x ^ 2 := by nlinarith
      have h3 : u * (1 - x' ^ 2) < u' * (1 - x' ^ 2) :=
        mul_lt_mul_of_pos_right huu (h2.trans_lt h1)
      have h4 : u * (1 - x ^ 2) ≤ u * (1 - x' ^ 2) := mul_le_mul_of_nonneg_left h1.le hu
      linarith
    · have hx0 : x = 0 := by
        rw [heq] at hd
        nlinarith
      rw [heq, hx0] at hn'
      nlinarith
  obtain rfl : v = v' := by
    rcases lt_trichotomy v v' with hlt | heq | hlt
    · exact (key t t' v v' hv.1 hlt hn hd).elim
    · exact heq
    · exact (key t' t v' v hv'.1 hlt hn.symm hd.symm).elim
  obtain ⟨-, he⟩ := polarPoint_eq (arcStrip_radius_ne_zero hv) h
  obtain ⟨n, hn'⟩ := anglePoint_eq_iff.1 he
  have hne : halfWidth a b δ v ≠ 0 := by
    rw [← abs_pos, abs_halfWidth hab hδ.le hv.1]
    nlinarith [hv.1]
  have hlt : |((t : ℝ) - t') * (2 * halfWidth a b δ v)| < 2 * π := by
    rw [abs_mul, abs_mul, abs_halfWidth hab hδ.le hv.1, abs_two]
    have h1 : |(t : ℝ) - t'| ≤ 1 :=
      abs_le.2 ⟨by linarith [t.2.1, t'.2.2], by linarith [t.2.2, t'.2.1]⟩
    calc |(t : ℝ) - t'| * (2 * (|b - a| / 2 + v * δ))
        ≤ 1 * (2 * (|b - a| / 2 + v * δ)) := by gcongr; nlinarith [hv.1]
      _ < 2 * π := by nlinarith [hv.2]
  simp only at hn'
  rw [show ((t : ℝ) - t') * (2 * halfWidth a b δ v) = n * (2 * π) by linarith, abs_mul,
    abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at hlt
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  subst hn0
  refine Prod.ext (Subtype.ext ?_) rfl
  have : ((t : ℝ) - t') * (2 * halfWidth a b δ v) = 0 := by push_cast at hn'; linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_ne_zero two_ne_zero hne))

/-- The depth of a point of the cap: the height at which the curves of the strip pass it. -/
theorem exists_depth {H V d u : ℝ} (hH : 0 < H) (hδ : 0 < δ) (hV : 0 < V)
    (hu0 : 0 ≤ u) (hu : u < V / 4 * (1 - (d / (H + V * δ)) ^ 2)) (hdV : d < H + V * δ) :
    ∃ v ∈ Ico 0 V, d ≤ H + v * δ ∧ u = v * ((1 - (d / (H + v * δ)) ^ 2) / 4) := by
  rcases hu0.lt_or_eq with hpos | hzero
  · let f : ℝ → ℝ := fun v => v * (max 0 (1 - (d / (H + v * δ)) ^ 2) / 4)
    have hfc : ContinuousOn f (Icc 0 V) := fun v hv => by
      have hne : H + v * δ ≠ 0 := (add_pos_of_pos_of_nonneg hH (mul_nonneg hv.1 hδ.le)).ne'
      have h1 : ContinuousAt (fun v => d / (H + v * δ)) v :=
        continuousAt_const.div (by fun_prop) hne
      have h2 : ContinuousAt (fun v => max 0 (1 - (d / (H + v * δ)) ^ 2) / 4) v :=
        ((continuous_const.max continuous_id).continuousAt.comp
          (f := fun v => 1 - (d / (H + v * δ)) ^ 2)
        (continuousAt_const.sub (h1.pow 2))).div_const 4
      exact (continuousAt_id.mul h2).continuousWithinAt
    have hfV : u < f V := by
      have h := mul_le_mul_of_nonneg_left
        (le_max_right 0 (1 - (d / (H + V * δ)) ^ 2)) (div_nonneg hV.le (by norm_num : (0 : ℝ) ≤ 4))
      show u < V * (max 0 (1 - (d / (H + V * δ)) ^ 2) / 4)
      linarith
    have hf0 : f 0 = 0 := zero_mul _
    obtain ⟨v, hv, hfv⟩ := intermediate_value_Ico hV.le hfc ⟨hf0.trans_le hu0, hfV⟩
    change v * (max 0 (1 - (d / (H + v * δ)) ^ 2) / 4) = u at hfv
    have hmax : 0 < 1 - (d / (H + v * δ)) ^ 2 := by
      by_contra hle
      rw [max_eq_left (not_lt.1 hle), zero_div, mul_zero] at hfv
      linarith
    rw [max_eq_right hmax.le] at hfv
    refine ⟨v, hv, ?_, hfv.symm⟩
    have hden : 0 < H + v * δ := add_pos_of_pos_of_nonneg hH (mul_nonneg hv.1 hδ.le)
    by_contra hlt
    linarith [one_le_pow₀ (n := 2) ((one_le_div hden).2 (not_le.1 hlt).le)]
  · refine ⟨max 0 ((d - H) / δ), ⟨le_max_left _ _, max_lt hV ?_⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hδ]
      linarith
    · have := le_max_right (0 : ℝ) ((d - H) / δ)
      rw [div_le_iff₀ hδ] at this
      linarith
    · rcases le_total d H with hle | hge
      · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) hδ.le), zero_mul,
          hzero]
      · rw [max_eq_right (div_nonneg (sub_nonneg.2 hge) hδ.le), div_mul_cancel₀ _ hδ.ne',
          add_sub_cancel, div_self (hH.trans_le hge).ne', ← hzero]
        ring

/-- The strip of depth less than `V` is the cap of depth `V`. -/
theorem arcStrip_image_eq_arcCap (hab : a ≠ b) (hδ : 0 < δ) (hfit : |b - a| / 2 + 2 * δ < π)
    {V : ℝ} (hV : 0 < V) (hV2 : V ≤ 2) :
    arcStrip a b δ '' (univ ×ˢ Ico (0 : ℝ) V) = arcCap a b δ V := by
  have hH : 0 < |b - a| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hab.symm))
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, v⟩, ⟨-, hv0, hvV⟩, rfl⟩
    have hv : v ∈ Icc (0 : ℝ) 2 := ⟨hv0, by linarith⟩
    have hd : (0 : ℝ) ≤ v * (t * (1 - t)) ∧ v * (t * (1 - t)) ≤ 1 / 2 := depth_mem (p := (t, v)) hv
    refine ⟨?_, ?_⟩
    · rw [norm_arcStrip (p := (t, v)) hv]
      rcases hd.2.lt_or_eq with h | h
      · show (1 : ℝ) / 2 < 1 - v * (t * (1 - t))
        linarith
      · have : (t : ℝ) * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * (t : ℝ) - 1)]
        nlinarith
    rw [norm_arcStrip (p := (t, v)) hv, angleDist_arcStrip hab hδ.le hfit (p := (t, v)) hv,
      sub_sub_cancel]
    dsimp only
    set x := |2 * (t : ℝ) - 1| with hx
    have hx1 : x ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hx2 : (t : ℝ) * (1 - t) = (1 - x ^ 2) / 4 := by rw [hx, sq_abs]; ring
    set r := (|b - a| / 2 + v * δ) / (|b - a| / 2 + V * δ)
    have hr0 : 0 ≤ r := div_nonneg (by positivity) (by positivity)
    have hr1 : r < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
    rw [mul_div_assoc, hx2]
    have hxr : (x * r) ^ 2 < 1 := by
      have : x * r < 1 := by nlinarith [abs_nonneg (2 * (t : ℝ) - 1)]
      nlinarith [mul_nonneg (abs_nonneg (2 * (t : ℝ) - 1)) hr0]
    have hle : (x * r) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
    nlinarith
  · rintro z ⟨hz, hu⟩
    have hz0 : (z : ℂ) ≠ 0 := fun e => by
      rw [e, norm_zero] at hz
      norm_num at hz
    obtain ⟨θ, hθ, hzθ⟩ := exists_polarPoint_eq z ((a + b) / 2)
    have hr0 : (⟨‖(z : ℂ)‖, norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩ : I) ≠ 0 :=
      fun e => hz0 (norm_eq_zero.1 (congrArg Subtype.val e))
    have hdist : angleDist ((a + b) / 2) z = |θ - (a + b) / 2| := by
      conv_lhs => rw [hzθ]
      exact angleDist_polarPoint hr0 hθ
    set d := |θ - (a + b) / 2| with hd
    set u := 1 - ‖(z : ℂ)‖ with hu'
    have hu0 : 0 ≤ u := sub_nonneg.2 (mem_closedBall_zero_iff.1 z.2)
    rw [hdist] at hu
    have hdV : d < |b - a| / 2 + V * δ := by
      have hden : 0 < |b - a| / 2 + V * δ := by positivity
      by_contra hge
      have : 1 ≤ (d / (|b - a| / 2 + V * δ)) ^ 2 :=
        one_le_pow₀ ((one_le_div hden).2 (not_lt.1 hge))
      nlinarith
    obtain ⟨v, hv, hdv, huv⟩ := exists_depth (δ := δ) hH hδ hV hu0 hu hdV
    have hw := abs_halfWidth hab hδ.le (δ := δ) hv.1
    have hw0 : halfWidth a b δ v ≠ 0 := by
      rw [← abs_pos, hw]
      nlinarith [hv.1]
    set x := (θ - (a + b) / 2) / halfWidth a b δ v with hx
    have habs : |x| = d / (|b - a| / 2 + v * δ) := by rw [hx, abs_div, hw]
    have hx1 : |x| ≤ 1 := by
      rw [habs]
      exact (div_le_one (by nlinarith [hv.1])).2 hdv
    obtain ⟨hxl, hxu⟩ := abs_le.1 hx1
    refine ⟨(⟨(1 + x) / 2, by linarith, by linarith⟩, v), ⟨trivial, hv⟩, ?_⟩
    conv_rhs => rw [hzθ]
    rw [arcStrip]
    congr 1
    · refine Subtype.ext ?_
      have hval : v * ((1 + x) / 2 * (1 - (1 + x) / 2)) = u := by
        rw [huv, ← habs, sq_abs]
        ring
      rw [coe_projIcc]
      simp only [hval, hu', sub_sub_cancel]
      rw [min_eq_right (mem_closedBall_zero_iff.1 z.2), max_eq_right (norm_nonneg _)]
    · show (a + b) / 2 + (2 * ((1 + x) / 2) - 1) * halfWidth a b δ v = θ
      rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left, hx, div_mul_cancel₀ _ hw0]
      ring

/-- Every direction of the strip is on the arc lengthened by `2 δ` at both ends. -/
theorem exists_arcStrip_direction (hab : a ≠ b) (hδ : 0 ≤ δ) {p : I × ℝ}
    (hp : p.2 ∈ Icc (0 : ℝ) 2) :
    ∃ (r : I) (s : I), r ≠ 0 ∧ arcStrip a b δ p = polarPoint r
      ((a + b) / 2 + (2 * (s : ℝ) - 1) * halfWidth a b δ 2) := by
  have h2 : 0 < |halfWidth a b δ 2| := by
    rw [abs_halfWidth hab hδ zero_le_two]
    have := abs_pos.2 (sub_ne_zero.2 hab.symm)
    positivity
  set x := (2 * (p.1 : ℝ) - 1) * halfWidth a b δ p.2 / halfWidth a b δ 2
  have hx : |x| ≤ 1 := by
    rw [abs_div, div_le_one h2, abs_strip_offset hab hδ hp.1, abs_halfWidth hab hδ zero_le_two]
    calc _ ≤ 1 * (|b - a| / 2 + p.2 * δ) := mul_le_mul_of_nonneg_right
          (abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
          (by nlinarith [abs_nonneg (b - a), hp.1])
      _ ≤ _ := by nlinarith [hp.2]
  obtain ⟨hl, hu⟩ := abs_le.1 hx
  refine ⟨_, ⟨(1 + x) / 2, by linarith, by linarith⟩, arcStrip_radius_ne_zero hp,
    ?_⟩
  rw [arcStrip]
  congr 1
  show _ = (a + b) / 2 + (2 * ((1 + x) / 2) - 1) * halfWidth a b δ 2
  rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left, div_mul_cancel₀ _ (abs_pos.1 h2)]

end SkeinStructure.Guts

end
