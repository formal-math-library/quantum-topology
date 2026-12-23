import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Polygons with rounded corners

A sequence of points `P : ℤ → W` of a real normed space gives the smooth curve `rounded P`, which
at integer times is near the vertices and which runs along the segment from `P i` to `P (i + 1)`
at the times between `i + 1/4` and `i + 3/4`. It depends linearly on the vertices, so moving them
linearly gives a smooth family of curves.
-/

noncomputable section

open Set Real MeasureTheory Filter
open scoped ContDiff Topology

namespace Canon

/-- The weight of the outgoing edge at the corner: it rises from `0` at `-1/4` to `1` at `1/4`. -/
def cornerWeight (t : ℝ) : ℝ := smoothTransition (2 * t + 1 / 2)

lemma continuous_cornerWeight : Continuous cornerWeight :=
  smoothTransition.continuous.comp (by fun_prop)

lemma cornerWeight_mem_Icc (t : ℝ) : cornerWeight t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma cornerWeight_of_le {t : ℝ} (h : t ≤ -(1 / 4)) : cornerWeight t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

lemma cornerWeight_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : cornerWeight t = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The weights at opposite times add up to one. -/
lemma cornerWeight_add_neg (t : ℝ) : cornerWeight t + cornerWeight (-t) = 1 := by
  have h := expNegInvGlue.nonneg
  simp only [cornerWeight, smoothTransition]
  rw [show (1 : ℝ) - (2 * t + 1 / 2) = 2 * -t + 1 / 2 by ring,
    show (1 : ℝ) - (2 * -t + 1 / 2) = 2 * t + 1 / 2 by ring,
    add_comm (expNegInvGlue (2 * -t + 1 / 2)) (expNegInvGlue (2 * t + 1 / 2)), ← add_div]
  refine div_self ?_
  have := smoothTransition.pos_denom (2 * t + 1 / 2)
  rw [show (1 : ℝ) - (2 * t + 1 / 2) = 2 * -t + 1 / 2 by ring] at this
  exact this.ne'

/-- The rounded ramp: the primitive of the weight that vanishes before the corner, hence is the
identity after it. -/
def edgeRamp (t : ℝ) : ℝ := ∫ u in (-(1 / 4) : ℝ)..t, cornerWeight u

lemma hasDerivAt_edgeRamp (t : ℝ) : HasDerivAt edgeRamp (cornerWeight t) t :=
  (continuous_cornerWeight.integral_hasStrictDerivAt _ t).hasDerivAt

lemma deriv_edgeRamp : deriv edgeRamp = cornerWeight :=
  funext fun t => (hasDerivAt_edgeRamp t).deriv

/-- The rounded ramp is smooth. -/
lemma contDiff_edgeRamp : ContDiff ℝ ∞ edgeRamp :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_edgeRamp t).differentiableAt, by
    rw [deriv_edgeRamp]
    exact smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)⟩

lemma edgeRamp_of_le {t : ℝ} (h : t ≤ -(1 / 4)) : edgeRamp t = 0 := by
  rw [edgeRamp, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => ?_]
  · simp
  · rw [uIcc_of_ge h] at hu
    exact cornerWeight_of_le hu.2

lemma edgeRamp_quarter : edgeRamp (1 / 4) = 1 / 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable cornerWeight volume a b :=
    fun a b => continuous_cornerWeight.intervalIntegrable a b
  have hi' : IntervalIntegrable (fun u => cornerWeight (-u)) volume (-(1 / 4)) (1 / 4) :=
    (continuous_cornerWeight.comp continuous_neg).intervalIntegrable _ _
  have h := intervalIntegral.integral_comp_neg (a := -(1 / 4 : ℝ)) (b := 1 / 4) cornerWeight
  rw [neg_neg] at h
  have hs := intervalIntegral.integral_add (hi (-(1 / 4)) (1 / 4)) hi'
  simp only [cornerWeight_add_neg, intervalIntegral.integral_const, smul_eq_mul, mul_one, h] at hs
  rw [edgeRamp]
  linarith

lemma edgeRamp_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : edgeRamp t = t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable cornerWeight volume a b :=
    fun a b => continuous_cornerWeight.intervalIntegrable a b
  rw [edgeRamp, ← intervalIntegral.integral_add_adjacent_intervals (hi _ (1 / 4)) (hi _ t),
    intervalIntegral.integral_congr (a := 1 / 4) (b := t) (g := fun _ => (1 : ℝ)) fun u hu => ?_]
  · rw [show (∫ u in (-(1 / 4) : ℝ)..1 / 4, cornerWeight u) = 1 / 4 from edgeRamp_quarter]
    simp
  · rw [uIcc_of_le h] at hu
    exact cornerWeight_of_ge hu.1

lemma monotone_edgeRamp : Monotone edgeRamp :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_edgeRamp t).differentiableAt) fun t => by
    rw [deriv_edgeRamp]; exact (cornerWeight_mem_Icc t).1

lemma monotone_sub_edgeRamp : Monotone fun t => t - edgeRamp t :=
  monotone_of_deriv_nonneg
    (fun t => ((hasDerivAt_id t).sub (hasDerivAt_edgeRamp t)).differentiableAt) fun t => by
    rw [show (fun t => t - edgeRamp t) = id - edgeRamp from rfl,
      ((hasDerivAt_id t).sub (hasDerivAt_edgeRamp t)).deriv]
    linarith [(cornerWeight_mem_Icc t).2]

lemma edgeRamp_nonneg (t : ℝ) : 0 ≤ edgeRamp t := by
  rcases le_total t (-(1 / 4)) with h | h
  · rw [edgeRamp_of_le h]
  · exact (edgeRamp_of_le le_rfl).symm.le.trans (monotone_edgeRamp h)

lemma le_edgeRamp (t : ℝ) : t ≤ edgeRamp t := by
  rcases le_total (1 / 4) t with h | h
  · rw [edgeRamp_of_ge h]
  · have := monotone_sub_edgeRamp h
    simp only [edgeRamp_quarter, sub_self] at this
    linarith

lemma edgeRamp_mem_Icc {t : ℝ} (h : |t| ≤ 1 / 4) :
    edgeRamp t ∈ Icc 0 (1 / 4 : ℝ) ∧ edgeRamp t - t ∈ Icc 0 (1 / 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have := monotone_edgeRamp h2
  have := monotone_sub_edgeRamp h1
  simp only [edgeRamp_quarter, edgeRamp_of_le (le_refl (-(1 / 4 : ℝ)))] at *
  exact ⟨⟨edgeRamp_nonneg t, by linarith⟩, by linarith [le_edgeRamp t], by linarith⟩

section Curve

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The rounded corner at the vertex `i`. -/
def polygonCorner (P : ℤ → W) (i : ℤ) (t : ℝ) : W :=
  P i + (t - i) • (P i - P (i - 1)) +
    edgeRamp (t - i) • (P (i + 1) - P i - (P i - P (i - 1)))

/-- The polygon with vertices `P i` at the integer times `i`, with its corners rounded. -/
def rounded (P : ℤ → W) (t : ℝ) : W := polygonCorner P (round t) t

lemma polygonCorner_of_ge (P : ℤ → W) (i : ℤ) {t : ℝ} (h : 1 / 4 ≤ t - i) :
    polygonCorner P i t = P i + (t - i) • (P (i + 1) - P i) := by
  rw [polygonCorner, edgeRamp_of_ge h]
  module

lemma polygonCorner_of_le (P : ℤ → W) (i : ℤ) {t : ℝ} (h : t - i ≤ -(1 / 4)) :
    polygonCorner P i t = P i + (t - i) • (P i - P (i - 1)) := by
  rw [polygonCorner, edgeRamp_of_le h]
  simp

/-- Near the vertex `i` the rounded polygon is the rounded corner there. -/
lemma rounded_eq_polygonCorner (P : ℤ → W) {i : ℤ} {t : ℝ} (h : |t - i| ≤ 3 / 4) :
    rounded P t = polygonCorner P i t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h' := abs_le.1 (abs_sub_round t)
  have a : -1 ≤ round t - i ∧ round t - i ≤ 1 := by
    constructor <;> by_contra hc <;> push Not at hc
    · have : ((round t : ℤ) : ℝ) ≤ i - 2 := mod_cast (by omega : round t ≤ i - 2)
      linarith
    · have : (i : ℝ) + 2 ≤ round t := mod_cast (by omega : i + 2 ≤ round t)
      linarith
  rw [rounded]
  obtain hj | hj | hj : round t = i - 1 ∨ round t = i ∨ round t = i + 1 := by omega
  · rw [hj] at h' ⊢
    push_cast at h'
    rw [polygonCorner_of_ge P (i - 1) (by push_cast; linarith),
      polygonCorner_of_le P i (by linarith),
      sub_add_cancel]
    push_cast
    module
  · rw [hj]
  · rw [hj] at h' ⊢
    push_cast at h'
    rw [polygonCorner_of_le P (i + 1) (by push_cast; linarith),
      polygonCorner_of_ge P i (by linarith),
      add_sub_cancel_right]
    push_cast
    module

/-- The velocity of a rounded corner. -/
lemma hasDerivAt_polygonCorner (P : ℤ → W) (i : ℤ) (t : ℝ) :
    HasDerivAt (polygonCorner P i) ((1 - cornerWeight (t - i)) • (P i - P (i - 1)) +
      cornerWeight (t - i) • (P (i + 1) - P i)) t := by
  have hs : HasDerivAt (fun u : ℝ => u - i) 1 t := (hasDerivAt_id t).sub_const _
  have h := ((hs.smul_const (P i - P (i - 1))).const_add (P i)).add
    (((hasDerivAt_edgeRamp (t - i)).comp t hs).smul_const (P (i + 1) - P i - (P i - P (i - 1))))
  exact h.congr_deriv (by module)

/-- The velocity of a rounded polygon is a convex combination of the two edges at the nearest
vertex. -/
lemma hasDerivAt_rounded (P : ℤ → W) {i : ℤ} {t : ℝ} (h : |t - i| < 3 / 4) :
    HasDerivAt (rounded P) ((1 - cornerWeight (t - i)) • (P i - P (i - 1)) +
      cornerWeight (t - i) • (P (i + 1) - P i)) t := by
  refine (hasDerivAt_polygonCorner P i t).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (f := fun u : ℝ => |u - i|) (by fun_prop) continuous_const).mem_nhds h]
    with u hu using rounded_eq_polygonCorner P hu.le

/-- The rounded polygon of vertices depending smoothly on a parameter is smooth jointly in the
parameter and time. -/
lemma contDiff_rounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → ℤ → W}
    (hP : ∀ i, ContDiff ℝ ∞ fun x => P x i) :
    ContDiff ℝ ∞ fun p : X × ℝ => rounded (P p.1) p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set i := round p.2
  have hi : |p.2 - i| < 3 / 4 := (abs_sub_round p.2).trans_lt (by norm_num)
  have hc : ContDiff ℝ ∞ fun q : X × ℝ => polygonCorner (P q.1) i q.2 := by
    have hv : ∀ j, ContDiff ℝ ∞ fun q : X × ℝ => P q.1 j := fun j => (hP j).comp contDiff_fst
    have ht : ContDiff ℝ ∞ fun q : X × ℝ => q.2 - i := contDiff_snd.sub contDiff_const
    exact ((hv i).add (ht.smul ((hv i).sub (hv (i - 1))))).add
      ((contDiff_edgeRamp.comp ht).smul (((hv (i + 1)).sub (hv i)).sub
        ((hv i).sub (hv (i - 1)))))
  refine hc.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (f := fun q : X × ℝ => |q.2 - i|) (by fun_prop)
    continuous_const).mem_nhds hi] with q hq using rounded_eq_polygonCorner _ hq.le

/-- A rounded polygon is smooth. -/
lemma contDiff_rounded_curve (P : ℤ → W) : ContDiff ℝ ∞ (rounded P) :=
  (contDiff_rounded (X := ℝ) (P := fun _ => P) fun _ => contDiff_const).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- Rounding commutes with translations. -/
lemma rounded_add_const (P : ℤ → W) (v : W) (t : ℝ) :
    rounded (fun i => P i + v) t = rounded P t + v := by
  simp only [rounded, polygonCorner]
  module

/-- Shifting the vertices shifts time. -/
lemma rounded_shift (P : ℤ → W) (k : ℤ) (t : ℝ) :
    rounded (fun i => P (i + k)) t = rounded P (t + k) := by
  simp only [rounded, round_add_intCast, polygonCorner]
  push_cast
  ring_nf

/-- A polygon periodic up to a translation gives a curve periodic up to it. -/
lemma rounded_add_period (P : ℤ → W) {n : ℤ} {w : W} (hP : ∀ i, P (i + n) = P i + w) (t : ℝ) :
    rounded P (t + n) = rounded P t + w := by
  rw [← rounded_shift, funext hP, rounded_add_const]

/-- A rounded polygon stays in the convex hull of the three vertices at the nearest corner. -/
lemma rounded_mem_convexHull (P : ℤ → W) {i : ℤ} {t : ℝ} (h : |t - i| ≤ 1 / 2) :
    rounded P t ∈ convexHull ℝ {P (i - 1), P i, P (i + 1)} := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  set r := edgeRamp (t - i)
  set q := r - (t - i)
  have hr : 0 ≤ r := edgeRamp_nonneg _
  have hq : 0 ≤ q := sub_nonneg.2 (le_edgeRamp _)
  have hrq : r + q ≤ 1 := by
    rcases le_total (t - i) (1 / 4) with h3 | h3
    · rcases le_total (t - i) (-(1 / 4)) with h4 | h4
      · have : r = 0 := edgeRamp_of_le h4
        linarith
      · obtain ⟨⟨-, hr'⟩, -, hq'⟩ := edgeRamp_mem_Icc (abs_le.2 ⟨h4, h3⟩)
        linarith
    · have : r = t - i := edgeRamp_of_ge h3
      linarith
  have he : rounded P t = (1 - r - q) • P i + r • P (i + 1) + q • P (i - 1) := by
    rw [rounded_eq_polygonCorner P (h.trans (by norm_num))]
    simp only [polygonCorner, r, q]
    module
  rw [he]
  have hsum := (convex_convexHull ℝ ({P (i - 1), P i, P (i + 1)} : Set W)).sum_mem
    (t := (Finset.univ : Finset (Fin 3))) (w := ![1 - r - q, r, q])
    (z := ![P i, P (i + 1), P (i - 1)]) (fun j _ => by
      fin_cases j <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (fun j _ => subset_convexHull ℝ _ (by fin_cases j <;> simp))
  simpa [Fin.sum_univ_three] using hsum

end Curve

end Canon
