import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PhasedTwist
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The phase of the full twist in the cylinder

The second coordinate of the sphere determines the height of a point of `ℝ³` and its distance from
the axis, so it determines the angle by which the full twist in the cylinder turns the point. Away
from the trace of the wall that angle differs from the one of the twist along the unit circle by
a smooth function, so the phased twist can be made to agree with the full twist on any closed set
of second coordinates that misses the trace.

## Main results

* `Canon.CircleSurgery.exists_phasedTwist_eq_fullTwist`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Complex Real Canon.SphereThree

namespace Canon.CircleSurgery

/-- The angle of one full twist in the cylinder, as a function of the second coordinate. -/
def wallAngle (w : ℂ) : ℝ :=
  if 0 < w.re ^ 2 + 2 * w.im ^ 2 - 2 * w.im ∧ w.im < 1 / 2 then
    2 * π * smoothTransition ((w.re / (1 - w.im) + 1) / 2)
  else 0

/-- The angle by which the twist along the circle is ahead of the twist in the cylinder. -/
def wallLead (w : ℂ) : ℝ :=
  if 0 < w.re ^ 2 + 2 * w.im ^ 2 - 2 * w.im ∧ w.im < 1 / 2 then
    arg (I * w) - 2 * π * smoothTransition ((w.re / (1 - w.im) + 1) / 2)
  else arg w - 3 * π / 2

/-- The second coordinates of the wall of the cylinder. -/
def wallTrace : Set ℂ := {w | w.re ^ 2 + 2 * w.im ^ 2 - 2 * w.im = 0 ∧ w.im ≤ 1 / 3}

lemma div_norm_mul_exp_wallLead {w : ℂ} (hw : w ≠ 0) :
    w / (‖w‖ : ℂ) * Complex.exp ((π / 2 - wallLead w : ℝ) * I) =
      Complex.exp (wallAngle w * I) := by
  have hdiv : w / (‖w‖ : ℂ) = Complex.exp (arg w * I) :=
    (div_eq_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))).2
      ((norm_mul_exp_arg_mul_I w).symm.trans (mul_comm _ _))
  rw [hdiv, ← Complex.exp_add]
  unfold wallLead wallAngle
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    ((arg_mul_coe_angle I_ne_zero hw).trans (Real.Angle.coe_add _ _).symm)
  rw [arg_I] at hm
  split_ifs
  · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
    have hm' : (arg (I * w) : ℂ) - ((π : ℂ) / 2 + arg w) = 2 * π * m := by exact_mod_cast hm
    push_cast
    linear_combination (-I) * hm'
  · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    push_cast
    ring

lemma wallLead_eq_of_lt {w : ℂ} (h0 : 0 < w.im) (h1 : w.im < 1)
    (h : (1 - w.im) ^ 2 < w.re ^ 2) : wallLead w = arg w - 3 * π / 2 := by
  unfold wallLead
  split_ifs
  swap; · rfl
  have hw : w ≠ 0 := fun e => by simp [e] at h0
  have hv : 0 < 1 - w.im := sub_pos.2 h1
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    ((arg_mul_coe_angle I_ne_zero hw).trans (Real.Angle.coe_add _ _).symm)
  rw [arg_I] at hm
  have hb := arg_mem_Ioc (I * w)
  have habs : 1 - w.im < |w.re| := by
    have := sq_lt_sq.1 h
    rwa [abs_of_pos hv] at this
  rcases lt_abs.1 habs with hu | hu
  · have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (lt_trans hv hu)))
    have hm0 : m = 0 := by
      have h2 : (m : ℝ) < 1 := by nlinarith [pi_pos, hb.2, ha.1]
      have h3 : (-1 : ℝ) < m := by nlinarith [pi_pos, hb.1, ha.2]
      have : m < 1 := by exact_mod_cast h2
      have : -1 < m := by exact_mod_cast h3
      omega
    rw [hm0] at hm
    rw [smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ two_pos, ← sub_le_iff_le_add, le_div_iff₀ hv]; linarith)]
    push_cast at hm
    linarith
  · have ha : π / 2 < arg w := by
      by_contra hle
      rcases arg_le_pi_div_two_iff.1 (not_lt.1 hle) with h | h <;> linarith
    have hlt : arg w < π := arg_lt_pi_iff.2 (.inr h0.ne')
    have hm1 : m = -1 := by
      have h2 : (m : ℝ) < 0 := by nlinarith [pi_pos, hb.2]
      have h3 : (-2 : ℝ) < m := by nlinarith [pi_pos, hb.1]
      have : m < 0 := by exact_mod_cast h2
      have : -2 < m := by exact_mod_cast h3
      omega
    rw [hm1] at hm
    rw [smoothTransition.zero_of_nonpos (by
      rw [div_le_iff₀ two_pos, zero_mul, ← le_sub_iff_add_le, div_le_iff₀ hv]; linarith)]
    push_cast at hm
    linarith

/-- The lead is smooth off the trace of the wall. -/
theorem contDiffAt_wallLead {w : ℂ} (hw : w ∉ wallTrace) : ContDiffAt ℝ ∞ wallLead w := by
  have harg : ∀ f : ℂ → ℂ, ContDiffAt ℝ ∞ f w → f w ∈ slitPlane →
      ContDiffAt ℝ ∞ (fun z => arg (f z)) w := fun f hf h => by
    simp only [← log_im]
    exact imCLM.contDiff.contDiffAt.comp w
      (((contDiffAt_log h).restrict_scalars ℝ).comp w hf)
  have hq : Continuous fun z : ℂ => z.re ^ 2 + 2 * z.im ^ 2 - 2 * z.im := by fun_prop
  have hout : w.im ≠ 0 → ContDiffAt ℝ ∞ (fun z => arg z - 3 * π / 2) w := fun h =>
    (harg _ contDiffAt_id (mem_slitPlane_iff.2 (.inr h))).sub contDiffAt_const
  by_cases h1 : w.re ^ 2 + 2 * w.im ^ 2 - 2 * w.im < 0 ∨ 1 / 2 < w.im
  · have him : w.im ≠ 0 := fun e => by
      rcases h1 with h | h
      · rw [e] at h; nlinarith [sq_nonneg w.re]
      · linarith
    refine (hout him).congr_of_eventuallyEq ?_
    have hev : ∀ᶠ z in 𝓝 w, z.re ^ 2 + 2 * z.im ^ 2 - 2 * z.im < 0 ∨ 1 / 2 < z.im := by
      rcases h1 with h | h
      · filter_upwards [hq.continuousAt.eventually_lt continuousAt_const h] with z hz
        exact .inl hz
      · filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt h] with z hz
        exact .inr hz
    filter_upwards [hev] with z hz
    exact if_neg fun hc => hz.elim (lt_asymm hc.1) (lt_asymm hc.2)
  push Not at h1
  by_cases h2 : 0 < w.re ^ 2 + 2 * w.im ^ 2 - 2 * w.im ∧ w.im < 1 / 2
  · have hs : I * w ∈ slitPlane := by
      simp only [mem_slitPlane_iff, mul_re, mul_im, I_re, I_im, zero_mul, zero_sub, one_mul,
        zero_add]
      by_cases hu : w.re = 0
      · left
        have h := h2.1
        rw [hu] at h
        nlinarith [h2.2]
      · exact .inr hu
    have hst : ContDiffAt ℝ ∞
        (fun z : ℂ => smoothTransition ((z.re / (1 - z.im) + 1) / 2)) w :=
      smoothTransition.contDiff.contDiffAt.comp w
        (((reCLM.contDiff.contDiffAt.div (contDiffAt_const.sub imCLM.contDiff.contDiffAt)
          (show (1 : ℝ) - w.im ≠ 0 by linarith [h2.2])).add contDiffAt_const).div_const 2)
    refine ((harg _ (contDiffAt_const.mul contDiffAt_id) hs).sub
      ((contDiffAt_const (c := 2 * π)).mul hst)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hq.continuousAt h2.1,
      continuous_im.continuousAt.eventually_lt continuousAt_const h2.2] with z hz hz'
    exact if_pos ⟨hz, hz'⟩
  have hv : 1 / 3 < w.im := by
    by_contra hle
    refine hw ⟨le_antisymm ?_ h1.1, not_lt.1 hle⟩
    by_contra hpos
    exact h2 ⟨not_le.1 hpos, by linarith⟩
  have hfar : (1 - w.im) ^ 2 < w.re ^ 2 := by nlinarith [h1.1, h1.2]
  refine (hout (by linarith)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt
      (show (0 : ℝ) < w.im by linarith),
    continuous_im.continuousAt.eventually_lt continuousAt_const
      (show w.im < (1 : ℝ) by linarith [h1.2]),
    (by fun_prop : Continuous fun z : ℂ => (1 - z.im) ^ 2).continuousAt.eventually_lt
      (continuous_re.pow 2).continuousAt hfar] with z hz hz1 hz2
  exact wallLead_eq_of_lt hz hz1 hz2

lemma wCoord_toSphereThree_coords (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree p).wCoord =
      ⟨2 * p 2 / (sqLength p + 1), (sqLength p - 1) / (sqLength p + 1)⟩ := rfl

lemma re_div_one_sub_im (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree p).wCoord.re / (1 - (toSphereThree p).wCoord.im) = p 2 := by
  have h := (sqLength_add_one_pos p).ne'
  rw [wCoord_toSphereThree_coords]
  field_simp
  ring

lemma trace_eq (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree p).wCoord.re ^ 2 + 2 * (toSphereThree p).wCoord.im ^ 2 -
        2 * (toSphereThree p).wCoord.im =
      4 * (1 - (p 0 ^ 2 + p 1 ^ 2)) / (sqLength p + 1) ^ 2 := by
  have h := (sqLength_add_one_pos p).ne'
  rw [wCoord_toSphereThree_coords]
  field_simp
  simp only [sqLength]
  ring

lemma wCoord_toSphereThree_im_lt_iff {p : EuclideanSpace ℝ (Fin 3)} :
    (toSphereThree p).wCoord.im < 1 / 2 ↔ sqLength p < 3 := by
  rw [wCoord_toSphereThree_coords, div_lt_iff₀ (sqLength_add_one_pos p)]
  constructor <;> intro h <;> linarith

lemma wCoord_toSphereThree_mem_wallTrace_iff {p : EuclideanSpace ℝ (Fin 3)} :
    (toSphereThree p).wCoord ∈ wallTrace ↔ p ∈ twistWall := by
  have h := sqLength_add_one_pos p
  have hne : (sqLength p + 1) ^ 2 ≠ 0 := by positivity
  show _ = _ ∧ _ ↔ _ ∧ _
  rw [trace_eq]
  constructor <;> rintro ⟨h1, h2⟩
  · rw [div_eq_zero_iff, or_iff_left hne] at h1
    refine ⟨by linarith, abs_le_one_iff_mul_self_le_one.2 ?_⟩
    rw [wCoord_toSphereThree_coords, div_le_iff₀ h] at h2
    simp only [sqLength] at h2
    nlinarith
  · refine ⟨by simp [h1], ?_⟩
    rw [wCoord_toSphereThree_coords, div_le_iff₀ h]
    have := abs_le_one_iff_mul_self_le_one.1 h2
    simp only [sqLength]
    nlinarith

lemma zCoord_toSphereThree_rotateVertical (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree (rotateVertical θ p)).zCoord =
      Complex.exp (θ * I) * (toSphereThree p).zCoord := by
  have hs : sqLength (rotateVertical θ p) = sqLength p := by
    simp only [sqLength, rotateVertical_radius, rotateVertical_apply_two]
  have h := (sqLength_add_one_pos p).ne'
  refine Complex.ext ?_ ?_ <;>
    simp [zCoord, toSphereThree, mk', hs, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> field_simp
  ring

lemma wCoord_toSphereThree_fullTwist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree (fullTwist k p)).wCoord = (toSphereThree p).wCoord := by
  simp only [wCoord_toSphereThree_coords, sqLength, fullTwist_radius, fullTwist_apply_two]

lemma zCoord_toSphereThree_fullTwist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) :
    (toSphereThree (fullTwist k p)).zCoord =
      Complex.exp ((k * wallAngle (toSphereThree p).wCoord : ℝ) * I) *
        (toSphereThree p).zCoord := by
  have h := sqLength_add_one_pos p
  have hc : 0 < 4 * (1 - (p 0 ^ 2 + p 1 ^ 2)) / (sqLength p + 1) ^ 2 ↔
      p 0 ^ 2 + p 1 ^ 2 < 1 := by
    rw [lt_div_iff₀ (by positivity), zero_mul]
    constructor <;> intro h <;> linarith
  simp only [wallAngle, trace_eq, hc, wCoord_toSphereThree_im_lt_iff, re_div_one_sub_im]
  by_cases hr : p 0 ^ 2 + p 1 ^ 2 < 1
  · by_cases hs : sqLength p < 3
    · rw [if_pos ⟨hr, hs⟩, fullTwist, if_pos hr, zCoord_toSphereThree_rotateVertical]
      ring_nf
    · rw [if_neg fun h => hs h.2, fullTwist_of_one_le_abs]
      · simp
      · simp only [sqLength, not_lt] at hs
        exact le_of_lt ((one_lt_sq_iff_one_lt_abs _).1 (by linarith))
  · rw [if_neg fun h => hr h.1, fullTwist_of_one_le_radius _ (not_lt.1 hr)]
    simp

/-- The phased twist can be made the full twist in the cylinder over a closed set of second
coordinates which misses the trace of the wall. -/
theorem exists_phasedTwist_eq_fullTwist (b : Bool) {K : Set ℂ} (hK : IsClosed K)
    (hKW : Disjoint K wallTrace) :
    ∃ (α : ℂ → ℝ) (hα : ContDiff ℝ ∞ α) (U : Set ℂ),
      (∀ᶠ w in 𝓝 I, w / (‖w‖ : ℂ) * Complex.exp (α w * I) = 1) ∧
      IsOpen U ∧ K ⊆ U ∧ Disjoint U wallTrace ∧
      (I ∈ U ∧ ∀ w ∈ U, α w = π / 2 - wallLead w) ∧
      ∀ p, (toSphereThree p).wCoord ∈ U →
        phasedTwist b hα (toSphereThree p) = toSphereThree (fullTwist (-twistFraming b) p) := by
  have hWc : IsClosed wallTrace := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_le continuous_im continuous_const)
  have hIW : I ∉ wallTrace := fun h => by
    have := h.2; norm_num at this
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ) hWc (hK.union isClosed_singleton) (disjoint_union_right.2
      ⟨hKW.symm, disjoint_singleton_right.2 hIW⟩)
  have hα : ContDiff ℝ ∞ fun w => π / 2 - χ w * wallLead w := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ wallTrace
    · refine (contDiffAt_const (c := π / 2)).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hw)] with z hz
      simp [hz]
    · exact contDiffAt_const.sub
        (χ.contMDiff.contDiff.contDiffAt.mul (contDiffAt_wallLead hw))
  obtain ⟨U, hU, hKU, hU1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  refine ⟨_, hα, U ∩ wallTraceᶜ, ?_, hU.inter hWc.isOpen_compl,
    subset_inter (subset_union_left.trans hKU) hKW.subset_compl_right,
    disjoint_left.2 fun w hw => hw.2, ⟨⟨hKU (.inr rfl), hIW⟩, fun w hw => ?_⟩, fun p hp => ?_⟩
  · have hI : I ∈ U := hKU (.inr rfl)
    filter_upwards [hU.mem_nhds hI, continuous_im.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < I.im by norm_num))] with w hw hw'
    have hw' : 1 / 2 < w.im := hw'
    have h0 : w ≠ 0 := fun e => by norm_num [e] at hw'
    rw [show χ w = 1 from hU1 hw, one_mul, div_norm_mul_exp_wallLead h0, wallAngle,
      if_neg fun h => lt_asymm h.2 hw']
    simp
  · simp [show χ w = 1 from hU1 hw.1]
  · have h0 : (toSphereThree p).wCoord ≠ 0 := fun e => hp.2 ⟨by simp [e], by simp [e]⟩
    apply Subtype.ext
    rw [← ofPair_coords (phasedTwist b hα _), coords_phasedTwist b hα h0,
      ← ofPair_coords (toSphereThree (fullTwist _ p)), wCoord_toSphereThree_fullTwist,
      zCoord_toSphereThree_fullTwist, show χ (toSphereThree p).wCoord = 1 from hU1 hp.1,
      one_mul, div_norm_mul_exp_wallLead h0, mul_comm]
    congr 3
    cases b <;> simp [twistFraming, conjIf, ← Complex.exp_conj, Complex.exp_neg]

end Canon.CircleSurgery
