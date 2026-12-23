/-
A loop on a line is open in it.
-/
import Canon.MarkedSurface.Skein
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
# A circle on a line is open in it

If the boundary circle `C` of a closed disc lies on a subset `K` of a surface and `K` is a line
in a planar chart at a point `c` of `C`, then `C` contains a neighbourhood of `c` in `K`
(`MarkedSurface.IsDisk.exists_isOpen_inter_subset`).  The circle is followed through `c` by the
rotations of the unit circle; in the chart this is an injective continuous path on the line, so
by the intermediate value theorem it covers an interval around the image of `c`.

With this and the finiteness of the closed-and-open parts of a diagram, the removal of a loop
from a diagram without crossings gives a diagram with fewer such parts, which is the induction
that reduces every diagram to irreducible ones.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

open Set Complex Topology

/-- Two rotations of a nonzero complex number by angles in an interval of length less than `2π`
agree only if the angles do. -/
private theorem eq_of_mul_exp_eq {z₀ : ℂ} (hz : z₀ ≠ 0) {δ : ℝ} (hδ : δ < Real.pi) {s t : ℝ}
    (hs : s ∈ Icc (-δ) δ) (ht : t ∈ Icc (-δ) δ) (h : z₀ * exp (s * I) = z₀ * exp (t * I)) :
    s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hz h)
  have h2 : s = t + n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
  have h3 : |(n : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h4 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  simp [h2, h5]

/-- An injective continuous real function on `[-δ, δ]` that vanishes at `0` takes every value
near `0`. -/
theorem exists_pos_forall_abs_lt_mem_image {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn h (Icc (-δ) δ)) (hi : InjOn h (Icc (-δ) δ)) (h0 : h 0 = 0) :
    ∃ ε > 0, ∀ y : ℝ, |y| < ε → y ∈ h '' Icc (-δ) δ := by
  have hle : -δ ≤ δ := by linarith
  have hl : -δ ∈ Icc (-δ) δ := left_mem_Icc.2 hle
  have hr : δ ∈ Icc (-δ) δ := right_mem_Icc.2 hle
  have hm : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hle hi with hmono | hanti
  · have h1 : h (-δ) < 0 := h0 ▸ hmono hl hm (by linarith)
    have h2 : 0 < h δ := h0 ▸ hmono hm hr hδ
    refine ⟨min (-h (-δ)) (h δ), lt_min (by linarith) h2, fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    exact intermediate_value_Icc hle hc
      ⟨by linarith [min_le_left (-h (-δ)) (h δ)], by linarith [min_le_right (-h (-δ)) (h δ)]⟩
  · have h1 : 0 < h (-δ) := h0 ▸ hanti hl hm (by linarith)
    have h2 : h δ < 0 := h0 ▸ hanti hm hr hδ
    refine ⟨min (h (-δ)) (-h δ), lt_min h1 (by linarith), fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    exact intermediate_value_Icc' hle hc
      ⟨by linarith [min_le_right (h (-δ)) (-h δ)], by linarith [min_le_left (h (-δ)) (-h δ)]⟩

/-- If the boundary circle `C` of a closed disc lies on `K` and `K` is a line in a
planar chart at the point `c` of `C`, then `C` contains a neighbourhood of `c` in `K`. -/
theorem IsDisk.exists_isOpen_inter_subset {B C K : Set S} {c : S} (hD : IsDisk B C)
    (hCK : C ⊆ K) (hc : c ∈ C) (h : PlanarAt K c {z | z.im = 0}) :
    ∃ U : Set S, IsOpen U ∧ c ∈ U ∧ K ∩ U ⊆ C := by
  obtain ⟨f, hf, -, rfl⟩ := hD
  obtain ⟨z₀, hz₀, rfl⟩ := hc
  obtain ⟨e, hce, he0, heK⟩ := h
  have hz₀' : ‖(z₀ : ℂ)‖ = 1 := hz₀
  -- the circle through `z₀`, parametrised by the angle
  let γ : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t =>
    ⟨z₀ * exp (t * I), by simp [hz₀', Complex.norm_exp_ofReal_mul_I]⟩
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = z₀ := by ext; simp [γ]
  have hγC : ∀ t, f (γ t) ∈ f '' {z | ‖(z : ℂ)‖ = 1} := fun t =>
    mem_image_of_mem f (by simp [γ, hz₀', Complex.norm_exp_ofReal_mul_I])
  have hg : Continuous (f ∘ γ) := hf.continuous.comp hγ
  -- a short arc of it stays in the chart
  have hnhds : (f ∘ γ) ⁻¹' e.source ∈ 𝓝 (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by simpa [hγ0] using hce))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨δ, hδ, hδπ, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ δ < r :=
    ⟨min (r / 2) 1, lt_min (by linarith) one_pos,
      (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]),
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hsrc : ∀ t ∈ Icc (-δ) δ, f (γ t) ∈ e.source := fun t ht => hrsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hreal : ∀ t ∈ Icc (-δ) δ, (e (f (γ t))).im = 0 := fun t ht => by
    have : e (f (γ t)) ∈ e '' (K ∩ e.source) := mem_image_of_mem e ⟨hCK (hγC t), hsrc t ht⟩
    rw [heK] at this
    exact this.1
  -- in the chart the arc is an injective path on the real line through `0`
  obtain ⟨ε, hε, hεim⟩ := exists_pos_forall_abs_lt_mem_image (h := fun t => (e (f (γ t))).re) hδ
    (Complex.continuous_re.comp_continuousOn (e.continuousOn.comp hg.continuousOn hsrc))
    (fun s hs t ht hst => eq_of_mul_exp_eq (norm_ne_zero_iff.1 (by simp [hz₀'])) hδπ hs ht
      (congrArg Subtype.val (hf.injective (e.injOn (hsrc s hs) (hsrc t ht)
        (Complex.ext hst (by rw [hreal s hs, hreal t ht]))))))
    (by simp [hγ0, he0])
  refine ⟨e.source ∩ e ⁻¹' Metric.ball 0 ε, e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hce, by simp [he0, hε]⟩, ?_⟩
  rintro x ⟨hxK, hxs, hxε⟩
  have hx : e x ∈ e '' (K ∩ e.source) := mem_image_of_mem e ⟨hxK, hxs⟩
  rw [heK] at hx
  have hxre : |(e x).re| < ε := (Complex.abs_re_le_norm _).trans_lt (by simpa using hxε)
  obtain ⟨t, ht, hte⟩ := hεim _ hxre
  have hxt : e (f (γ t)) = e x := Complex.ext hte (by rw [hreal t ht]; exact hx.1.symm)
  rw [← e.injOn (hsrc t ht) hxs hxt]
  exact hγC t

end MarkedSurface
