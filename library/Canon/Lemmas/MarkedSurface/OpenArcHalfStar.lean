/-
The open arcs along the rays of a curve diagram at a marked point of the boundary.
-/
import Canon.Lemmas.MarkedSurface.OpenArcLine
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The open arcs at a marked point of the boundary

At a marked point where a subset `K` of a space is a star of rays in a half-planar chart, and
near which `K` has no other marked point, each ray that stays in the half-plane gives, without
its origin, an open arc of the unmarked part of `K`: an open embedding of the real line. These
arcs cover the unmarked part of `K` near the marked point.

## Main results

* `MarkedSurface.exists_param_Ioo`: the real line parametrises an open interval.
* `MarkedSurface.HalfPlanarAt.exists_isOpenEmbedding_of_star`: the open arcs along the rays.
-/

open Topology

namespace MarkedSurface

section diagrams

variable {S : Type*} [TopologicalSpace S]

/-- The open interval from `0` to `r` is parametrised by the real line: a continuous map `ρ`
from the line into the interval with an inverse `σ` that is continuous on the interval. -/
theorem exists_param_Ioo {r : ℝ} (hr : 0 < r) :
    ∃ ρ σ : ℝ → ℝ, Continuous ρ ∧ (∀ t, 0 < ρ t ∧ ρ t < r) ∧ (∀ t, σ (ρ t) = t) ∧
      ∀ s, 0 < s → s < r → ρ (σ s) = s ∧ ContinuousAt σ s := by
  refine ⟨fun t => r * (Real.exp t / (1 + Real.exp t)), fun s => Real.log (s / (r - s)),
    ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (Real.continuous_exp.div
      (continuous_const.add Real.continuous_exp) fun t => (by positivity : (0 : ℝ) < _).ne')
  · intro t
    have hx := Real.exp_pos t
    refine ⟨by positivity, ?_⟩
    have h1 : Real.exp t / (1 + Real.exp t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc r * (Real.exp t / (1 + Real.exp t)) < r * 1 := mul_lt_mul_of_pos_left h1 hr
      _ = r := mul_one r
  · intro t
    have hx := Real.exp_pos t
    have h1 : r * (Real.exp t / (1 + Real.exp t)) / (r - r * (Real.exp t / (1 + Real.exp t))) =
        Real.exp t := by
      have h2 : r - r * (Real.exp t / (1 + Real.exp t)) = r / (1 + Real.exp t) := by
        field_simp
        ring
      rw [h2]
      field_simp
    show Real.log (r * (Real.exp t / (1 + Real.exp t)) /
      (r - r * (Real.exp t / (1 + Real.exp t)))) = t
    rw [h1, Real.log_exp]
  · intro s hs hsr
    have hrs : 0 < r - s := sub_pos.mpr hsr
    refine ⟨?_, ?_⟩
    · show r * (Real.exp (Real.log (s / (r - s))) / (1 + Real.exp (Real.log (s / (r - s))))) = s
      rw [Real.exp_log (div_pos hs hrs)]
      field_simp
      ring
    · exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id) hrs.ne').log
        (div_pos hs hrs).ne'

/-- At a marked point `p` where `K` is a star of rays in a half-planar chart and near which `K`
has no other marked point, the unmarked part of `K` near `p` is covered by finitely many open
arcs of the unmarked part of `K`, one for each ray in the half-plane. -/
theorem HalfPlanarAt.exists_isOpenEmbedding_of_star {M K : Set S} {p : S} {dirs : Finset ℂ}
    (hdirs : ∀ u ∈ dirs, ‖u‖ = 1) (h : HalfPlanarAt K p (star dirs))
    (hM : ∃ O₀ : Set S, IsOpen O₀ ∧ p ∈ O₀ ∧ K ∩ M ∩ O₀ = {p}) :
    ∃ (O : Set S) (F : Set (ℝ → ↥(K \ M))), IsOpen O ∧ p ∈ O ∧ F.Finite ∧
      (∀ φ ∈ F, IsOpenEmbedding φ) ∧
      ∀ x : ↥(K \ M), (x : S) ∈ O → ∃ φ ∈ F, x ∈ Set.range φ := by
  classical
  obtain ⟨e, hp, hp0, he⟩ := h
  obtain ⟨O₀, hO₀, hpO₀, hKM⟩ := hM
  have hpKM : p ∈ K ∩ M ∩ O₀ := by
    rw [hKM]
    exact Set.mem_singleton p
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' O₀) := e.isOpen_inter_preimage_symm hO₀
  have hepW : e p ∈ e.target ∩ e.symm ⁻¹' O₀ := by
    refine ⟨e.map_source hp, ?_⟩
    show e.symm (e p) ∈ O₀
    rw [e.left_inv hp]
    exact hpO₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW (e p) hepW
  obtain ⟨ρ, σ, hρc, hρ, hσρ, hρσ⟩ := exists_param_Ioo hr
  -- points of the half-plane close to the origin
  have hdist : ∀ z : halfPlane, dist z (e p) = ‖(z : ℂ)‖ := by
    intro z
    rw [Subtype.dist_eq, hp0, dist_zero_right]
  have key : ∀ z : halfPlane, ‖(z : ℂ)‖ < r → z ∈ e.target ∧ e.symm z ∈ O₀ := fun z hz =>
    hball (by rw [Metric.mem_ball, hdist]; exact hz)
  have hK_of : ∀ z : halfPlane, ‖(z : ℂ)‖ < r → (z : ℂ) ∈ star dirs → e.symm z ∈ K := by
    intro z hz hstar
    have hzi : z ∈ e '' (K ∩ e.source) := by
      rw [he]
      exact ⟨hstar, (key z hz).1⟩
    obtain ⟨y, ⟨hyK, hys⟩, hyz⟩ := hzi
    rw [← hyz, e.left_inv hys]
    exact hyK
  have hM_of : ∀ z : halfPlane, ‖(z : ℂ)‖ < r → (z : ℂ) ∈ star dirs → (z : ℂ) ≠ 0 →
      e.symm z ∉ M := by
    intro z hz hstar hz0 hzM
    have hmem : e.symm z ∈ K ∩ M ∩ O₀ := ⟨⟨hK_of z hz hstar, hzM⟩, (key z hz).2⟩
    rw [hKM] at hmem
    have h1 : e (e.symm z) = e p := by rw [Set.mem_singleton_iff.mp hmem]
    rw [e.right_inv (key z hz).1] at h1
    exact hz0 (by rw [h1, hp0])
  have hstar_of : ∀ x ∈ K, x ∈ e.source → ((e x : halfPlane) : ℂ) ∈ star dirs := by
    intro x hxK hxs
    have h1 : e x ∈ e '' (K ∩ e.source) := ⟨x, ⟨hxK, hxs⟩, rfl⟩
    rw [he] at h1
    exact h1.1
  -- a point of the unmarked part of `K` near `p` lies on exactly one ray, off the origin
  have hdecomp : ∀ y : ↥(K \ M), (y : S) ∈ e.source → ∃ v ∈ dirs,
      0 < ‖((e (y : S) : halfPlane) : ℂ)‖ ∧ 0 ≤ v.im ∧
      ((e (y : S) : halfPlane) : ℂ) = (‖((e (y : S) : halfPlane) : ℂ)‖ : ℂ) * v := by
    intro y hys
    obtain ⟨v, hv, s, hs, hsv⟩ := hstar_of y y.2.1 hys
    have hne : ((e (y : S) : halfPlane) : ℂ) ≠ 0 := by
      intro h0
      have h1 : e (y : S) = e p := Subtype.ext (by rw [h0, hp0])
      have h2 : (y : S) = p := e.injOn hys hp h1
      exact y.2.2 (h2 ▸ hpKM.1.2)
    have hnorm : ‖((e (y : S) : halfPlane) : ℂ)‖ = s := by
      rw [hsv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hdirs v hv,
        mul_one]
    have hspos : 0 < s := by
      rcases hs.lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (by rw [hsv, ← h1]; simp) hne
    refine ⟨v, hv, hnorm ▸ hspos, ?_, by rw [hnorm]; exact hsv⟩
    have him : 0 ≤ ((e (y : S) : halfPlane) : ℂ).im := (e (y : S)).2
    rw [hsv, Complex.im_ofReal_mul] at him
    exact nonneg_of_mul_nonneg_right him hspos
  -- the arcs
  have hz_mem : ∀ (u : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im}) (t : ℝ),
      ((ρ t : ℂ) * (u : ℂ)) ∈ halfPlane := by
    intro u t
    show 0 ≤ ((ρ t : ℂ) * (u : ℂ)).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (hρ t).1.le u.2.2
  have hZnorm : ∀ (u : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im}) (t : ℝ),
      ‖(ρ t : ℂ) * (u : ℂ)‖ = ρ t := by
    intro u t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ t).1, hdirs u u.2.1,
      mul_one]
  have hZlt : ∀ (u : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im}) (t : ℝ),
      ‖(((⟨(ρ t : ℂ) * (u : ℂ), hz_mem u t⟩ : halfPlane) : halfPlane) : ℂ)‖ < r := fun u t => by
    rw [hZnorm]
    exact (hρ t).2
  have hZstar : ∀ (u : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im}) (t : ℝ),
      (ρ t : ℂ) * (u : ℂ) ∈ star dirs := fun u t => ⟨u, u.2.1, ρ t, (hρ t).1.le, rfl⟩
  have hZne : ∀ (u : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im}) (t : ℝ), (ρ t : ℂ) * (u : ℂ) ≠ 0 := by
    intro u t h0
    have h1 := hZnorm u t
    rw [h0, norm_zero] at h1
    exact (hρ t).1.ne h1
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im} → ℝ → ↥(K \ M), ∀ u t,
      ((Φ u t : ↥(K \ M)) : S) = e.symm ⟨(ρ t : ℂ) * (u : ℂ), hz_mem u t⟩ :=
    ⟨fun u t => ⟨e.symm ⟨(ρ t : ℂ) * (u : ℂ), hz_mem u t⟩, hK_of _ (hZlt u t) (hZstar u t),
      hM_of _ (hZlt u t) (hZstar u t) (hZne u t)⟩, fun _ _ => rfl⟩
  have hΦs : ∀ u t, ((Φ u t : ↥(K \ M)) : S) ∈ e.source := fun u t => by
    rw [hΦ]
    exact e.map_target (key _ (hZlt u t)).1
  have heΦ : ∀ u t, e ((Φ u t : ↥(K \ M)) : S) = ⟨(ρ t : ℂ) * (u : ℂ), hz_mem u t⟩ :=
    fun u t => by
      rw [hΦ]
      exact e.right_inv (key _ (hZlt u t)).1
  -- a point on the ray of `u` is on the arc of `u`
  have hrec : ∀ (u : {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im}) (y : ↥(K \ M)), (y : S) ∈ e.source →
      ‖((e (y : S) : halfPlane) : ℂ)‖ < r → 0 < ‖((e (y : S) : halfPlane) : ℂ)‖ →
      ((e (y : S) : halfPlane) : ℂ) = (‖((e (y : S) : halfPlane) : ℂ)‖ : ℂ) * (u : ℂ) →
      Φ u (σ ‖((e (y : S) : halfPlane) : ℂ)‖) = y := by
    intro u y hys hlt hpos hyu
    apply Subtype.ext
    rw [hΦ]
    have h1 : (⟨(ρ (σ ‖((e (y : S) : halfPlane) : ℂ)‖) : ℂ) * (u : ℂ), hz_mem u _⟩ : halfPlane) =
        e (y : S) := by
      apply Subtype.ext
      show (ρ (σ ‖((e (y : S) : halfPlane) : ℂ)‖) : ℂ) * (u : ℂ) = ((e (y : S) : halfPlane) : ℂ)
      rw [(hρσ _ hpos hlt).1]
      exact hyu.symm
    rw [h1, e.left_inv hys]
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) r, Set.range Φ,
    e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hp, Metric.mem_ball_self hr⟩, ?_, ?_, ?_⟩
  · have hfin : Finite {u : ℂ // u ∈ dirs ∧ 0 ≤ u.im} :=
      Set.Finite.to_subtype (s := {u : ℂ | u ∈ dirs ∧ 0 ≤ u.im})
        (dirs.finite_toSet.subset fun u hu => hu.1)
    exact Set.finite_range Φ
  · rintro _ ⟨u, rfl⟩
    -- the open set of the points near `p` that lie on no other ray
    have hB : IsOpen (⋂ v ∈ dirs.erase (u : ℂ), {w : ℂ | w ≠ (‖w‖ : ℂ) * v}) :=
      isOpen_biInter_finset fun v _ =>
        isOpen_ne_fun continuous_id
          ((Complex.continuous_ofReal.comp continuous_norm).mul continuous_const)
    have hOu : IsOpen (e.source ∩ e ⁻¹' (Metric.ball (e p) r ∩
        (fun z : halfPlane => (z : ℂ)) ⁻¹'
          (⋂ v ∈ dirs.erase (u : ℂ), {w : ℂ | w ≠ (‖w‖ : ℂ) * v}))) :=
      e.isOpen_inter_preimage (Metric.isOpen_ball.inter (hB.preimage continuous_subtype_val))
    have hVfacts : ∀ y : ↥(K \ M), (y : S) ∈ e.source ∩ e ⁻¹' (Metric.ball (e p) r ∩
        (fun z : halfPlane => (z : ℂ)) ⁻¹'
          (⋂ v ∈ dirs.erase (u : ℂ), {w : ℂ | w ≠ (‖w‖ : ℂ) * v})) →
        ‖((e (y : S) : halfPlane) : ℂ)‖ < r ∧ 0 < ‖((e (y : S) : halfPlane) : ℂ)‖ ∧
        ((e (y : S) : halfPlane) : ℂ) = (‖((e (y : S) : halfPlane) : ℂ)‖ : ℂ) * (u : ℂ) := by
      intro y hy
      obtain ⟨hys, hyb, hyB⟩ := hy
      have hlt : ‖((e (y : S) : halfPlane) : ℂ)‖ < r := by
        rw [← hdist]
        exact hyb
      obtain ⟨v, hv, hpos, -, hyv⟩ := hdecomp y hys
      refine ⟨hlt, hpos, ?_⟩
      by_cases hvu : v = (u : ℂ)
      · rw [← hvu]
        exact hyv
      · exact absurd hyv (Set.mem_iInter₂.mp hyB v (Finset.mem_erase.mpr ⟨hvu, hv⟩))
    refine isOpenEmbedding_of_continuousOn_inverse
      (ψ := fun y : ↥(K \ M) => σ ‖((e (y : S) : halfPlane) : ℂ)‖)
      (W := {y : ↥(K \ M) | (y : S) ∈ e.source ∩ e ⁻¹' (Metric.ball (e p) r ∩
        (fun z : halfPlane => (z : ℂ)) ⁻¹'
          (⋂ v ∈ dirs.erase (u : ℂ), {w : ℂ | w ≠ (‖w‖ : ℂ) * v}))}) ?_
      (hOu.preimage continuous_subtype_val) (fun y hy => ContinuousAt.continuousWithinAt ?_)
      ?_ ?_ ?_
    · have hZc : Continuous fun t : ℝ => (⟨(ρ t : ℂ) * (u : ℂ), hz_mem u t⟩ : halfPlane) :=
        ((Complex.continuous_ofReal.comp hρc).mul continuous_const).subtype_mk _
      have hc : Continuous fun t : ℝ => ((Φ u t : ↥(K \ M)) : S) := by
        have h1 := e.continuousOn_symm.comp_continuous hZc fun t => (key _ (hZlt u t)).1
        refine h1.congr fun t => ?_
        rw [hΦ]
        rfl
      exact continuous_induced_rng.mpr hc
    · obtain ⟨hlt, hpos, -⟩ := hVfacts y hy
      have h1 : ContinuousAt (fun y : ↥(K \ M) => ‖((e (y : S) : halfPlane) : ℂ)‖) y :=
        continuous_norm.continuousAt.comp (continuous_subtype_val.continuousAt.comp
          ((e.continuousAt hy.1).comp continuous_subtype_val.continuousAt))
      exact ContinuousAt.comp (g := σ) (hρσ _ hpos hlt).2 h1
    · intro t
      refine ⟨hΦs u t, ?_, ?_⟩
      · show e ((Φ u t : ↥(K \ M)) : S) ∈ Metric.ball (e p) r
        rw [heΦ, Metric.mem_ball, hdist]
        exact hZlt u t
      · show ((e ((Φ u t : ↥(K \ M)) : S) : halfPlane) : ℂ) ∈
          ⋂ v ∈ dirs.erase (u : ℂ), {w : ℂ | w ≠ (‖w‖ : ℂ) * v}
        rw [heΦ]
        refine Set.mem_iInter₂.mpr fun v hv => ?_
        show (ρ t : ℂ) * (u : ℂ) ≠ (‖(ρ t : ℂ) * (u : ℂ)‖ : ℂ) * v
        rw [hZnorm]
        intro h1
        have h2 : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hρ t).1.ne'
        exact (Finset.mem_erase.mp hv).1 (mul_left_cancel₀ h2 h1).symm
    · intro t
      show σ ‖((e ((Φ u t : ↥(K \ M)) : S) : halfPlane) : ℂ)‖ = t
      rw [heΦ]
      show σ ‖(ρ t : ℂ) * (u : ℂ)‖ = t
      rw [hZnorm, hσρ]
    · intro y hy
      obtain ⟨hlt, hpos, hyu⟩ := hVfacts y hy
      exact hrec u y hy.1 hlt hpos hyu
  · intro y hy
    have hlt : ‖((e (y : S) : halfPlane) : ℂ)‖ < r := by
      rw [← hdist]
      exact hy.2
    obtain ⟨v, hv, hpos, hvim, hyv⟩ := hdecomp y hy.1
    exact ⟨Φ ⟨v, hv, hvim⟩, ⟨_, rfl⟩, _, hrec ⟨v, hv, hvim⟩ y hy.1 hlt hpos hyv⟩

end diagrams

end MarkedSurface

