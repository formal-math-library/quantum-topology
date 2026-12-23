/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Height
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Splice
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Windows of knots near a given knot

All knots that are `C¹` close to a given one are graphs over one short window in a chart in which
the velocity of the given knot points upwards.

## Main results

* `SkeinStructure.NullType.IsChartBox.exists_inverse`: the inverse of a chart.
* `SkeinStructure.NullType.IsChartBox.exists_window`: the window.
-/

open Set Metric Real Filter Function Skein.DiscArc
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinStructure.NullType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curves are `ε` close with their velocities. -/
def IsClose (ε : ℝ) (k T : ℝ → E) : Prop :=
  ∀ t, ‖T t - k t‖ ≤ ε ∧ ‖deriv T t - deriv k t‖ ≤ ε

variable {q : ℝ × ℂ → E} {lo hi R : ℝ}

/-- A chart on a box is a chart on a thinner box. -/
theorem IsChartBox.mono (hq : IsChartBox q lo hi R) {R' : ℝ} (h : R' ≤ R) :
    IsChartBox q lo hi R' :=
  have hsub : Ioo lo hi ×ˢ ball (0 : ℂ) R' ⊆ Ioo lo hi ×ˢ ball 0 R :=
    prod_mono le_rfl (ball_subset_ball h)
  ⟨hq.contDiffOn.mono hsub, hq.injOn.mono hsub, fun p hp => hq.fderiv_injective p (hsub hp)⟩

variable [FiniteDimensional ℝ E]

/-- A chart on a box in a three-dimensional space has open image and a smooth inverse. -/
theorem IsChartBox.exists_inverse (hq : IsChartBox q lo hi R) (hE : Module.finrank ℝ E = 3) :
    ∃ g : E → ℝ × ℂ, IsOpen (q '' (Ioo lo hi ×ˢ ball 0 R)) ∧
      ContDiffOn ℝ ∞ g (q '' (Ioo lo hi ×ˢ ball 0 R)) ∧
      ∀ p ∈ Ioo lo hi ×ˢ ball (0 : ℂ) R, g (q p) = p := by
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℂ) := by
    rw [hE, Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] ℝ × ℂ) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hfin
  set S := Ioo lo hi ×ˢ ball (0 : ℂ) R
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hder : ∀ p ∈ S, Bijective (fderiv ℝ (e ∘ q) p) := fun p hp => by
    have hinj : Injective (fderiv ℝ (e ∘ q) p) := by
      rw [e.comp_fderiv]
      exact e.injective.comp (hq.fderiv_injective p hp)
    exact ⟨hinj, LinearMap.surjective_of_injective
      (f := ((fderiv ℝ (e ∘ q) p : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)) hinj⟩
  have hinjOn : InjOn (e ∘ q) S := e.injective.comp_injOn hq.injOn
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hS
    (e.contDiff.comp_contDiffOn hq.contDiffOn) hinjOn hder
  have himg : q '' S = e ⁻¹' ((e ∘ q) '' S) := by
    rw [image_comp, e.injective.preimage_image]
  refine ⟨fun y => invFunOn (e ∘ q) S (e y), himg ▸ hopen.preimage e.continuous, ?_, fun p hp => ?_⟩
  · rw [himg]
    exact hinv.comp e.contDiff.contDiffOn fun y hy => hy
  · exact hinjOn.leftInvOn_invFunOn hp

/-- **The window.** If the velocity of the knot `k` at `t₀` is carried upwards by a chart, the
knots close to `k` are graphs in a thinner chart over one short window round `t₀`, the coordinates
being those of the inverse of the chart. -/
theorem IsChartBox.exists_window (hq : IsChartBox q lo hi R) (hE : Module.finrank ℝ E = 3)
    (k : Knot.Link 𝓘(ℝ, E) E 1) {t₀ x₀ : ℝ} (hx₀ : x₀ ∈ Ioo lo hi) (hR : 0 < R)
    (hk : k 0 t₀ = q (x₀, 0)) {z : ℝ × ℂ} (hz : 0 < z.1)
    (hzk : fderiv ℝ q (x₀, 0) z = deriv (k 0) t₀) :
    ∃ (R' η ε : ℝ) (g : E → ℝ × ℂ), R' ≤ R ∧ 0 < η ∧ η < π ∧ 0 < ε ∧
      ∀ T : Knot.Link 𝓘(ℝ, E) E 1, IsClose ε (k 0) (T 0) → ∃ X V,
        IsGraph q lo hi R' (t₀ - η) (t₀ + η) X V (T 0) ∧
          ∀ t ∈ Icc (t₀ - η) (t₀ + η), (X t, V t) = g (T 0 t) := by
  obtain ⟨g, hO, hg, hgq⟩ := hq.exists_inverse hE
  set O := q '' (Ioo lo hi ×ˢ ball (0 : ℂ) R)
  have hp₀ : (x₀, (0 : ℂ)) ∈ Ioo lo hi ×ˢ ball (0 : ℂ) R := ⟨hx₀, mem_ball_self hR⟩
  have hkO : k 0 t₀ ∈ O := hk ▸ mem_image_of_mem q hp₀
  -- the height grows along every curve close to the knot
  set Φ : E × E → ℝ := fun p => (fderiv ℝ g p.1 p.2).1 with hΦdef
  have hΦc : ContinuousOn Φ (O ×ˢ univ) :=
    continuous_fst.comp_continuousOn ((((hg.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      continuousOn_fst fun p hp => hp.1)).clm_apply continuousOn_snd)
  have hΦ₀ : 0 < Φ (k 0 t₀, deriv (k 0) t₀) := by
    have hdq := ((hq.contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp₀)
      ).differentiableAt (by simp)).hasFDerivAt
    have hdg := ((hg.contDiffAt (hO.mem_nhds (mem_image_of_mem q hp₀))).differentiableAt
      (by simp)).hasFDerivAt
    have hid : g ∘ q =ᶠ[𝓝 (x₀, (0 : ℂ))] id :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp₀) fun p hp => hgq p hp
    have h1 := (hdg.comp (x₀, (0 : ℂ)) hdq).fderiv
    rw [hid.fderiv_eq, fderiv_id] at h1
    have h2 : fderiv ℝ g (k 0 t₀) (deriv (k 0) t₀) = z := by
      rw [hk, ← hzk]
      exact (DFunLike.congr_fun h1 z).symm
    simpa [hΦdef, h2] using hz
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    ((hO.prod isOpen_univ).mem_nhds ⟨hkO, trivial⟩)
    ((hΦc.continuousAt ((hO.prod isOpen_univ).mem_nhds ⟨hkO, trivial⟩)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds hΦ₀)))
  have hk1 : ContDiff ℝ ∞ (k 0) := k.contDiff 0
  have hdk : Continuous (deriv (k 0)) := hk1.continuous_deriv (by simp)
  obtain ⟨η₁, hη₁, hη₁sub⟩ := Metric.mem_nhds_iff.1
    (((hk1.continuous.prodMk hdk).continuousAt (x := t₀)).preimage_mem_nhds
      (ball_mem_nhds (k 0 t₀, deriv (k 0) t₀) (half_pos hρ)))
  set η₂ := min (η₁ / 2) (π / 2)
  have hη₂ : 0 < η₂ := lt_min (by linarith) (by linarith [pi_pos])
  have hη₂π : η₂ < π := (min_le_right _ _).trans_lt (by linarith [pi_pos])
  -- the rest of the knot keeps away
  set S := k 0 '' Icc (t₀ + η₂) (t₀ + 2 * π - η₂)
  have hS : k 0 t₀ ∉ S := by
    rintro ⟨t, ht, he⟩
    obtain ⟨n, hn⟩ := (k.injective he).2
    have h1 : (0 : ℝ) < n := by nlinarith [ht.1, pi_pos]
    have h2 : (n : ℝ) < 1 := by nlinarith [ht.2, pi_pos]
    have : (0 : ℤ) < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h2
    omega
  obtain ⟨d, hd, hdS⟩ := Metric.mem_nhds_iff.1
    (((isCompact_Icc.image hk1.continuous).isClosed.isOpen_compl).mem_nhds hS)
  -- a thin box
  obtain ⟨w, hw, hwsub⟩ := Metric.mem_nhds_iff.1
    ((hq.contDiffOn.continuousOn.continuousAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp₀)
      ).preimage_mem_nhds (hk ▸ ball_mem_nhds (k 0 t₀) (by linarith : (0 : ℝ) < d / 3)))
  set R' := min R w
  have hR' : 0 < R' := lt_min hR hw
  set w' := min w (min (x₀ - lo) (hi - x₀))
  have hw' : 0 < w' := lt_min hw (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  have hgk : g (k 0 t₀) = (x₀, 0) := by rw [hk, hgq _ hp₀]
  obtain ⟨ρ₂, hρ₂, hρ₂sub⟩ := Metric.mem_nhds_iff.1
    ((hg.continuousOn.continuousAt (hO.mem_nhds hkO)).preimage_mem_nhds
      (ball_mem_nhds (g (k 0 t₀)) (lt_min hw' hR')))
  obtain ⟨η₃, hη₃, hη₃sub⟩ := Metric.mem_nhds_iff.1
    ((hk1.continuous.continuousAt (x := t₀)).preimage_mem_nhds
      (ball_mem_nhds (k 0 t₀) (half_pos hρ₂)))
  set η := min (η₂ / 2) (η₃ / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηle : η ≤ η₂ / 2 := min_le_left _ _
  refine ⟨R', η, min (ρ / 4) (min (d / 3) (ρ₂ / 4)), g, min_le_left _ _, hη, by linarith,
    lt_min (by linarith) (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  have hTc : ContDiff ℝ ∞ (T 0) := T.contDiff 0
  -- the coordinates of the curve on a larger window
  have hlarge : ∀ t, |t - t₀| < η₁ → T 0 t ∈ O ∧ 0 < Φ (T 0 t, deriv (T 0) t) := by
    intro t ht
    have h1 : (k 0 t, deriv (k 0) t) ∈ ball (k 0 t₀, deriv (k 0) t₀) (ρ / 2) :=
      hη₁sub (by rwa [mem_ball, Real.dist_eq])
    have h2 : dist (T 0 t, deriv (T 0) t) (k 0 t, deriv (k 0) t) ≤ ρ / 4 := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_le ((hT t).1.trans (min_le_left _ _)) ((hT t).2.trans (min_le_left _ _))
    have h3 := hρsub (show (T 0 t, deriv (T 0) t) ∈ ball (k 0 t₀, deriv (k 0) t₀) ρ by
      rw [mem_ball] at h1 ⊢
      linarith [dist_triangle (T 0 t, deriv (T 0) t) (k 0 t, deriv (k 0) t)
        (k 0 t₀, deriv (k 0) t₀)])
    exact ⟨h3.1.1, h3.2⟩
  have hsmall : ∀ t, |t - t₀| ≤ η →
      |(g (T 0 t)).1 - x₀| < w' ∧ ‖(g (T 0 t)).2‖ < R' := by
    intro t ht
    have h1 : k 0 t ∈ ball (k 0 t₀) (ρ₂ / 2) := hη₃sub (by
      rw [mem_ball, Real.dist_eq]
      linarith [min_le_right (η₂ / 2) (η₃ / 2)])
    have h3 : g (T 0 t) ∈ ball (g (k 0 t₀)) (min w' R') := hρ₂sub (show T 0 t ∈ ball _ ρ₂ by
      rw [mem_ball] at h1 ⊢
      have := (hT t).1.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [← dist_eq_norm] at this
      linarith [dist_triangle (T 0 t) (k 0 t) (k 0 t₀)])
    rw [hgk, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right] at h3
    exact ⟨h3.1.trans_le (min_le_left _ _), h3.2.trans_le (min_le_right _ _)⟩
  set χ := plateau (t₀ - 3 * η₂ / 2) (t₀ - η₂) (t₀ + η₂) (t₀ + 3 * η₂ / 2)
  have hη₂₁ : 2 * η₂ ≤ η₁ := by linarith [min_le_left (η₁ / 2) (π / 2)]
  have hdiff : ∀ t, |t - t₀| < η₁ → ContDiffAt ℝ ∞ (fun t => g (T 0 t)) t := fun t ht =>
    (hg.contDiffAt (hO.mem_nhds (hlarge t ht).1)).comp t hTc.contDiffAt
  have hcut : ContDiff ℝ ∞ fun t => χ t • g (T 0 t) := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : |t - t₀| < η₁
    · exact (contDiff_plateau _ _ _ _).contDiffAt.smul (hdiff t ht)
    · refine (contDiffAt_const (c := (0 : ℝ × ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.comp (continuous_sub_right t₀)).continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds (show 3 * η₂ / 2 < |t - t₀| by linarith))] with s hs
      have : χ s = 0 := (lt_abs.1 (show 3 * η₂ / 2 < |s - t₀| from hs)).elim
        (fun h => plateau_of_ge (by linarith) (by linarith))
        fun h => plateau_of_le (by linarith) (by linarith)
      simp [this]
  have hmid : ∀ s, |s - t₀| ≤ η₂ → χ s • g (T 0 s) = g (T 0 s) := fun s hs => by
    rw [show χ s = 1 from plateau_of_mem (by linarith) (by linarith)
      (by linarith [(abs_le.1 hs).1]) (by linarith [(abs_le.1 hs).2]), one_smul]
  have hmem : ∀ t ∈ Icc (t₀ - η) (t₀ + η), |t - t₀| ≤ η := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hval : ∀ t ∈ Icc (t₀ - η) (t₀ + η), χ t • g (T 0 t) = g (T 0 t) := fun t ht =>
    hmid t (by linarith [hmem t ht])
  -- the height increases on the larger window
  have hh : ∀ t, |t - t₀| < η₁ →
      HasDerivAt (fun t => (g (T 0 t)).1) (Φ (T 0 t, deriv (T 0) t)) t := fun t ht => by
    have h1 := ((hg.contDiffAt (hO.mem_nhds (hlarge t ht).1)).differentiableAt (by simp)
      ).hasFDerivAt.comp_hasDerivAt t ((hTc.differentiable (by simp) t).hasDerivAt)
    exact (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h1
  have hmono : StrictMonoOn (fun t => (g (T 0 t)).1) (Icc (t₀ - η₂) (t₀ + η₂)) := by
    have hin : ∀ t ∈ Icc (t₀ - η₂) (t₀ + η₂), |t - t₀| < η₁ := fun t ht =>
      lt_of_le_of_lt (b := η₂) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hh t (hin t ht)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(hh t (hin t (interior_subset ht))).deriv]
    exact (hlarge t (hin t (interior_subset ht))).2
  refine ⟨fun t => (χ t • g (T 0 t)).1, fun t => (χ t • g (T 0 t)).2,
    ⟨contDiff_fst.comp hcut, contDiff_snd.comp hcut, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ?_⟩, fun t ht => hval t ht⟩
  · have he : (fun s => (χ s • g (T 0 s)).1) =ᶠ[𝓝 t] fun s => (g (T 0 s)).1 := by
      filter_upwards [(continuous_abs.comp (continuous_sub_right t₀)).continuousAt.eventually_mem
        (isOpen_Iio.mem_nhds (show |t - t₀| < η₂ by linarith [hmem t ht]))] with s hs
      rw [hmid s (le_of_lt hs)]
    have hlt : |t - t₀| < η₁ := by linarith [hmem t ht]
    rw [he.deriv_eq, (hh t hlt).deriv]
    exact (hlarge t hlt).2
  · rw [hval t ht]
    obtain ⟨h1, h2⟩ := hsmall t (hmem t ht)
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    have h5 : w' ≤ x₀ - lo := (min_le_right _ _).trans (min_le_left _ _)
    have h6 : w' ≤ hi - x₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨⟨by linarith, by linarith⟩, mem_ball_zero_iff.2 h2⟩
  · rw [hval t ht]
    obtain ⟨p, hp, he⟩ := (hlarge t (by linarith [hmem t ht])).1
    rw [Prod.mk.eta, ← he, hgq p hp]
  · rintro ⟨p, ⟨hp1, hp2⟩, he⟩
    have ha : t₀ - η ∈ Icc (t₀ - η) (t₀ + η) := ⟨le_rfl, by linarith⟩
    have hb : t₀ + η ∈ Icc (t₀ - η) (t₀ + η) := ⟨by linarith, le_rfl⟩
    rw [hval _ ha, hval _ hb] at hp1
    have hpw : |p.1 - x₀| < w' := by
      have h1 := abs_lt.1 (hsmall _ (hmem _ ha)).1
      have h2 := abs_lt.1 (hsmall _ (hmem _ hb)).1
      exact abs_lt.2 ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
    have hpw2 : ‖p.2‖ < w := (mem_ball_zero_iff.1 hp2).trans_le (min_le_right _ _)
    have hpbox : p ∈ Ioo lo hi ×ˢ ball (0 : ℂ) R := by
      have h1 := abs_lt.1 hpw
      have h5 : w' ≤ x₀ - lo := (min_le_right _ _).trans (min_le_left _ _)
      have h6 : w' ≤ hi - x₀ := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith⟩, ball_subset_ball (min_le_left _ _) hp2⟩
    have hnear : dist (T 0 t) (k 0 t₀) < d / 3 := by
      rw [← he, hk]
      refine hwsub ?_
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right]
      exact ⟨hpw.trans_le (min_le_left _ _), hpw2⟩
    have hrest : t ∉ Icc (t₀ + η₂) (t₀ + 2 * π - η₂) := by
      intro hI
      refine hdS (show k 0 t ∈ ball (k 0 t₀) d from ?_) (mem_image_of_mem _ hI)
      have := (hT t).1.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [← dist_eq_norm, dist_comm] at this
      rw [mem_ball]
      linarith [dist_triangle (k 0 t) (T 0 t) (k 0 t₀)]
    have hgp : (g (T 0 t)).1 = p.1 := by rw [← he, hgq p hpbox]
    rcases lt_or_ge t (t₀ + η₂) with h | h
    · have := hmono ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], h.le⟩ ht.1
      linarith [hp1.2, show (g (T 0 (t₀ + η))).1 < (g (T 0 t)).1 from this]
    · have h' : t₀ + 2 * π - η₂ < t := lt_of_not_ge fun h' => hrest ⟨h, h'⟩
      have := hmono (a := t - 2 * π) (b := t₀ - η) ⟨by linarith, by linarith [ht.2]⟩
        ⟨by linarith, by linarith⟩ (by linarith [ht.2])
      have hper : T 0 (t - 2 * π) = T 0 t := (T.periodic 0).sub_eq t
      simp only [hper] at this
      linarith [hp1.1]

end SkeinStructure.NullType

end
