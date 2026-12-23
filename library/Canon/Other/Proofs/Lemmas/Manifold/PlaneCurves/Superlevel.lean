import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneLevel
import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Low levels of a function vanishing at infinity

A positive smooth function on the plane that tends to zero at infinity and has no critical point
outside some disc has a circle as each low level, with the higher values inside.

## Main results

* `Canon.PlaneCurves.exists_diffeomorph_superlevel`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped ContDiff Manifold

namespace Canon.PlaneCurves

/-- A positive smooth function on the plane with compact superlevels and bounded critical set has,
at every low value, a circle as level and the inside of the circle as superlevel. -/
theorem exists_diffeomorph_superlevel {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hpos : ∀ z, 0 < g z)
    (hc : ∀ c, 0 < c → IsCompact {z | c ≤ g z}) {R : ℝ}
    (hcrit : ∀ z, fderiv ℝ g z = 0 → ‖z‖ ≤ R) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε < ε₀ → ∃ ψ : ℂ ≃ₘ[ℝ] ℂ,
      (∀ z, g (ψ z) = ε ↔ ‖z‖ = 1) ∧ (∀ z, ε < g (ψ z) ↔ ‖z‖ < 1) ∧
      ∀ z, g z = ε → fderiv ℝ g z ≠ 0 := by
  set B := closedBall (0 : ℂ) (max R 0)
  have h0B : (0 : ℂ) ∈ B := mem_closedBall_self (le_max_right _ _)
  obtain ⟨z₀, -, hmin⟩ := (isCompact_closedBall (0 : ℂ) (max R 0)).exists_isMinOn ⟨0, h0B⟩
    hg.continuous.continuousOn
  refine ⟨g z₀, hpos _, fun ε hε hεz => ?_⟩
  have hB : ∀ z ∈ B, ε < g z := fun z hz => hεz.trans_le (hmin hz)
  have hcrit' : ∀ z, fderiv ℝ g z = 0 → z ∈ B := fun z hz =>
    mem_closedBall_zero_iff.2 ((hcrit z hz).trans (le_max_left _ _))
  have hreg : ∀ z, g z = ε → fderiv ℝ g z ≠ 0 := fun z hz hd => (hB z (hcrit' z hd)).ne' hz
  set K := {z | g z = ε}
  have hK : IsCompact K := (hc ε hε).of_isClosed_subset (isClosed_eq hg.continuous continuous_const)
    fun z (hz : g z = ε) => hz.ge
  obtain ⟨n, ψ, hdisj, hunion⟩ := Alexander.exists_circles (h := fun z => g z - ε) isOpen_univ hK
    (subset_univ _) (hg.sub contDiff_const).contDiffOn (fun x _ => by simp [K, sub_eq_zero])
    fun x hx => by rw [fderiv_sub_const]; exact hreg x hx
  have hon : ∀ i z, ‖z‖ = 1 → g (ψ i z) = ε := fun i z hz =>
    hunion.subset (mem_iUnion.2 ⟨i, z, mem_sphere_zero_iff_norm.2 hz, rfl⟩)
  -- the values inside every circle are higher
  have hin : ∀ i z, ‖z‖ < 1 → ε < g (ψ i z) := by
    intro i
    obtain ⟨w, hw, hwmin⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ (hg.continuous.comp (ψ i).continuous).continuousOn
    have hlow : ε ≤ g (ψ i w) := by
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
      · refine (hB _ (hcrit' _ (IsLocalMin.fderiv_eq_zero ?_))).le
        have hnb : ψ i '' ball 0 1 ∈ 𝓝 (ψ i w) :=
          ((ψ i).toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
            (mem_image_of_mem _ (mem_ball_zero_iff.2 h))
        filter_upwards [hnb] with y hy
        obtain ⟨u, hu, rfl⟩ := hy
        exact hwmin (ball_subset_closedBall hu)
      · exact (hon i w h).ge
    intro z hz
    have hge : ∀ u : ℂ, ‖u‖ ≤ 1 → ε ≤ g (ψ i u) := fun u hu =>
      hlow.trans (hwmin (mem_closedBall_zero_iff.2 hu))
    refine (hge z hz.le).lt_of_ne fun he => (hB _ (hcrit' _ (IsLocalMin.fderiv_eq_zero ?_))).ne he
    filter_upwards [((ψ i).toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_zero_iff.2 hz))] with y hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact he ▸ hge u (mem_ball_zero_iff.1 hu).le
  -- so each disc holds the middle disc
  have hmid : ∀ i, B ⊆ ψ i '' ball 0 1 := fun i => by
    have hpre : IsPreconnected B := (convex_closedBall _ _).isPreconnected
    have hcov : B ⊆ ψ i '' ball 0 1 ∪ ψ i '' (closedBall 0 1)ᶜ := fun z hz => by
      obtain ⟨u, rfl⟩ := (ψ i).toEquiv.surjective z
      rcases lt_trichotomy ‖u‖ 1 with h | h | h
      · exact Or.inl ⟨u, mem_ball_zero_iff.2 h, rfl⟩
      · exact absurd (hon i u h) (hB _ hz).ne'
      · exact Or.inr ⟨u, by simpa using h, rfl⟩
    refine hpre.subset_left_of_subset_union ((ψ i).toHomeomorph.isOpenMap _ isOpen_ball)
      ((ψ i).toHomeomorph.isOpenMap _ isClosed_closedBall.isOpen_compl) ?_ hcov ?_
    · exact (disjoint_image_iff (ψ i).toEquiv.injective).2
        (disjoint_compl_right.mono_left ball_subset_closedBall)
    -- the lowest value on the disc is on the circle, the highest a critical value
    · obtain ⟨w, hw, hwmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
        ⟨0, mem_closedBall_self zero_le_one⟩ (hg.continuous.comp (ψ i).continuous).continuousOn
      have h1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).lt_of_ne fun h =>
        (hin i 0 (by simp)).not_ge ((hwmax (mem_closedBall_self zero_le_one)).trans (hon i w h).le)
      refine ⟨ψ i w, hcrit' _ (IsLocalMax.fderiv_eq_zero ?_), w, mem_ball_zero_iff.2 h1, rfl⟩
      filter_upwards [((ψ i).toHomeomorph.isOpenMap _ isOpen_ball).mem_nhds
        (mem_image_of_mem _ (mem_ball_zero_iff.2 h1))] with y hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact hwmax (ball_subset_closedBall hu)
  -- hence there is one circle
  have hsub : ∀ i k, ψ i '' ball 0 1 ⊆ ψ k '' ball 0 1 := fun i k => by
    refine ((convex_ball _ _).isPreconnected.image _ (ψ i).continuous.continuousOn)
      |>.subset_left_of_subset_union ((ψ k).toHomeomorph.isOpenMap _ isOpen_ball)
      ((ψ k).toHomeomorph.isOpenMap _
        (isClosed_closedBall (x := (0 : ℂ)) (ε := 1)).isOpen_compl) ?_ ?_
      ⟨0, hmid i h0B, hmid k h0B⟩
    · exact (disjoint_image_iff (ψ k).toEquiv.injective).2
        (disjoint_compl_right.mono_left ball_subset_closedBall)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu⟩ := (ψ k).toEquiv.surjective (ψ i z)
      change ψ k u = ψ i z at hu
      rw [← hu]
      rcases lt_trichotomy ‖u‖ 1 with h | h | h
      · exact Or.inl ⟨u, mem_ball_zero_iff.2 h, rfl⟩
      · exact absurd (hu ▸ hon k u h) (hin i z (mem_ball_zero_iff.1 hz)).ne'
      · exact Or.inr ⟨u, by simpa using h, rfl⟩
  have hone : ∀ i k : Fin n, i = k := fun i k => by
    by_contra hne
    have heq : ψ i '' ball 0 1 = ψ k '' ball 0 1 := (hsub i k).antisymm (hsub k i)
    have hcl : ψ i '' closedBall 0 1 = ψ k '' closedBall 0 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact (((ψ i).toHomeomorph.image_closure _).trans (congrArg closure heq)).trans
        ((ψ k).toHomeomorph.image_closure _).symm
    have hsp : ∀ i, ψ i '' sphere 0 1 = ψ i '' closedBall 0 1 \ ψ i '' ball 0 1 := fun i => by
      exact (congrArg (ψ i '' ·) closedBall_sdiff_ball.symm).trans
        (image_sdiff (ψ i).toEquiv.injective _ _)
    refine (hdisj hne).ne_of_mem (mem_image_of_mem (ψ i) (show (1 : ℂ) ∈ sphere 0 1 by simp))
      (b := ψ i 1) ?_ rfl
    show ψ i 1 ∈ ψ k '' sphere 0 1
    rw [hsp k, ← hcl, ← heq, ← hsp i]
    exact mem_image_of_mem _ (by simp)
  -- there is one, as the level is not empty
  have hnonempty : Nonempty (Fin n) := by
    by_contra hn
    have hK0 : ∀ z, g z ≠ ε := fun z hz => by
      obtain ⟨i, -⟩ := mem_iUnion.1 (hunion.superset hz)
      exact hn ⟨i⟩
    have hall : ∀ z, ε < g z := fun z => by
      by_contra hz
      obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ (0 : ℂ))
        hg.continuous.continuousOn ⟨not_lt.1 hz, (hB 0 h0B).le⟩
      exact hK0 y hy
    exact noncompact_univ ℂ (by
      convert hc ε hε using 1
      exact (eq_univ_of_forall fun z => (hall z).le).symm)
  obtain ⟨i⟩ := hnonempty
  refine ⟨ψ i, ?_, ?_, hreg⟩
  all_goals
    have hout : ∀ z : ℂ, 1 < ‖z‖ → g (ψ i z) < ε := by
      intro z hz
      have hne : ∀ u : ℂ, 1 < ‖u‖ → g (ψ i u) ≠ ε := fun u hu he => by
        obtain ⟨k, v, hv, hvu⟩ := mem_iUnion.1 (hunion.superset he)
        obtain rfl := hone k i
        exact hu.ne' ((ψ k).injective hvu ▸ mem_sphere_zero_iff_norm.1 hv)
      by_contra hlt
      obtain ⟨r, hr⟩ := ((hc ε hε).image (ψ i).symm.continuous).isBounded.subset_closedBall 0
      obtain ⟨u, hu1, hu2⟩ : ∃ u : ℂ, 1 < ‖u‖ ∧ g (ψ i u) < ε := by
        refine ⟨((max r 1 + 1 : ℝ) : ℂ), ?_, lt_of_not_ge fun hge => ?_⟩ <;>
          have hn : ‖((max r 1 + 1 : ℝ) : ℂ)‖ = max r 1 + 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by linarith [le_max_right r 1])]
        · rw [hn]; linarith [le_max_right r 1]
        · have := mem_closedBall_zero_iff.1 (hr ⟨_, hge, (ψ i).symm_apply_apply _⟩)
          linarith [le_max_left r 1]
      obtain ⟨y, hy, hye⟩ := (isPreconnected_compl_closedBall (0 : ℂ) 1).intermediate_value
        (show u ∈ (closedBall (0 : ℂ) 1)ᶜ by simpa using hu1) (by simpa using hz)
        (hg.continuous.comp (ψ i).continuous).continuousOn ⟨hu2.le, not_lt.1 hlt⟩
      exact hne y (by simpa using hy) hye
  · refine fun z => ⟨fun he => ?_, hon i z⟩
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    exacts [absurd he (hin i z h).ne', h, absurd he (hout z h).ne]
  · refine fun z => ⟨fun hlt => ?_, hin i z⟩
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    exacts [h, absurd (hon i z h) hlt.ne', absurd hlt (hout z h).not_gt]

end Canon.PlaneCurves
