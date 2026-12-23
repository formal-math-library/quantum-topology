/-
Radii of annuli in a chart given by zeros of functions increasing in the radius.
-/
import Canon.Lemmas.Skein.ChartAnnuli

/-!
# Radii given by zeros, glued to given radii

An annulus in a chart of angle and radius (`Skein.PlanarAnnuli.chartAnnulus`) lies between two
curves `R = r₁ s` and `R = r₂ s`.  When a piece of the annulus is replaced by a piece of another
shape, for instance a band with a straight side by a rounded turn-back, the new boundary curves
have no closed formula in the chart: over the angles `s` of the new piece the radius is the
zero of a function `G (s, ·)`, where `G` is a defining function of the new edge read in the
chart.

This file glues the two descriptions.  Let `Z` be an open set of pairs `(s, R)` whose fibres
over the angles are intervals, on which `G` is smooth with a positive derivative in the radius,
and let `Θ₀` be a closed set of angles with non-empty fibres.  If `G (s, ·)` has a zero in every
non-empty fibre, and if the given smooth radius `ρ` is that zero over the angles outside `Θ₀`,
then the function equal to the zero over the angles with non-empty fibres and to `ρ` elsewhere
is smooth, and it cuts every fibre into the part where `G` is negative and the part where it is
positive.

## Main statements

* `Skein.PlanarAnnuli.strictMonoOn_of_fderiv_pos`: a positive derivative in the radius makes
  the function strictly increasing in the radius.
* `Skein.PlanarAnnuli.exists_radius_of_forall_zero`: the glued radius.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Skein.PlanarAnnuli

/-- A function of the angle and the radius which is differentiable with a positive derivative
in the radius at the points `(s, R)` with `R` in an interval `J` is strictly increasing in `R`
on `J`. -/
theorem strictMonoOn_of_fderiv_pos {G : ℝ × ℝ → ℝ} {s : ℝ} {J : Set ℝ} (hJ : OrdConnected J)
    (hG : ∀ R ∈ J, DifferentiableAt ℝ G (s, R))
    (hd : ∀ R ∈ J, 0 < fderiv ℝ G (s, R) (0, 1)) :
    StrictMonoOn (fun R => G (s, R)) J := by
  have hder : ∀ R ∈ J, HasDerivAt (fun R => G (s, R)) (fderiv ℝ G (s, R) (0, 1)) R := by
    intro R hR
    have h2 : HasDerivAt (fun R : ℝ => ((s, R) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) R :=
      (hasDerivAt_const R s).prodMk (hasDerivAt_id R)
    exact (hG R hR).hasFDerivAt.comp_hasDerivAt R h2
  refine strictMonoOn_of_deriv_pos hJ.convex
    (fun R hR => (hder R hR).continuousAt.continuousWithinAt) fun R hR => ?_
  rw [(hder R (interior_subset hR)).deriv]
  exact hd R (interior_subset hR)

/-- **A radius given by zeros, glued to a given radius.**  Let `Z` be an open set of pairs
`(s, R)` of an angle and a radius, invariant under the period `1` of the angle, whose fibres
over the angles are intervals.  Let `G` be smooth with a positive derivative in `R` at the
points of `Z`, of period `1` in `s` there, with a zero in every non-empty fibre.  Let `Θ₀` be a
closed set of angles with non-empty fibres, and `ρ` a smooth function of period `1` such that
for the angles `s` outside `Θ₀` with a non-empty fibre the value `ρ s` is the zero of `G (s, ·)`
in the fibre.  Then there is a smooth function `r` of period `1` which is `ρ` outside `Θ₀` and
such that for every angle `s` with a non-empty fibre the value `r s` is the zero of `G (s, ·)`
in the fibre: below it `G` is negative, above it positive. -/
theorem exists_radius_of_forall_zero {G : ℝ × ℝ → ℝ} {ρ : ℝ → ℝ} {Z : Set (ℝ × ℝ)}
    {Θ₀ : Set ℝ} (hZ : IsOpen Z) (hconn : ∀ s, OrdConnected {R | (s, R) ∈ Z})
    (hZper : ∀ s R, (s + 1, R) ∈ Z ↔ (s, R) ∈ Z) (hΘ₀ : IsClosed Θ₀)
    (hsub : ∀ s ∈ Θ₀, ∃ R, (s, R) ∈ Z) (hρ : ContDiff ℝ ∞ ρ) (hρper : ∀ s, ρ (s + 1) = ρ s)
    (hG : ∀ p ∈ Z, ContDiffAt ℝ ∞ G p) (hd : ∀ p ∈ Z, 0 < fderiv ℝ G p (0, 1))
    (hGper : ∀ s R, (s, R) ∈ Z → G (s + 1, R) = G (s, R))
    (hex : ∀ s R, (s, R) ∈ Z → ∃ R', (s, R') ∈ Z ∧ G (s, R') = 0)
    (hagree : ∀ s R, (s, R) ∈ Z → s ∉ Θ₀ → (s, ρ s) ∈ Z ∧ G (s, ρ s) = 0) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ s, r (s + 1) = r s) ∧ (∀ s, s ∉ Θ₀ → r s = ρ s) ∧
      ∀ s R, (s, R) ∈ Z → (s, r s) ∈ Z ∧ G (s, r s) = 0 ∧
        (0 ≤ G (s, R) ↔ r s ≤ R) ∧ (G (s, R) ≤ 0 ↔ R ≤ r s) := by
  classical
  set Θ : Set ℝ := {s | ∃ R, (s, R) ∈ Z} with hΘdef
  have hmono : ∀ s, StrictMonoOn (fun R => G (s, R)) {R | (s, R) ∈ Z} := fun s =>
    strictMonoOn_of_fderiv_pos (hconn s)
      (fun R hR => (hG (s, R) hR).differentiableAt (by simp)) fun R hR => hd (s, R) hR
  have hexΘ : ∀ s ∈ Θ, ∃ R', (s, R') ∈ Z ∧ G (s, R') = 0 := fun s ⟨R, hR⟩ => hex s R hR
  choose! z hz using hexΘ
  let r : ℝ → ℝ := fun s => if s ∈ Θ then z s else ρ s
  have hrΘ : ∀ s ∈ Θ, r s = z s := fun s hs => if_pos hs
  have hrout : ∀ s, s ∉ Θ → r s = ρ s := fun s hs => if_neg hs
  have hrmem : ∀ s ∈ Θ, (s, r s) ∈ Z := fun s hs => by
    rw [hrΘ s hs]
    exact (hz s hs).1
  have hrzero : ∀ s ∈ Θ, G (s, r s) = 0 := fun s hs => by
    rw [hrΘ s hs]
    exact (hz s hs).2
  have huniq : ∀ s R, (s, R) ∈ Z → G (s, R) = 0 → R = r s := by
    intro s R hR h0
    have hs : s ∈ Θ := ⟨R, hR⟩
    exact (hmono s).injOn hR (hrmem s hs) (h0.trans (hrzero s hs).symm)
  have hroff : ∀ s, s ∉ Θ₀ → r s = ρ s := by
    intro s hs
    by_cases hsΘ : s ∈ Θ
    · obtain ⟨R, hR⟩ := hsΘ
      exact (huniq s _ (hagree s R hR hs).1 (hagree s R hR hs).2).symm
    · exact hrout s hsΘ
  have hcut : ∀ s R, (s, R) ∈ Z → (0 ≤ G (s, R) ↔ r s ≤ R) ∧ (G (s, R) ≤ 0 ↔ R ≤ r s) := by
    intro s R hR
    have hs : s ∈ Θ := ⟨R, hR⟩
    have h1 := (hmono s).le_iff_le (hrmem s hs) hR
    have h2 := (hmono s).le_iff_le hR (hrmem s hs)
    simp only [hrzero s hs] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨r, ?_, ?_, hroff, fun s R hR => ⟨hrmem s ⟨R, hR⟩, hrzero s ⟨R, hR⟩, hcut s R hR⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro s₀
    by_cases hs₀ : s₀ ∈ Θ
    · have hZn : Z ∈ 𝓝 (s₀, r s₀) := hZ.mem_nhds (hrmem s₀ hs₀)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hZn
      have hbox : ∀ s R, |s - s₀| < ε → |R - r s₀| < ε → (s, R) ∈ Z := by
        intro s R h1 h2
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt h1 h2
      have hΘn : ∀ᶠ s in 𝓝 s₀, s ∈ Θ := by
        have : ∀ᶠ s in 𝓝 s₀, |s - s₀| < ε := by
          have h := Metric.ball_mem_nhds s₀ hε
          filter_upwards [h] with s hs
          rwa [Metric.mem_ball, Real.dist_eq] at hs
        filter_upwards [this] with s hs
        exact ⟨r s₀, hbox s (r s₀) hs (by simpa using hε)⟩
      have hzero : ∀ᶠ s in 𝓝 s₀, G (s, r s) = 0 := by
        filter_upwards [hΘn] with s hs using hrzero s hs
      have hcont : ContinuousAt r s₀ := by
        rw [Metric.continuousAt_iff]
        intro e he
        set e' := min (e / 2) (ε / 2) with he'def
        have he'0 : 0 < e' := lt_min (by linarith) (by linarith)
        have he'1 : e' ≤ e / 2 := min_le_left _ _
        have he'2 : e' ≤ ε / 2 := min_le_right _ _
        have hlo : (s₀, r s₀ - e') ∈ Z :=
          hbox _ _ (by simpa using hε) (by rw [abs_lt]; constructor <;> linarith)
        have hhi : (s₀, r s₀ + e') ∈ Z :=
          hbox _ _ (by simpa using hε) (by rw [abs_lt]; constructor <;> linarith)
        have hneg : G (s₀, r s₀ - e') < 0 := by
          have h := hmono s₀ hlo (hrmem s₀ hs₀) (by linarith : r s₀ - e' < r s₀)
          simpa [hrzero s₀ hs₀] using h
        have hpos : 0 < G (s₀, r s₀ + e') := by
          have h := hmono s₀ (hrmem s₀ hs₀) hhi (by linarith : r s₀ < r s₀ + e')
          simpa [hrzero s₀ hs₀] using h
        have hc : ∀ R, (s₀, R) ∈ Z → ContinuousAt (fun s : ℝ => G (s, R)) s₀ := by
          intro R hR
          have h3 : ContinuousAt G (s₀, R) := (hG _ hR).continuousAt
          have h4 : ContinuousAt (fun s : ℝ => ((s, R) : ℝ × ℝ)) s₀ :=
            continuousAt_id.prodMk continuousAt_const
          exact ContinuousAt.comp (g := G) h3 h4
        have e1 : ∀ᶠ s in 𝓝 s₀, G (s, r s₀ - e') < 0 :=
          (hc _ hlo).eventually (gt_mem_nhds hneg)
        have e2 : ∀ᶠ s in 𝓝 s₀, 0 < G (s, r s₀ + e') :=
          (hc _ hhi).eventually (lt_mem_nhds hpos)
        have e3 : ∀ᶠ s in 𝓝 s₀, |s - s₀| < ε := by
          filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
          rwa [Metric.mem_ball, Real.dist_eq] at hs
        have key : ∀ᶠ s in 𝓝 s₀, dist (r s) (r s₀) < e := by
          filter_upwards [e1, e2, e3, hΘn] with s h1 h2 h3 hs
          have hlo' : (s, r s₀ - e') ∈ Z :=
            hbox _ _ h3 (by rw [abs_lt]; constructor <;> linarith)
          have hhi' : (s, r s₀ + e') ∈ Z :=
            hbox _ _ h3 (by rw [abs_lt]; constructor <;> linarith)
          have h5 : r s₀ - e' < r s := by
            by_contra hcon
            have h9 : 0 ≤ G (s, r s₀ - e') := ((hcut s _ hlo').1).2 (not_lt.1 hcon)
            linarith
          have h6 : r s < r s₀ + e' := by
            by_contra hcon
            have h9 : G (s, r s₀ + e') ≤ 0 := ((hcut s _ hhi').2).2 (not_lt.1 hcon)
            linarith
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
        exact Metric.eventually_nhds_iff.1 key
      exact contDiffAt_of_forall_zero (hG _ (hrmem s₀ hs₀)) (hd _ (hrmem s₀ hs₀)).ne' hcont
        hzero
    · have hs₀' : s₀ ∉ Θ₀ := fun h => hs₀ (hsub s₀ h)
      have hev : ∀ᶠ s in 𝓝 s₀, r s = ρ s := by
        filter_upwards [hΘ₀.isOpen_compl.mem_nhds hs₀'] with s hs using hroff s hs
      exact hρ.contDiffAt.congr_of_eventuallyEq hev
  · intro s
    by_cases hs : s ∈ Θ
    · obtain ⟨R, hR⟩ := hs
      have hs1 : s + 1 ∈ Θ := ⟨R, (hZper s R).2 hR⟩
      have hm : (s, r (s + 1)) ∈ Z := (hZper s _).1 (hrmem (s + 1) hs1)
      refine huniq s _ hm ?_
      rw [← hGper s _ hm]
      exact hrzero (s + 1) hs1
    · have hs1 : s + 1 ∉ Θ := fun ⟨R, hR⟩ => hs ⟨R, (hZper s R).1 hR⟩
      rw [hrout s hs, hrout (s + 1) hs1, hρper s]

end Skein.PlanarAnnuli
