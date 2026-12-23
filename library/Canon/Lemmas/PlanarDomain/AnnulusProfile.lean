/-
The radial profile which carries the standard cylinder onto a round annulus.
-/
import Canon.Lemmas.PlanarDomain.Profile
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# The radial profile of an annulus

The cylinder `[0, 1] × S¹` has the collars `(t, w) ↦ (t / (1 + 2 t), w)` and
`(t, w) ↦ (1 - t / (1 + 2 t), w)` at its two ends, while the boundary circles of a round region of
the plane have the polar collars `(t, w) ↦ a + r κ(± t) w`.  To compare the two we need a radial
profile `ρ`, increasing, which turns the first kind of collar into the second near both ends.

## Main results

* `PlanarDomain.exists_annulusProfile`: existence of such a profile for an inner radius
  `0 < ρ₀ ≤ 1 / 6` and the outer radius `1`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace PlanarDomain

open BordismB

/-- The derivative of the inverse collar profile `s ↦ s / (1 - 2 s)`. -/
theorem hasDerivAt_collarProfileInv {s : ℝ} (hs : s < 1 / 2) :
    HasDerivAt collarProfileInv (1 / (1 - 2 * s) ^ 2) s := by
  have hne : (1 : ℝ) - 2 * s ≠ 0 := by linarith
  have h0 : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
  have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-(2 * 1)) s :=
    HasDerivAt.const_sub 1 (HasDerivAt.const_mul 2 h0)
  have h2 : HasDerivAt collarProfileInv
      ((1 * (1 - 2 * s) - s * (-(2 * 1))) / (1 - 2 * s) ^ 2) s := HasDerivAt.div h0 h1 hne
  convert h2 using 1
  ring

/-- The inner germ of the radial profile of an annulus: `u ↦ ρ₀ κ(u / (1 - 2 u))`. -/
theorem hasDerivAt_innerGerm (ρ₀ : ℝ) {u : ℝ} (hu : u < 1 / 2) :
    HasDerivAt (fun u => ρ₀ * kappa (collarProfileInv u))
      (ρ₀ * (1 / (1 + collarProfileInv u ^ 2) / Real.pi * (1 / (1 - 2 * u) ^ 2))) u :=
  (HasDerivAt.comp (h₂ := kappa) (h := collarProfileInv) u
    (hasDerivAt_kappa (collarProfileInv u)) (hasDerivAt_collarProfileInv hu)).const_mul ρ₀

/-- The outer germ of the radial profile of an annulus: `u ↦ κ(-(1 - u) / (2 u - 1))`. -/
theorem hasDerivAt_outerGerm {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt (fun u => kappa (-collarProfileInv (1 - u)))
      (1 / (1 + (-collarProfileInv (1 - u)) ^ 2) / Real.pi *
        (-(1 / (1 - 2 * (1 - u)) ^ 2 * -1))) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have h2 : HasDerivAt (fun u : ℝ => collarProfileInv (1 - u))
      (1 / (1 - 2 * (1 - u)) ^ 2 * -1) u :=
    (hasDerivAt_collarProfileInv (s := 1 - u) (by linarith)).comp u h1
  have h3 : HasDerivAt (fun u : ℝ => -collarProfileInv (1 - u))
      (-(1 / (1 - 2 * (1 - u)) ^ 2 * -1)) u := h2.neg
  exact HasDerivAt.comp (h₂ := kappa) (h := fun u : ℝ => -collarProfileInv (1 - u)) u
    (hasDerivAt_kappa (-collarProfileInv (1 - u))) h3

/-- **The radial profile of an annulus.**  For `0 < ρ₀ ≤ 1 / 6` there is a smooth function `ρ` on
the line with positive derivative which near `0` is `u ↦ ρ₀ κ(u / (1 - 2 u))` and near `1` is
`u ↦ κ(-(1 - u) / (2 u - 1))`.  The map `(u, w) ↦ ρ(u) w` then carries the cylinder
`[0, 1] × S¹` onto the annulus `ρ₀ ≤ ‖z‖ ≤ 1`, and the two collars of the cylinder to the polar
collars of the two boundary circles. -/
theorem exists_annulusProfile {ρ₀ : ℝ} (h0 : 0 < ρ₀) (h1 : ρ₀ ≤ 1 / 6) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ u, 0 < deriv ρ u) ∧
      (∀ u, u ≤ 1 / 4 → ρ u = ρ₀ * kappa (collarProfileInv u)) ∧
      ∀ u, 3 / 4 ≤ u → ρ u = kappa (-collarProfileInv (1 - u)) := by
  -- first join the inner germ to the affine function `u ↦ (u + 1) / 4`
  have hf₀ : ContDiffOn ℝ ∞ (fun u => ρ₀ * kappa (collarProfileInv u)) (Iio (1 / 2)) :=
    contDiffOn_const.mul (contDiff_kappa.comp_contDiffOn contDiffOn_collarProfileInv)
  have hd₀ : ∀ t ∈ Iio (1 / 2 : ℝ), 0 < deriv (fun u => ρ₀ * kappa (collarProfileInv u)) t := by
    intro t ht
    have ht' : t < 1 / 2 := ht
    rw [(hasDerivAt_innerGerm ρ₀ ht').deriv]
    have hne : (1 : ℝ) - 2 * t ≠ 0 := by linarith
    have := deriv_kappa_pos (collarProfileInv t)
    have h2 : 0 < 1 / (1 - 2 * t) ^ 2 := by positivity
    positivity
  have hg : ContDiffOn ℝ ∞ (fun u : ℝ => (u + 1) / 4) univ :=
    (contDiff_id.add contDiff_const).div_const 4 |>.contDiffOn
  have hdg : ∀ t ∈ (univ : Set ℝ), 0 < deriv (fun u : ℝ => (u + 1) / 4) t := by
    intro t _
    have : HasDerivAt (fun u : ℝ => (u + 1) / 4) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).add_const 1).div_const 4
    rw [this.deriv]
    norm_num
  obtain ⟨φ₁, hφ₁, hφ₁d, hφ₁l, hφ₁r⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := 1 / 4) (b := 3 / 8) (by norm_num)
      isOpen_Iio isOpen_univ (fun t ht => lt_of_le_of_lt (show t ≤ 3 / 8 from ht) (by norm_num))
      (fun t _ => mem_univ t) hf₀ hg hd₀ hdg (by
        intro t ht
        have hk := kappa_lt (collarProfileInv t)
        have hk0 := kappa_pos (collarProfileInv t)
        have h3 : ρ₀ * kappa (collarProfileInv t) ≤ 1 / 6 * (3 / 2) :=
          mul_le_mul h1 hk.le hk0.le (by norm_num)
        have := ht.1
        change ρ₀ * kappa (collarProfileInv t) ≤ (t + 1) / 4
        linarith)
  -- then join the result to the outer germ
  have hf₁ : ContDiffOn ℝ ∞ (fun u => kappa (-collarProfileInv (1 - u))) (Ioi (1 / 2)) := by
    have h2 : ContDiffOn ℝ ∞ (fun u : ℝ => collarProfileInv (1 - u)) (Ioi (1 / 2)) :=
      contDiffOn_collarProfileInv.comp (contDiff_const.sub contDiff_id).contDiffOn
        (fun u hu => by
          have : (1 / 2 : ℝ) < u := hu
          change 1 - u < 1 / 2
          linarith)
    exact contDiff_kappa.comp_contDiffOn h2.neg
  have hd₁ : ∀ t ∈ Ioi (1 / 2 : ℝ), 0 < deriv (fun u => kappa (-collarProfileInv (1 - u))) t := by
    intro t ht
    have ht' : 1 / 2 < t := ht
    rw [(hasDerivAt_outerGerm ht').deriv]
    have hne : (1 : ℝ) - 2 * (1 - t) ≠ 0 := by linarith
    have := deriv_kappa_pos (-collarProfileInv (1 - t))
    have h2 : 0 < 1 / (1 - 2 * (1 - t)) ^ 2 := by positivity
    have h3 : -(1 / (1 - 2 * (1 - t)) ^ 2 * -1) = 1 / (1 - 2 * (1 - t)) ^ 2 := by ring
    rw [h3]
    positivity
  obtain ⟨ρ, hρ, hρd, hρl, hρr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := 5 / 8) (b := 3 / 4) (by norm_num)
      isOpen_univ isOpen_Ioi (fun t _ => mem_univ t)
      (fun t ht => lt_of_lt_of_le (by norm_num) (show 5 / 8 ≤ t from ht)) hφ₁.contDiffOn hf₁
      (fun t _ => hφ₁d t) hd₁ (by
        intro t ht
        rw [hφ₁r t (by linarith [ht.1])]
        have hk := half_lt_kappa (-collarProfileInv (1 - t))
        have := ht.2
        linarith)
  refine ⟨ρ, hρ, hρd, fun u hu => ?_, hρr⟩
  rw [hρl u (by linarith), hφ₁l u hu]

end PlanarDomain
