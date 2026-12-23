/-
Smooth radial diffeomorphisms of a real inner product space.
-/
import Canon.Lemmas.Schoenflies.Radial
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth radial diffeomorphisms

The proof of the generalized Schoenflies theorem in `Canon.Lemmas.Schoenflies` uses radial
homeomorphisms with piecewise linear profiles.  In an inner product space the same maps with
smooth profiles, linear near the centre, are diffeomorphisms.  This file provides the three
kinds that Brown's trick needs, with the same properties as their piecewise linear models.

* `Schoenflies.contDiff_radialFun`: a radial map whose profile is smooth and linear near `0` is
  smooth.
* `Schoenflies.exists_radial_diffeo`: the radial diffeomorphism with a profile which is
  `t ↦ α * t` up to `a` and `t ↦ t + β` from `b` on.
* `Schoenflies.exists_smooth_slide`: a diffeomorphism with bounded support moving a unit vector
  `u` to the origin and the origin to `-u / 2`.
* `Schoenflies.exists_smooth_contract`: a diffeomorphism fixing a ball and contracting a large
  concentric ball into the ball of twice the radius.
* `Schoenflies.exists_smooth_expand`: a diffeomorphism fixing a ball and pushing the points
  beyond a slightly larger concentric ball arbitrarily far.
-/

open Set Metric Topology
open scoped ContDiff

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial map whose profile is smooth and equal to `t ↦ α * t` up to some `a > 0` is
smooth. -/
theorem contDiff_radialFun (p : E) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) {a α : ℝ} (ha : 0 < a)
    (hlin : ∀ t, t ≤ a → μ t = α * t) : ContDiff ℝ ∞ (radialFun p μ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y - p‖ < a
  · have hev : ∀ᶠ z in 𝓝 y, radialFun p μ z = p + α • (z - p) := by
      have hopen : IsOpen {z : E | ‖z - p‖ < a} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hy] with z hz
      unfold radialFun
      rw [hlin _ (le_of_lt hz)]
      rcases eq_or_ne ‖z - p‖ 0 with h | h
      · have h0 : z - p = 0 := norm_eq_zero.1 h
        simp [h0]
      · rw [mul_div_assoc, div_self h, mul_one]
    have hsm : ContDiffAt ℝ ∞ (fun z : E => p + α • (z - p)) y :=
      contDiffAt_const.add (contDiffAt_const.smul (contDiffAt_id.sub contDiffAt_const))
    exact hsm.congr_of_eventuallyEq hev
  · have hne : y - p ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      exact hy ha
    have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z - p‖) y :=
      (contDiffAt_norm ℝ hne).comp y (contDiffAt_id.sub contDiffAt_const)
    unfold radialFun
    refine contDiffAt_const.add (ContDiffAt.smul ?_ (contDiffAt_id.sub contDiffAt_const))
    exact ((hμ.contDiffAt).comp y hn).div hn (norm_ne_zero_iff.2 hne)

/-- The radial diffeomorphism about `p` with a smooth increasing profile `φ` which is
`t ↦ α * t` up to `a` and `t ↦ t + β` from `b` on. -/
theorem exists_radial_diffeo (p : E) {a b α β : ℝ} (ha : 0 < a) (hab : a < b) (hα : 0 < α)
    (hαβ : α * a < b + β) :
    ∃ (f : E ≃ₜ E) (φ : ℝ → ℝ), StrictMono φ ∧ (∀ t, t ≤ a → φ t = α * t) ∧
      (∀ t, b ≤ t → φ t = t + β) ∧ ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∀ y, f y = radialFun p φ y) ∧ (∀ y, ‖f y - p‖ = φ ‖y - p‖) ∧
      ∀ y, ‖y - p‖ ≤ a → f y = p + α • (y - p) := by
  obtain ⟨Φ, hmono, -, h0, h1, hs0, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := a) (b := b) (α₀ := α) (β₀ := 0) (α₁ := 1) (β₁ := β) hab hα one_pos (by linarith)
  have hΦ0 : Φ 0 = 0 := by
    rw [h0 0 ha.le]
    ring
  have hΦs0 : Φ.symm 0 = 0 := by
    have h := Φ.symm_apply_apply 0
    rw [hΦ0] at h
    exact h
  have hnn : ∀ s, 0 ≤ s → 0 ≤ Φ s := fun s hs => by
    rw [← hΦ0]
    exact hmono.monotone hs
  have hnns : ∀ s, 0 ≤ s → 0 ≤ Φ.symm s := by
    intro s hs
    by_contra hlt
    rw [not_le] at hlt
    have := hmono hlt
    rw [Φ.apply_symm_apply, hΦ0] at this
    linarith
  have hlin : ∀ t, t ≤ a → Φ t = α * t := fun t ht => by
    rw [h0 t ht]
    ring
  have hlins : ∀ s, s ≤ α * a → Φ.symm s = α⁻¹ * s := fun s hs => by
    rw [hs0 s (by linarith), sub_zero, div_eq_inv_mul]
  set f : E ≃ₜ E := radialHomeo p Φ Φ.symm Φ.continuous Φ.symm.continuous hΦ0 hΦs0 hnn hnns
    (fun s _ => Φ.symm_apply_apply s) (fun s _ => Φ.apply_symm_apply s) with hf
  have hfa : ∀ y, f y = radialFun p Φ y := fun y => rfl
  refine ⟨f, Φ, hmono, hlin, fun t ht => ?_, ?_, ?_, hfa, fun y => ?_, fun y hy => ?_⟩
  · rw [h1 t ht]
    ring
  · exact contDiff_radialFun p Φ.contMDiff.contDiff ha hlin
  · exact contDiff_radialFun p Φ.symm.contMDiff.contDiff (mul_pos hα ha) hlins
  · rw [hfa]
    exact norm_radialFun_sub hΦ0 hnn y
  · rw [hfa]
    unfold radialFun
    rw [hlin _ hy]
    rcases eq_or_ne ‖y - p‖ 0 with h | h
    · have h0' : y - p = 0 := norm_eq_zero.1 h
      simp [h0']
    · rw [mul_div_assoc, div_self h, mul_one]

/-- A smooth slide: for a unit vector `u` there is a diffeomorphism of `E` which moves `u` to the
origin and the origin to `-u / 2`, and which, with its inverse, fixes every point of norm
greater than `4`. -/
theorem exists_smooth_slide {u : E} (hu : ‖u‖ = 1) :
    ∃ h : E ≃ₜ E, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm ∧ h u = 0 ∧
      h 0 = -((1 / 2 : ℝ) • u) ∧ ∀ z, 4 < ‖z‖ → h z = z ∧ h.symm z = z := by
  obtain ⟨f, φ, -, -, hφ1, hf1, hf2, hfa, -, hflin⟩ := exists_radial_diffeo (-u)
    (a := 2) (b := 3) (α := 1 / 2) (β := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 : u - -u = (2 : ℝ) • u := by
    rw [two_smul]
    abel
  refine ⟨f, hf1, hf2, ?_, ?_, fun z hz => ?_⟩
  · rw [hflin u (by rw [h2, norm_smul, hu]; norm_num), h2, smul_smul]
    norm_num
  · rw [hflin 0 (by simp [hu])]
    simp only [zero_sub, neg_neg]
    rw [show (-u : E) = (-1 : ℝ) • u by simp, ← add_smul, ← neg_smul]
    norm_num
  · have h3 : 3 ≤ ‖z - -u‖ := by
      have := norm_sub_norm_le z (-u)
      rw [norm_neg, hu] at this
      linarith
    have hz' : f z = z := by
      rw [hfa]
      refine radialFun_eq_self ?_
      rw [hφ1 _ h3, add_zero]
    refine ⟨hz', ?_⟩
    rw [← hz', Homeomorph.symm_apply_apply, hz']

/-- A smooth contraction: for `0 < r` and `0 ≤ R` there is a diffeomorphism `k` of `E` which,
with its inverse, fixes the closed ball of radius `r` about `x`, and which maps the closed ball
of radius `R` about `x` into the open ball of radius `2 * r`. -/
theorem exists_smooth_contract (x : E) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ k : E ≃ₜ E, ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ k.symm ∧
      (∀ y, ‖y - x‖ ≤ r → k y = y ∧ k.symm y = y) ∧ ∀ y, ‖y - x‖ ≤ R → ‖k y - x‖ < 2 * r := by
  obtain ⟨f, φ, -, -, hφ1, hf1, hf2, -, hfn, hflin⟩ := exists_radial_diffeo x
    (a := r) (b := 2 * r) (α := 1) (β := R + 1) hr (by linarith) one_pos (by linarith)
  have hfix : ∀ y, ‖y - x‖ ≤ r → f y = y := by
    intro y hy
    rw [hflin y hy, one_smul]
    abel
  refine ⟨f.symm, hf2, by simpa using hf1, fun y hy => ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [← hfix y hy, Homeomorph.symm_apply_apply, hfix y hy]
  · simpa using hfix y hy
  · by_contra hge
    rw [not_lt] at hge
    have h1 := hfn (f.symm y)
    rw [Homeomorph.apply_symm_apply, hφ1 _ hge] at h1
    linarith

/-- A smooth expansion: for `0 < r` and `0 < R` there is a diffeomorphism `σ` of `E` which
fixes the closed ball of radius `2 * r` about `x`, maps its exterior `K` onto itself, and moves
every point at distance at least `3 * r` from `x` to distance at least `R`. -/
theorem exists_smooth_expand (x : E) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ σ : E ≃ₜ E, ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ σ.symm ∧
      (∀ y, ‖y - x‖ ≤ 2 * r → σ y = y) ∧
      (∀ y, 2 * r ≤ ‖y - x‖ → 2 * r ≤ ‖σ y - x‖) ∧
      (∀ y, 2 * r ≤ ‖y - x‖ → 2 * r ≤ ‖σ.symm y - x‖) ∧
      ∀ y, 3 * r ≤ ‖y - x‖ → R ≤ ‖σ y - x‖ := by
  obtain ⟨f, φ, hmono, hφ0, hφ1, hf1, hf2, -, hfn, hflin⟩ := exists_radial_diffeo x
    (a := 2 * r) (b := 3 * r) (α := 1) (β := R) (by linarith) (by linarith) one_pos
    (by linarith)
  have hfix : ∀ y, ‖y - x‖ ≤ 2 * r → f y = y := by
    intro y hy
    rw [hflin y hy, one_smul]
    abel
  refine ⟨f, hf1, hf2, hfix, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hfn]
    have := hmono.monotone hy
    rw [hφ0 _ le_rfl, one_mul] at this
    exact this
  · by_contra hlt
    rw [not_le] at hlt
    have := hfix _ hlt.le
    rw [Homeomorph.apply_symm_apply] at this
    rw [← this] at hlt
    linarith
  · rw [hfn]
    have := hmono.monotone hy
    rw [hφ1 _ le_rfl] at this
    linarith

end Schoenflies
