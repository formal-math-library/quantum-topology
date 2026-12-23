/-
The velocities of the curves of a changing crossing at their double points.
-/
import Canon.Lemmas.Skein.FramedSkein.CrossingMeet

/-!
# Velocities at the middle stage of a changing crossing

At the middle stage `v = 1/2` of the change of a crossing of a family of bands of `ℝ³`
(`Skein.CrossingJump.push`) the two strands lie in the plane of the crossing.  This file computes,
in a window, the velocity of a curve of the family along the band and its velocity in the stage,
in terms of the partial derivatives of the chart.

## Main results

* `Skein.CrossingJump.IsCrossing.hasDerivAt_push_over`, `hasDerivAt_push_under`: the velocity
  along the band in the window of the upper and of the lower band.
* `Skein.CrossingJump.IsCrossing.hasDerivAt_push_over_stage`, `hasDerivAt_push_under_stage`: the
  velocity in the stage.
-/

open Set

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

namespace CrossingJump

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

open StripSurgery (coord)

open KauffmanSphere (E3)

variable {φ : E3 → E3} {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

namespace IsCrossing

/-- The velocity along the band, at the middle stage, of a curve in the window of the upper
band. -/
theorem hasDerivAt_push_over (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {τ : ℝ}
    (hτ : |τ| ≤ 1) {s₀ : ℝ} (hs : |coord t₁ c₁ s₀| < 3) :
    HasDerivAt (fun s => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ τ (0 + 1 / 2) s)
      (c₁⁻¹ • fderiv ℝ (cubeMap φ) (coord t₁ c₁ s₀, e₁ * τ / 4, 0) (1, 0, 0)) s₀ := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.ball.contDiff).differentiable (by simp)
  have hev : (fun s => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ τ (0 + 1 / 2) s) =ᶠ[𝓝 s₀]
      fun s => cubeMap φ ((s - t₁ - round (s₀ - t₁)) / c₁, e₁ * τ / 4, 0) := by
    have hev1 : ∀ᶠ s in 𝓝 s₀, |coord t₁ c₁ s| < 3 :=
      (StripSurgery.continuous_abs_coord t₁).continuousAt.eventually (gt_mem_nhds hs)
    filter_upwards [hev1, KauffmanSphere.eventually_coord_eq h.c₁_ne h.abs_c₁_lt hs.le]
      with s h1 h2
    rw [h.push_over _ h1.le hτ, h2]
    norm_num [ovPt]
  have hA : HasDerivAt (fun s : ℝ => (s - t₁ - round (s₀ - t₁)) / c₁) c₁⁻¹ s₀ := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id s₀).sub_const t₁).sub_const (round (s₀ - t₁) : ℝ)).div_const c₁
  have hP := hA.prodMk ((hasDerivAt_const s₀ (e₁ * τ / 4)).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
  have hpt : (coord t₁ c₁ s₀, e₁ * τ / 4, (0 : ℝ)) =
      ((s₀ - t₁ - round (s₀ - t₁)) / c₁, e₁ * τ / 4, 0) := rfl
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq s₀ (hΦ _).hasFDerivAt hP hpt
  have hval : (c₁⁻¹, (0 : ℝ), (0 : ℝ)) = c₁⁻¹ • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by simp
  rw [hval, map_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

/-- The velocity along the band, at the middle stage, of a curve in the window of the lower
band. -/
theorem hasDerivAt_push_under (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {τ : ℝ}
    (hτ : |τ| ≤ 1) {s₀ : ℝ} (hs : |coord t₂ c₂ s₀| < 3) :
    HasDerivAt (fun s => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ τ (0 + 1 / 2) s)
      (c₂⁻¹ • fderiv ℝ (cubeMap φ) (e₂ * τ / 4, coord t₂ c₂ s₀, 0) (0, 1, 0)) s₀ := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.ball.contDiff).differentiable (by simp)
  have hev : (fun s => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ τ (0 + 1 / 2) s) =ᶠ[𝓝 s₀]
      fun s => cubeMap φ (e₂ * τ / 4, (s - t₂ - round (s₀ - t₂)) / c₂, 0) := by
    have hev1 : ∀ᶠ s in 𝓝 s₀, |coord t₂ c₂ s| < 3 :=
      (StripSurgery.continuous_abs_coord t₂).continuousAt.eventually (gt_mem_nhds hs)
    filter_upwards [hev1, KauffmanSphere.eventually_coord_eq h.c₂_ne h.abs_c₂_lt hs.le]
      with s h1 h2
    rw [h.push_under _ h1.le hτ, h2]
    norm_num [unPt]
  have hA : HasDerivAt (fun s : ℝ => (s - t₂ - round (s₀ - t₂)) / c₂) c₂⁻¹ s₀ := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id s₀).sub_const t₂).sub_const (round (s₀ - t₂) : ℝ)).div_const c₂
  have hP := (hasDerivAt_const s₀ (e₂ * τ / 4)).prodMk (hA.prodMk (hasDerivAt_const s₀ (0 : ℝ)))
  have hpt : (e₂ * τ / 4, coord t₂ c₂ s₀, (0 : ℝ)) =
      (e₂ * τ / 4, (s₀ - t₂ - round (s₀ - t₂)) / c₂, 0) := rfl
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq s₀ (hΦ _).hasFDerivAt hP hpt
  have hval : ((0 : ℝ), c₂⁻¹, (0 : ℝ)) = c₂⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
  rw [hval, map_smul] at hcomp
  exact hcomp.congr_of_eventuallyEq hev

/-- The velocity in the stage, at the middle stage, of a point in the window of the upper
band: the point moves down. -/
theorem hasDerivAt_push_over_stage (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {τ : ℝ}
    (hτ : |τ| ≤ 1) {s₀ : ℝ} (hs : |coord t₁ c₁ s₀| ≤ 3) :
    HasDerivAt (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ τ (u + 1 / 2) s₀)
      ((-2 * hill (coord t₁ c₁ s₀)) •
        fderiv ℝ (cubeMap φ) (coord t₁ c₁ s₀, e₁ * τ / 4, 0) (0, 0, 1)) 0 := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.ball.contDiff).differentiable (by simp)
  have hfun : (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₁ τ (u + 1 / 2) s₀) =
      (cubeMap φ) ∘ fun u : ℝ => (coord t₁ c₁ s₀, e₁ * τ / 4,
        (1 - 2 * (u + 1 / 2)) * hill (coord t₁ c₁ s₀)) :=
    funext fun u => h.push_over _ hs hτ
  have hv : HasDerivAt (fun u : ℝ => (1 - 2 * (u + 1 / 2)) * hill (coord t₁ c₁ s₀))
      (-2 * hill (coord t₁ c₁ s₀)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).add_const (1 / 2)).const_mul 2).const_sub 1).mul_const
      (hill (coord t₁ c₁ s₀))
    simpa using this
  have hP := (hasDerivAt_const (0 : ℝ) (coord t₁ c₁ s₀)).prodMk
    ((hasDerivAt_const (0 : ℝ) (e₁ * τ / 4)).prodMk hv)
  have hpt : (coord t₁ c₁ s₀, e₁ * τ / 4, (0 : ℝ)) =
      (coord t₁ c₁ s₀, e₁ * τ / 4, (1 - 2 * (0 + 1 / 2)) * hill (coord t₁ c₁ s₀)) := by
    norm_num
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ _).hasFDerivAt hP hpt
  have hval : ((0 : ℝ), (0 : ℝ), -2 * hill (coord t₁ c₁ s₀)) =
      (-2 * hill (coord t₁ c₁ s₀)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  rw [hval, map_smul] at hcomp
  rw [hfun]
  exact hcomp

/-- The velocity in the stage, at the middle stage, of a point in the window of the lower
band: the point moves up. -/
theorem hasDerivAt_push_under_stage (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {τ : ℝ}
    (hτ : |τ| ≤ 1) {s₀ : ℝ} (hs : |coord t₂ c₂ s₀| ≤ 3) :
    HasDerivAt (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ τ (u + 1 / 2) s₀)
      ((2 * hill (coord t₂ c₂ s₀)) •
        fderiv ℝ (cubeMap φ) (e₂ * τ / 4, coord t₂ c₂ s₀, 0) (0, 0, 1)) 0 := by
  have hΦ : Differentiable ℝ (cubeMap φ) :=
    (contDiff_cubeMap h.ball.contDiff).differentiable (by simp)
  have hfun : (fun u => push φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ i₂ τ (u + 1 / 2) s₀) =
      (cubeMap φ) ∘ fun u : ℝ => (e₂ * τ / 4, coord t₂ c₂ s₀,
        -((1 - 2 * (u + 1 / 2)) * hill (coord t₂ c₂ s₀))) :=
    funext fun u => h.push_under _ hs hτ
  have hv : HasDerivAt (fun u : ℝ => -((1 - 2 * (u + 1 / 2)) * hill (coord t₂ c₂ s₀)))
      (2 * hill (coord t₂ c₂ s₀)) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).add_const (1 / 2)).const_mul 2).sub_const 1).mul_const
      (hill (coord t₂ c₂ s₀))
    have h2 : (fun u : ℝ => -((1 - 2 * (u + 1 / 2)) * hill (coord t₂ c₂ s₀))) =
        fun u => (2 * (u + 1 / 2) - 1) * hill (coord t₂ c₂ s₀) := by
      funext u
      ring
    rw [h2]
    simpa using h1
  have hP := (hasDerivAt_const (0 : ℝ) (e₂ * τ / 4)).prodMk
    ((hasDerivAt_const (0 : ℝ) (coord t₂ c₂ s₀)).prodMk hv)
  have hpt : (e₂ * τ / 4, coord t₂ c₂ s₀, (0 : ℝ)) =
      (e₂ * τ / 4, coord t₂ c₂ s₀, -((1 - 2 * (0 + 1 / 2)) * hill (coord t₂ c₂ s₀))) := by
    norm_num
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hΦ _).hasFDerivAt hP hpt
  have hval : ((0 : ℝ), (0 : ℝ), 2 * hill (coord t₂ c₂ s₀)) =
      (2 * hill (coord t₂ c₂ s₀)) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by simp
  rw [hval, map_smul] at hcomp
  rw [hfun]
  exact hcomp

end IsCrossing

end CrossingJump

end Skein
