/-
The chart of the normal form of a cup move through the wall.
-/
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.Cut.Local

/-!
# The chart of the normal form of a cup move

A cup move through a wall is drawn in a chart `ψ × f` of the thickened surface, `ψ` a wall chart
of the surface and `f` a change of heights.  Its normal form is drawn in a smaller chart: the
plane is scaled by a factor in `(0, 1]`, and the heights are changed so that the window
`[-1/4, 5/4]` is lowered by `1/2` while the interval `[-3, 3]` stays inside `(-3, 3)`.

## Main results

* `Skein.exists_cupNormHeightChange`: the change of heights.
* `Skein.preserves_smul_plane`: multiplication by a positive number preserves the standard
  orientation of the plane.
* `Skein.IsOrientedWallDisc.comp_smul`: a wall chart scaled by a factor in `(0, 1]` is a wall
  chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- **The change of heights of the normal form.**  A change of heights which lowers the window
`[-1/4, 5/4]` by `1/2` and keeps `[-3, 3]` inside `(-3, 3)`: the composite of a function which
is `h - 1/2` on the window and the identity outside `(-2, 2)` with two functions which compress
the two ends, `h ↦ h / 2 + 1` near `3` and its mirror near `-3`, and are the identity on
`[-2, 2]`. -/
theorem exists_cupNormHeightChange :
    ∃ g : ℝ → ℝ, IsHeightChange g ∧ (∀ h ∈ Icc (-(1 / 4) : ℝ) (5 / 4), g h = h - 1 / 2) ∧
      ∀ h ∈ Icc (-3 : ℝ) 3, g h ∈ Ioo (-3 : ℝ) 3 := by
  -- the window is lowered
  obtain ⟨σ, hσ, hσd, hσw, c₁, d₁, hc₁, hd₁, hσl, hσr⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (φ := fun x : ℝ => x - 1 / 2) (a := -(1 / 4))
      (b := 5 / 4) (c := -2) (d := 2) (contDiff_id.sub contDiff_const)
      (fun x _ => by
        rw [deriv_sub_const, deriv_id'']
        exact one_pos)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the upper end is compressed
  obtain ⟨τ, hτ, hτd, hτw, c₂, d₂, hc₂, hd₂, hτl, hτr⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (φ := fun x : ℝ => x / 2 + 1) (a := 5 / 2)
      (b := 7 / 2) (c := 2) (d := 4) ((contDiff_id.div_const 2).add contDiff_const)
      (fun x _ => by
        rw [deriv_add_const, deriv_div_const, deriv_id'']
        norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hσm : Monotone σ := (strictMono_of_deriv_pos hσd).monotone
  have hτm : Monotone τ := (strictMono_of_deriv_pos hτd).monotone
  -- the lower end is compressed by the mirror of `τ`
  have hτ'c : ContDiff ℝ ∞ fun x => -τ (-x) := (hτ.comp contDiff_neg).neg
  have hτ'd : ∀ x, 0 < deriv (fun x => -τ (-x)) x := fun x => by
    rw [SmoothReparam.deriv_neg_comp_neg (hτ.differentiable (by simp))]
    exact hτd (-x)
  have hτ'm : Monotone fun x => -τ (-x) := (strictMono_of_deriv_pos hτ'd).monotone
  refine ⟨fun x => σ (τ (-τ (-x))), ⟨hσ.comp (hτ.comp hτ'c), fun h => ?_⟩, fun h hh => ?_,
    fun h hh => ?_⟩
  · have h1 : HasDerivAt (fun x => -τ (-x)) (deriv (fun x => -τ (-x)) h) h :=
      (hτ'c.differentiable (by simp) h).hasDerivAt
    have h2 : HasDerivAt τ (deriv τ (-τ (-h))) (-τ (-h)) :=
      (hτ.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt σ (deriv σ (τ (-τ (-h)))) (τ (-τ (-h))) :=
      (hσ.differentiable (by simp) _).hasDerivAt
    have h4 : HasDerivAt (fun x => σ (τ (-τ (-x))))
        (deriv σ (τ (-τ (-h))) * (deriv τ (-τ (-h)) * deriv (fun x => -τ (-x)) h)) h :=
      h3.comp h (h2.comp h h1)
    rw [h4.deriv]
    exact mul_pos (hσd _) (mul_pos (hτd _) (hτ'd _))
  · beta_reduce
    rw [hτl (-h) (by linarith [hh.1]), neg_neg, hτl h (by linarith [hh.2]), hσw h hh]
  · have h3 : τ 3 = 5 / 2 := by
      rw [hτw 3 ⟨by norm_num, by norm_num⟩]
      norm_num
    -- the lower end goes to `-5/2`, the upper end stays
    have h1 : -(5 / 2) ≤ -τ (-h) := by
      have := hτ'm hh.1
      beta_reduce at this
      rw [neg_neg, h3] at this
      exact this
    have h2 : -τ (-h) ≤ 3 := by
      have := hτ'm hh.2
      beta_reduce at this
      rw [hτl (-3) (by linarith), neg_neg] at this
      exact this
    have h4 : -(5 / 2) ≤ τ (-τ (-h)) := by
      have := hτm h1
      rwa [hτl (-(5 / 2)) (by linarith)] at this
    have h5 : τ (-τ (-h)) ≤ 5 / 2 := (hτm h2).trans h3.le
    have h6 : -(5 / 2) ≤ σ (τ (-τ (-h))) := by
      have := hσm h4
      rwa [hσl (-(5 / 2)) (by linarith)] at this
    have h7 : σ (τ (-τ (-h))) ≤ 5 / 2 := by
      have := hσm h5
      rwa [hσr (5 / 2) (by linarith)] at this
    exact ⟨by linarith, by linarith⟩

/-- Multiplication by a positive number preserves the standard orientation of the plane. -/
theorem preserves_smul_plane {r : ℝ} (hr : 0 < r) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      fun x : EuclideanSpace ℝ (Fin 2) => r • x := by
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) r hr.ne').toContinuousLinearEquiv
  have hlin : (A.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      r • LinearMap.id := by
    ext x : 1
    rfl
  have hA : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      A := by
    rw [Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff, hlin,
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hr _
  exact hA

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- **The chart of the normal form.**  A wall chart scaled by a factor in `(0, 1]` is a wall
chart: the scaling preserves the orientation of the plane, the standard square and the line
`x₀ = 0`. -/
theorem IsOrientedWallDisc.comp_smul {o : Manifold.Orientation I S} {c : Set S}
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : IsOrientedWallDisc o c ψ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : IsOrientedWallDisc o c fun x => ψ (r • x) := by
  obtain ⟨hψs, hψo, hψi, hψw⟩ := hψ
  have hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => r • x :=
    (contDiff_id.const_smul r).contMDiff
  have hmem : ∀ x ∈ wallDisc, r • x ∈ wallDisc := fun x hx k => by
    have h1 : |(r • x) k| = r * |x k| := by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
    rw [h1]
    have h2 := hx k
    nlinarith [abs_nonneg (x k)]
  refine ⟨hψs.comp hsm, fun x => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · exact (hψo (r • x)).comp (preserves_smul_plane hr x)
      (hψs.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  · exact smul_right_injective _ hr.ne' (hψi (hmem x hx) (hmem y hy) hxy)
  · rw [hψw, PiLp.smul_apply, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hr.ne', fun h => Or.inr h⟩

end Chart

end Skein
