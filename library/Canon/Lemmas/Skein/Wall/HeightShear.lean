/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightChange
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallDisc
import Canon.Lemmas.Skein.Wall.WallFinite
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Vertical shears in a window of heights

A smooth function `a` on the surface which vanishes on the boundary and is small against `L`
gives a change of heights which shifts the heights within `L / 2` of a height `h` by `a x` and
keeps the heights at distance at least `L` from `h`
(`Skein.KRel.exists_isFibreHeightChange_shear`).  The change of heights is the `N`-th iterate of
the step `z ↦ z + (a x / N) χ(z)` for a cut-off `χ` (`Skein.KRel.shearIter`): for large `N` every
step has positive derivative.

Functions on the surface come from the plane of a wall chart: a smooth function of the plane with
compact support, read in the base chart and extended by zero, is smooth on the surface and
vanishes on the boundary (`Skein.KRel.IsWallChart.contMDiff_extend`).
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### The iterated step -/

/-- The `k`-th iterate of the step `z ↦ z + (α / N) χ(z)`, as a function of `α` and `z`. -/
def shearIter (χ : ℝ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, z => z
  | k + 1, α, z => shearIter χ N k α z + α / N * χ (shearIter χ N k α z)

@[simp]
theorem shearIter_zero (χ : ℝ → ℝ) (N : ℕ) (α z : ℝ) : shearIter χ N 0 α z = z :=
  rfl

theorem shearIter_succ (χ : ℝ → ℝ) (N k : ℕ) (α z : ℝ) :
    shearIter χ N (k + 1) α z = shearIter χ N k α z + α / N * χ (shearIter χ N k α z) :=
  rfl

/-- The iterates of the step are smooth functions of the parameter and the height. -/
theorem contDiff_shearIter {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (N k : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shearIter χ N k p.1 p.2 := by
  induction k with
  | zero => exact contDiff_snd
  | succ k ih =>
    simp only [shearIter_succ]
    exact ih.add ((contDiff_fst.div_const _).mul (hχ.comp ih))

/-- The iterates of the step with the parameter `0` do not change the heights. -/
theorem shearIter_zero_left (χ : ℝ → ℝ) (N k : ℕ) (z : ℝ) : shearIter χ N k 0 z = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shearIter_succ, ih, zero_div, zero_mul, add_zero]

/-- The iterates of the step do not change a height at which the cut-off vanishes. -/
theorem shearIter_of_eq_zero {χ : ℝ → ℝ} (N k : ℕ) (α : ℝ) {z : ℝ} (hz : χ z = 0) :
    shearIter χ N k α z = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shearIter_succ, ih, hz, mul_zero, add_zero]

/-- While the heights stay where the cut-off is `1`, the `k`-th iterate of the step is the shift
by `k α / N`. -/
theorem shearIter_of_eq_one {χ : ℝ → ℝ} {N : ℕ} {α h r : ℝ} (hr : ∀ y, |y - h| ≤ r → χ y = 1)
    {z : ℝ} {k : ℕ} (hk : k ≤ N) (hz : |z - h| + |α| ≤ r) :
    shearIter χ N k α z = z + k * (α / N) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_succ_le hk)
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.lt_of_lt_of_le (Nat.succ_pos k) hk)
    rw [shearIter_succ, ih (Nat.le_of_succ_le hk)]
    have h1 : |(k : ℝ) * (α / N)| ≤ |α| := by
      rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hN,
        ← mul_div_assoc, div_le_iff₀ hN]
      nlinarith [abs_nonneg α]
    have h2 : |z + k * (α / N) - h| ≤ r := by
      have := abs_add_le (z - h) ((k : ℝ) * (α / N))
      rw [show z + k * (α / N) - h = z - h + k * (α / N) by ring]
      linarith
    rw [hr _ h2]
    push_cast
    ring

/-- If the steps are small against the derivative of the cut-off, the iterates of the step have
positive derivative in the height. -/
theorem deriv_shearIter_pos {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {M : ℝ}
    (hM : ∀ z, |deriv χ z| ≤ M) {N : ℕ} {α : ℝ} (hα : |α| * M < N) (k : ℕ) (z : ℝ) :
    0 < deriv (shearIter χ N k α) z := by
  have hN : (0 : ℝ) < N := lt_of_le_of_lt (mul_nonneg (abs_nonneg α)
    ((abs_nonneg _).trans (hM 0))) hα
  have hd : ∀ k, Differentiable ℝ (shearIter χ N k α) := fun k =>
    ((contDiff_shearIter hχ N k).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  induction k generalizing z with
  | zero =>
    have : shearIter χ N 0 α = id := rfl
    rw [this, deriv_id]
    exact one_pos
  | succ k ih =>
    have hfun : shearIter χ N (k + 1) α =
        fun z => shearIter χ N k α z + α / N * χ (shearIter χ N k α z) := rfl
    have hc : HasDerivAt (fun z => χ (shearIter χ N k α z))
        (deriv χ (shearIter χ N k α z) * deriv (shearIter χ N k α) z) z :=
      (hχd _).hasDerivAt.comp z (hd k z).hasDerivAt
    have hsum : HasDerivAt (fun z => shearIter χ N k α z + α / N * χ (shearIter χ N k α z))
        (deriv (shearIter χ N k α) z +
          α / N * (deriv χ (shearIter χ N k α z) * deriv (shearIter χ N k α) z)) z :=
      (hd k z).hasDerivAt.add (hc.const_mul (α / N))
    rw [hfun, hsum.deriv]
    have h1 : |α / N * deriv χ (shearIter χ N k α z)| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hN, div_mul_eq_mul_div, div_lt_one hN]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM _) (abs_nonneg α)) hα
    have h2 := (abs_lt.1 h1).1
    have h3 := ih z
    have h4 : deriv (shearIter χ N k α) z +
        α / N * (deriv χ (shearIter χ N k α z) * deriv (shearIter χ N k α) z) =
        deriv (shearIter χ N k α) z * (1 + α / N * deriv χ (shearIter χ N k α z)) := by
      ring
    rw [h4]
    exact mul_pos h3 (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### The shear -/

/-- **The shear.**  For a smooth function `a` on the surface which vanishes on the boundary and
is bounded by a quarter of `L`, there is a change of heights which is the shift `z ↦ z + a x` on
the heights within `L / 2` of `h`, and does not change the heights at distance at least `L` from
`h`, nor the heights over the points where `a` vanishes. -/
theorem exists_isFibreHeightChange_shear {a : S → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hbd : ∀ x ∈ I.boundary S, a x = 0) (h : ℝ) {L : ℝ} (hL : 0 < L) (hM : ∀ x, 4 * |a x| ≤ L) :
    ∃ Φ : S → ℝ → ℝ, IsFibreHeightChange I Φ ∧
      (∀ x z, |z - h| ≤ L / 2 → Φ x z = z + a x) ∧ (∀ x z, L ≤ |z - h| → Φ x z = z) ∧
      ∀ x z, a x = 0 → Φ x z = z := by
  let χ : ContDiffBump h := ⟨3 * L / 4, L, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hone : ∀ y, |y - h| ≤ 3 * L / 4 → χ y = 1 := fun y hy =>
    χ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hy)
  have hzero : ∀ y, L ≤ |y - h| → χ y = 0 := fun y hy =>
    χ.zero_of_le_dist (by rw [Real.dist_eq]; exact hy)
  obtain ⟨M, hMb⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hMb' : ∀ z, |deriv χ z| ≤ M := fun z => by simpa using hMb z
  obtain ⟨N, hN⟩ := exists_nat_gt (L / 4 * M)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMb' 0)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have ha4 : ∀ x, |a x| ≤ L / 4 := fun x => by linarith [hM x]
  have hsmall : ∀ x, |a x| * M < N := fun x =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (ha4 x) hM0) hN
  refine ⟨fun x z => shearIter χ N N (a x) z, ⟨?_, fun x z => ?_, fun x hx z => ?_⟩,
    fun x z hz => ?_, fun x z hz => ?_, fun x z hx => ?_⟩
  · have h1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : S × ℝ => (a q.1, q.2) :=
      (ha.comp contMDiff_fst).prodMk_space contMDiff_snd
    exact (contDiff_shearIter hχ N N).contMDiff.comp h1
  · exact deriv_shearIter_pos hχ hMb' (hsmall x) N z
  · show shearIter χ N N (a x) z = z
    rw [hbd x hx]
    exact shearIter_zero_left χ N N z
  · show shearIter χ N N (a x) z = z + a x
    rw [shearIter_of_eq_one (r := 3 * L / 4) hone le_rfl (by linarith [ha4 x]),
      mul_div_cancel₀ _ hN0.ne']
  · exact shearIter_of_eq_zero N N (a x) (hzero z hz)
  · show shearIter χ N N (a x) z = z
    rw [hx]
    exact shearIter_zero_left χ N N z

/-! ### Functions from a wall chart -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The base chart of a wall chart is smooth on its domain. -/
theorem IsWallChart.contMDiffOn_chart {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) :
    ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source := by
  intro x hx
  have hr : ((x, (0 : ℝ)) : S × ℝ) ∈ range ψ := hψ.mem_range_iff.2 hx
  have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : S => Fibred.fibreInv ψ (z, (0 : ℝ))) x :=
    ContMDiffAt.comp (g := Fibred.fibreInv ψ) x (hψ.isFibreChart.contMDiffAt_fibreInv hr)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : S => Reidemeister.shadowL (Fibred.fibreInv ψ (z, (0 : ℝ)))) x :=
    (Reidemeister.shadowL.contMDiff.contMDiffAt).comp x h1
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact hψ.isFibreChart.chart_proj_fibreInv (x := (z, 0)) (hψ.mem_range_iff.2 hz)

/-- **Functions from a chart.**  A smooth function of the plane with compact support, read in
the base chart of a wall chart and extended by zero, is a smooth function on the surface; it
vanishes on the boundary. -/
theorem IsWallChart.contMDiff_extend [T2Space S] {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => (e.source).indicator (fun y => g (e y)) x) ∧
      ∀ x ∈ I.boundary S, (e.source).indicator (fun y => g (e y)) x = 0 := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · by_cases hxs : x ∈ e.source
    · have h1 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => g (e y)) x :=
        hg.contMDiff.contMDiffAt.comp x (hψ.contMDiffOn_chart.contMDiffAt
          (e.open_source.mem_nhds hxs))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      exact indicator_of_mem hy _
    · have hK : IsCompact (e.symm '' tsupport g) :=
        hc.isCompact.image hψ.isFibreChart.continuous_symm
      have hxK : x ∉ e.symm '' tsupport g := by
        rintro ⟨q, -, rfl⟩
        exact hxs (hψ.symm_mem_source q)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hys : y ∈ e.source
      · rw [indicator_of_mem hys]
        by_contra h0
        exact hy ⟨e y, subset_tsupport g h0, e.left_inv hys⟩
      · exact indicator_of_notMem hys _
  · refine indicator_of_notMem (fun hxs => ?_) _
    exact (ModelWithCorners.disjoint_interior_boundary (I := I) (M := S)).le_bot
      ⟨hψ.isInteriorPoint hxs, hx⟩

end Skein.KRel
