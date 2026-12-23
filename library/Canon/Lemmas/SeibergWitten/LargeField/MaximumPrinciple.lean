/-
The maximum principle for bounded functions on the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Laplacian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Weitzenbock

/-!
# The maximum principle on a cylinder

A smooth function on `ℝ × Y`, with `Y` closed, that is bounded above comes close to its supremum at
points where its Laplacian is almost not positive.  So it is not positive if its Laplacian is
bounded below by a positive constant where the function is positive.  The same holds for the
Laplacian of the metric in which the frame is orthonormal, which has terms of first order.

## Main definition

* `SeibergWitten.LargeField.metricLaplacian he h`: the Laplacian of the metric.

## Main results

* `SeibergWitten.LargeField.exists_pathLaplacian_le`: the points.
* `SeibergWitten.LargeField.nonpos_of_le_pathLaplacian`,
  `SeibergWitten.LargeField.nonpos_of_le_metricLaplacian`: the maximum principle.
* `SeibergWitten.LargeField.nonpos_of_pathLaplacian_pos`: the maximum principle on a compact set.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g h : ℝ → Y → ℝ}

include he in
/-- **The second derivative test.** -/
theorem pathLaplacian_nonpos (hg : IsSmoothFunctionFamily g) {t : ℝ} {y : Y}
    (hm : ∀ᶠ p in 𝓝 (t, y), g p.1 p.2 ≤ g t y) :
    pathLaplacian e g t y ≤ 0 ∧ ∀ i, frameDeriv e i (g t) y = 0 := by
  have h (i : Fin 3) := frameDeriv_frameDeriv_nonpos
    (contMDiff_totalSpace_of_isLocalFrameOn he i y) (hg.contMDiff t y)
    ((Continuous.prodMk_right t).continuousAt.eventually hm)
  refine ⟨Finset.sum_nonpos fun i _ => ?_, fun i => (h i).1⟩
  cases i with
  | none =>
    have h1 : IsLocalMax (fun s => g s y) t := (Continuous.prodMk_left y).continuousAt.eventually hm
    exact (h1.eq_zero_and_nonpos_of_hasDerivAt
      (Eventually.of_forall fun s => (hg.differentiableAt y s).hasDerivAt)
      (hg.deriv.differentiableAt y t).hasDerivAt).2
  | some i => exact (h i).2

include he in
/-- The Laplacian of a difference. -/
theorem pathLaplacian_sub (hg : IsSmoothFunctionFamily g) (hh : IsSmoothFunctionFamily h) (t : ℝ)
    (y : Y) : pathLaplacian e (fun t y => g t y - h t y) t y =
      pathLaplacian e g t y - pathLaplacian e h t y := by
  simp only [pathLaplacian, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pathDeriv_sub hg hh, pathDeriv_sub (hg.pathDeriv he i) (hh.pathDeriv he i)]

include he in
/-- The Laplacian of a sum. -/
theorem pathLaplacian_add (hg : IsSmoothFunctionFamily g) (hh : IsSmoothFunctionFamily h) (t : ℝ)
    (y : Y) : pathLaplacian e (fun t y => g t y + h t y) t y =
      pathLaplacian e g t y + pathLaplacian e h t y := by
  have h1 := pathLaplacian_sub he (hg.add hh) hh t y
  simp only [add_sub_cancel_right] at h1
  linarith

include he in
/-- The Laplacian of a real multiple. -/
theorem pathLaplacian_const_mul (hh : IsSmoothFunctionFamily h) (c t : ℝ) (y : Y) :
    pathLaplacian e (fun t y => c * h t y) t y = c * pathLaplacian e h t y := by
  simp only [pathLaplacian, Finset.mul_sum, pathDeriv_const_mul c hh]
  exact Finset.sum_congr rfl fun i _ => by rw [pathDeriv_const_mul c (hh.pathDeriv he i)]

include he in
/-- The chain rule for the Laplacian. -/
theorem pathLaplacian_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hh : IsSmoothFunctionFamily h) (t : ℝ)
    (y : Y) : pathLaplacian e (fun t y => φ (h t y)) t y =
      deriv φ (h t y) * pathLaplacian e h t y +
        deriv (deriv φ) (h t y) * ∑ i, pathDeriv e i h t y ^ 2 := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := hφ.iterate_deriv 1
  simp only [pathLaplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := congrFun (congrFun (pathDeriv_smul (e := e) (f := fun t y => deriv φ (h t y))
    (hφ'.contMDiff.comp hh) (hh.pathDeriv he i) i) t) y
  rw [pathDeriv_comp hφ hh]
  refine h1.trans ?_
  have h2 := congrFun (congrFun (pathDeriv_comp (e := e) hφ' hh i) t) y
  simp only [smul_eq_mul, h2]
  ring

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The Laplacian of a function of the time. -/
theorem pathLaplacian_time (φ : ℝ → ℝ) (t : ℝ) (y : Y) :
    pathLaplacian e (fun t _ => φ t) t y = deriv (deriv φ) t := by
  have h (φ : ℝ → ℝ) (i : Fin 3) :
      pathDeriv e (some i) (fun (t : ℝ) (_ : Y) => φ t) = fun _ _ => 0 :=
    funext fun t => funext fun y => frameDeriv_fun_const e i (φ t) y
  rw [pathLaplacian, Fintype.sum_option]
  simp only [h]
  simp [pathDeriv]

include he in
/-- The Laplacian of a finite sum. -/
theorem pathLaplacian_sum {ι : Type*} (s : Finset ι) {h : ι → ℝ → Y → ℝ}
    (hh : ∀ i, IsSmoothFunctionFamily (h i)) (t : ℝ) (y : Y) :
    pathLaplacian e (fun t y => ∑ i ∈ s, h i t y) t y = ∑ i ∈ s, pathLaplacian e (h i) t y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pathLaplacian_time (e := e) (fun _ => 0) t y
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [pathLaplacian_add he (hh i) (.sum hh), ih]

include he in
/-- **The maximum principle on a compact set.** -/
theorem nonpos_of_pathLaplacian_pos (hg : IsSmoothFunctionFamily g) {A W : Set (ℝ × Y)}
    (hA : IsCompact A) (hW : IsOpen W) (hWA : W ⊆ A) (hb : ∀ p ∈ A, p ∉ W → g p.1 p.2 ≤ 0)
    (h : ∀ p ∈ W, 0 < g p.1 p.2 → 0 < pathLaplacian e g p.1 p.2) {p : ℝ × Y} (hp : p ∈ A) :
    g p.1 p.2 ≤ 0 := by
  obtain ⟨q, hq, hm⟩ := hA.exists_isMaxOn ⟨p, hp⟩ hg.continuous.continuousOn
  refine (hm hp).trans (not_lt.1 fun h0 => ?_)
  have hqW : q ∈ W := by_contra fun h1 => h0.not_ge (hb q hq h1)
  exact (h q hqW h0).not_ge (pathLaplacian_nonpos he hg (Filter.eventually_of_mem (hW.mem_nhds hqW)
    fun x hx => hm (hWA hx))).1

/-- The Laplacian of a path of functions for the metric in which the frame is orthonormal. -/
def metricLaplacian (h : ℝ → Y → ℝ) (t : ℝ) (y : Y) : ℝ :=
  pathLaplacian e h t y + ∑ j, frameDivergence he j y * frameDeriv e j (h t) y

theorem metricLaplacian_sub (hg : IsSmoothFunctionFamily g) (hh : IsSmoothFunctionFamily h) (t : ℝ)
    (y : Y) : metricLaplacian he (fun t y => g t y - h t y) t y =
      metricLaplacian he g t y - metricLaplacian he h t y := by
  have h1 (j : Fin 3) : frameDeriv e j (fun y => g t y - h t y) y =
      frameDeriv e j (g t) y - frameDeriv e j (h t) y :=
    congrFun (congrFun (pathDeriv_sub (e := e) hg hh (some j)) t) y
  simp only [metricLaplacian, pathLaplacian_sub he hg hh, h1, mul_sub, Finset.sum_sub_distrib]
  ring

theorem metricLaplacian_const_mul (hh : IsSmoothFunctionFamily h) (c t : ℝ) (y : Y) :
    metricLaplacian he (fun t y => c * h t y) t y = c * metricLaplacian he h t y := by
  have h1 (j : Fin 3) : frameDeriv e j (fun y => c * h t y) y = c * frameDeriv e j (h t) y :=
    congrFun (congrFun (pathDeriv_const_mul (e := e) c hh (some j)) t) y
  simp only [metricLaplacian, pathLaplacian_const_mul he hh, h1, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem metricLaplacian_add (hg : IsSmoothFunctionFamily g) (hh : IsSmoothFunctionFamily h) (t : ℝ)
    (y : Y) : metricLaplacian he (fun t y => g t y + h t y) t y =
      metricLaplacian he g t y + metricLaplacian he h t y := by
  have h1 := metricLaplacian_sub he (hg.add hh) hh t y
  simp only [add_sub_cancel_right] at h1
  linarith

/-- The Laplacian of a function of the time. -/
theorem metricLaplacian_time (φ : ℝ → ℝ) (t : ℝ) (y : Y) :
    metricLaplacian he (fun t _ => φ t) t y = deriv (deriv φ) t := by
  have h1 (j : Fin 3) : frameDeriv e j (fun _ : Y => φ t) y = 0 := frameDeriv_fun_const e j _ y
  simp [metricLaplacian, pathLaplacian_time φ, h1]

theorem metricLaplacian_const (c t : ℝ) (y : Y) : metricLaplacian he (fun _ _ => c) t y = 0 := by
  simp [metricLaplacian_time he fun _ => c]

/-- The chain rule for the Laplacian. -/
theorem metricLaplacian_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hh : IsSmoothFunctionFamily h)
    (t : ℝ) (y : Y) : metricLaplacian he (fun t y => φ (h t y)) t y =
      deriv φ (h t y) * metricLaplacian he h t y +
        deriv (deriv φ) (h t y) * ∑ i, pathDeriv e i h t y ^ 2 := by
  have h1 (j : Fin 3) : frameDeriv e j (fun y => φ (h t y)) y =
      deriv φ (h t y) * frameDeriv e j (h t) y :=
    congrFun (congrFun (pathDeriv_comp (e := e) hφ hh (some j)) t) y
  simp only [metricLaplacian, pathLaplacian_comp he hφ hh, h1, mul_add, Finset.mul_sum]
  rw [add_right_comm]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

variable [CompactSpace Y] {B : ℝ}

include he in
/-- **Points close to the supremum where the Laplacian is almost not positive.** -/
theorem exists_pathLaplacian_le (hg : IsSmoothFunctionFamily g) (hB : ∀ t y, g t y ≤ B) (t₀ : ℝ)
    (y₀ : Y) {ε : ℝ} (hε : 0 < ε) : ∃ t y, g t₀ y₀ ≤ g t y ∧ pathLaplacian e g t y ≤ ε ∧
      ∀ i, frameDeriv e i (g t) y = 0 := by
  set φ : ℝ → ℝ := fun t => ε / 2 * (t - t₀) ^ 2
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  have hφ' : IsSmoothFunctionFamily fun t (_ : Y) => φ t := hφ.contMDiff.comp contMDiff_fst
  set f : ℝ → Y → ℝ := fun t y => g t y - φ t
  have hf : IsSmoothFunctionFamily f := hg.sub hφ'
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ B - g t₀ y₀ ≤ ε / 2 * R ^ 2 := by
    refine ⟨√(2 * (B - g t₀ y₀) / ε), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (hB t₀ y₀))) hε.le)]
    field_simp
    exact le_rfl
  obtain ⟨⟨t, y⟩, -, hm⟩ := ((isCompact_Icc (a := t₀ - R) (b := t₀ + R)).prod
    (isCompact_univ (X := Y))).exists_isMaxOn ⟨(t₀, y₀), ⟨by simp [hR0], mem_univ _⟩⟩
      (hf.continuous.continuousOn (s := Icc (t₀ - R) (t₀ + R) ×ˢ univ))
  have h0 : f t₀ y₀ ≤ f t y := hm (a := (t₀, y₀)) ⟨by simp [hR0], mem_univ _⟩
  have h1 : f t₀ y₀ = g t₀ y₀ := by simp [f, φ]
  have h2 : ∀ s x, f s x ≤ f t y := fun s x => by
    by_cases hs : s ∈ Icc (t₀ - R) (t₀ + R)
    · exact hm (a := (s, x)) ⟨hs, mem_univ _⟩
    · refine le_trans ?_ h0
      have h3 : R ^ 2 ≤ (s - t₀) ^ 2 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with hs | hs <;> nlinarith
      have h4 := hB s x
      have h5 : ε / 2 * R ^ 2 ≤ φ s := mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [h1]
      change g s x - φ s ≤ _
      linarith
  obtain ⟨h3, h3'⟩ := pathLaplacian_nonpos he hf (.of_forall fun p => h2 p.1 p.2)
  refine ⟨t, y, ?_, ?_, fun i => ?_⟩
  · have h3 : 0 ≤ φ t := by positivity
    have h4 : f t y = g t y - φ t := rfl
    linarith
  · have h4 : deriv (deriv φ) t = ε := by
      have h5 : deriv φ = fun t => ε * (t - t₀) := by
        funext t
        have h6 : HasDerivAt φ (ε / 2 * (2 * (t - t₀))) t := by
          simpa using (((hasDerivAt_id t).sub_const t₀).pow 2).const_mul (ε / 2)
        rw [h6.deriv]
        ring
      rw [h5]
      simp
    rw [pathLaplacian_sub he hg hφ', pathLaplacian_time, h4] at h3
    linarith
  · have h4 : frameDeriv e i (f t) y = frameDeriv e i (g t) y - frameDeriv e i (fun _ => φ t) y :=
      congrFun (congrFun (pathDeriv_sub (e := e) hg hφ' (some i)) t) y
    rwa [h3', frameDeriv_fun_const, sub_zero, eq_comm] at h4

include he in
/-- **The maximum principle.** -/
theorem nonpos_of_le_pathLaplacian (hg : IsSmoothFunctionFamily g) (hB : ∀ t y, g t y ≤ B) {c : ℝ}
    (hc : 0 < c) (h : ∀ t y, 0 < g t y → c ≤ pathLaplacian e g t y) (t : ℝ) (y : Y) :
    g t y ≤ 0 := by
  by_contra h0
  obtain ⟨s, x, h1, h2, -⟩ := exists_pathLaplacian_le he hg hB t y (half_pos hc)
  linarith [h s x ((not_le.1 h0).trans_le h1)]

/-- **The maximum principle** for the Laplacian of the metric. -/
theorem nonpos_of_le_metricLaplacian (hg : IsSmoothFunctionFamily g) (hB : ∀ t y, g t y ≤ B) {c : ℝ}
    (hc : 0 < c) (h : ∀ t y, 0 < g t y → c ≤ metricLaplacian he g t y) (t : ℝ) (y : Y) :
    g t y ≤ 0 := by
  by_contra h0
  obtain ⟨s, x, h1, h2, h3⟩ := exists_pathLaplacian_le he hg hB t y (half_pos hc)
  have h4 := h s x ((not_le.1 h0).trans_le h1)
  simp only [metricLaplacian, h3, mul_zero, Finset.sum_const_zero, add_zero] at h4
  linarith

end SeibergWitten.LargeField
