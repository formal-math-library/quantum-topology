/-
First lemmas: the curvature of a solution on a cylinder.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureBarrier
import Canon.Lemmas.SeibergWitten.LargeField.CurvatureExcess

/-!
# The curvature of a solution on a cylinder: first lemmas

## Main results

* `SeibergWitten.LargeField.exists_abs_starCurvature_path_le_of_energy`: the bound of the curvature
  along the slices from the energy.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

omit [CompactSpace Y] [T2Space Y] in
include hn hv1 in
/-- The self-dual part of the curvature of a solution. -/
theorem abs_deriv_add_starCurvature_le {r : ℝ} (hr : 0 ≤ r) {z : ℝ → MonopoleFloer.Field Y}
    {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) (k : Fin 3) :
    |deriv (fun s => (z s).1 y k) t + MonopoleFloer.starCurvature he u (z t).1 y k| ≤
      r * (‖(z t).2 y‖ ^ 2 + 1) + ‖b y‖ := by
  have h1 := abs_le.1 (abs_spinorVector_le (hn y) ((z t).2 y) k)
  have h2 := abs_le.1 (abs_apply_le_one (hv1 y) k)
  have h3 := abs_le.1 (norm_le_pi_norm (b y) k)
  have h4 : r * (spinorVector (direction he u y) ((z t).2 y) k - v y k) ≤
      r * (‖(z t).2 y‖ ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hr
  have h5 : r * -(‖(z t).2 y‖ ^ 2 + 1) ≤
      r * (spinorVector (direction he u y) ((z t).2 y) k - v y k) :=
    mul_le_mul_of_nonneg_left (by linarith) hr
  rw [hz.deriv_form.self_of_nhds k]
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [CompactSpace Y] [T2Space Y] in
include hn hv1 in
/-- The excess is bounded by the anti-self-dual part of the curvature and by the spinor. -/
theorem curvatureExcess_le_of_abs_le {r : ℝ} (hr : 1 ≤ r) {z : ℝ → MonopoleFloer.Field Y}
    {N t : ℝ} {y : Y} (h : ∀ k, |antiSelfDual he u (fun t => (z t).1) t y k| ≤ N) :
    curvatureExcess he u v r z t y ≤ 1 + 2 * N + 4 * r * ‖(z t).2 y‖ ^ 2 := by
  have hN : 0 ≤ N := (abs_nonneg _).trans (h 0)
  have h0 (k : Fin 3) : antiSelfDual he u (fun t => (z t).1) t y k ^ 2 ≤ N ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
  have h1 : smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y ≤
      1 + 2 * N := Real.sqrt_le_iff.2 ⟨by positivity, by
    rw [← real_inner_self_eq_norm_sq, inner_imQ, Fin.sum_univ_three]
    linarith [h0 0, h0 1, h0 2, sq_nonneg N]⟩
  have h2 : √r ≤ r := (le_self_pow₀ (Real.one_le_sqrt.2 hr) two_ne_zero).trans_eq
    (Real.sq_sqrt (zero_le_one.trans hr))
  have h3 : √r * ‖alphaPath he u v z t y‖ ^ 2 ≤ r * ‖alphaPath he u v z t y‖ ^ 2 := by gcongr
  rw [curvatureExcess, norm_sq_spinor_eq hn hv1]
  have h4 : 0 ≤ r * ‖betaPath he u v z t y‖ ^ 2 := by positivity
  have h5 : 0 ≤ r * ‖alphaPath he u v z t y‖ ^ 2 := by positivity
  linarith [Real.sqrt_nonneg r]

omit [CompactSpace Y] [T2Space Y] in
include hn hv1 in
/-- The curvature along the slices is bounded by the excess and by the spinor. -/
theorem abs_starCurvature_le_of_curvatureExcess {r : ℝ} (hr : 1 ≤ r)
    {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y} (hz : IsPathAt he u v b r z t y) (k : Fin 3) :
    |MonopoleFloer.starCurvature he u (z t).1 y k| ≤
      curvatureExcess he u v r z t y + 2 * r + r * (‖(z t).2 y‖ ^ 2 + 1) + ‖b y‖ := by
  set N := smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have h1 : antiSelfDual he u (fun t => (z t).1) t y k ^ 2 ≤ N ^ 2 := by
    rw [smoothNorm_sq, ← real_inner_self_eq_norm_sq, inner_imQ]
    simp only [← sq]
    exact (Finset.single_le_sum (f := fun i => antiSelfDual he u (fun t => (z t).1) t y i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 := abs_le_of_sq_le_sq' h1 hN
  have h3 := abs_le.1 (abs_deriv_add_starCurvature_le hn hv1 (zero_le_one.trans hr) hz k)
  have h4 : √r ≤ r := (le_self_pow₀ (Real.one_le_sqrt.2 hr) two_ne_zero).trans_eq
    (Real.sq_sqrt (zero_le_one.trans hr))
  have h5 : (r + √r) * (1 - ‖alphaPath he u v z t y‖ ^ 2) ≤ (r + √r) * 1 := by
    gcongr
    exact sub_le_self _ (sq_nonneg ‖alphaPath he u v z t y‖)
  have h6 : 0 ≤ 2 * r * ‖betaPath he u v z t y‖ ^ 2 := by positivity
  have h7 : N ≤ curvatureExcess he u v r z t y + 2 * r := by
    rw [curvatureExcess]
    linarith
  rw [antiSelfDual] at h2
  have h8 : 0 ≤ r * (‖(z t).2 y‖ ^ 2 + 1) + ‖b y‖ := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [MeasurableSpace Y] [BorelSpace Y]

include hdir hn hv hv1 hb in
/-- **The excess is at most a multiple of `r`** if the path has bounded energy. -/
theorem exists_curvatureExcess_le_of_energy (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 ∂frameVolume e ≤
      E * r ^ 2) → ∀ t y, curvatureExcess he u v r z t y ≤ κ * r := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨D, hD, h⟩ := exists_le_metricLaplacian_curvatureExcess (he := he) hdir hn hv hv1 hb
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_mean_value he
  obtain ⟨K, hK, hbK⟩ := exists_norm_le_of_continuous fun _ : Unit => hb.continuous
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  set ρ := min ρ₀ (1 / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  set Q := C * (((ρ ^ 4)⁻¹ + D ^ 2) * (4 * |E| + (35 + 4 * K) * V) + ρ ^ 2 * (3 * D + 2))
  refine ⟨Q + l + D + 1, by positivity, fun r hr z B hz hB hE t y => ?_⟩
  have hQ : 0 ≤ Q := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hr2 : r ≤ r ^ 2 := le_self_pow₀ hr1 two_ne_zero
  have hws : IsSmoothFunctionFamily (curvatureExcess he u v r z) :=
    isSmoothFunctionFamily_curvatureExcess hdir hv hz.smooth
  have hg : IsSmoothFunctionFamily fun t y => r * curvatureExcess he u v r z t y := hws.const_smul r
  have hu : IsSmoothFunctionFamily fun t y =>
      smoothPositivePart (r * curvatureExcess he u v r z t y) :=
    (isSmoothFunctionFamily_sqrt_one_add_sq hg).add hg
  have hφ (t : ℝ) (y : Y) : ‖(z t).2 y‖ ^ 2 ≤ 2 := by
    have : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    linarith [hN r hr0 z B hz hB t y]
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hf : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
    continuous_finsetSum _ fun k _ => (ha.clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous.pow 2
  have hf0 (t : ℝ) (y : Y) : 0 ≤ ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hle (t : ℝ) (y : Y) : smoothPositivePart (r * curvatureExcess he u v r z t y) ≤
      4 * (∑ k, deriv (fun s => (z s).1 y k) t ^ 2) + (35 + 4 * K) * r ^ 2 := by
    set f := ∑ k, deriv (fun s => (z s).1 y k) t ^ 2
    have h1 (k : Fin 3) : |antiSelfDual he u (fun t => (z t).1) t y k| ≤ f / r + 4 * r + K := by
      have h2 := abs_le.1 (abs_deriv_add_starCurvature_le hn hv1 hr0.le (hz.isPathAt t y) k)
      have h3 := mul_le_mul_of_nonneg_left (hφ t y) hr0.le
      have h4 := hbK () y
      have h5 : deriv (fun s => (z s).1 y k) t ^ 2 / r ≤ f / r := by
        gcongr
        exact Finset.single_le_sum (f := fun k => deriv (fun s => (z s).1 y k) t ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ k)
      have h6 (x : ℝ) : 2 * x ≤ x ^ 2 / r + r := by
        rw [div_add' _ _ _ hr0.ne', le_div_iff₀ hr0]
        linarith [sq_nonneg (x - r)]
      have h7 := h6 (deriv (fun s => (z s).1 y k) t)
      have h8 := h6 (-deriv (fun s => (z s).1 y k) t)
      rw [neg_sq] at h8
      rw [antiSelfDual]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := mul_le_mul_of_nonneg_left
      (curvatureExcess_le_of_abs_le (v := v) hn hv1 hr1 h1) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (hφ t y) (by positivity : 0 ≤ r * (4 * r))
    have h4 : r * (f / r) = f := mul_div_cancel₀ _ hr0.ne'
    have h5 : K * r ≤ K * r ^ 2 := by gcongr
    have h6 := smoothPositivePart_le (x := r * curvatureExcess he u v r z t y)
      (y := 2 * f + (17 + 2 * K) * r ^ 2) (by have := hf0 t y; positivity) (by linarith)
    linarith
  have hI := integral_le_of_le_mul_add he hu.continuous hf
      (le_add_of_le_of_nonneg (sub_le_self _ hρ.le) hρ.le : t - ρ ≤ t + ρ)
    (by linarith [min_le_right ρ₀ (1 / 2)]) (by norm_num) (by positivity) (fun t _ => hle t)
    ((integral_le_add_of_subset he hf le_rfl (le_add_of_le_of_nonneg (sub_le_self _ hρ.le) hρ.le)
        (by linarith [min_le_right ρ₀ (1 / 2)])
      le_rfl (by simpa using hf0)).trans (add_le_add (hE _) le_rfl))
  have key := H _ hu (fun t y => (smoothPositivePart_pos _).le) t ((3 * D + 2) * r ^ 2) D ρ
    (by positivity) hD.le hρ (min_le_left _ _) (fun s _ x => ?_) y
  · have h1 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ C * ((ρ ^ 4)⁻¹ + D ^ 2))
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self E)
      (by positivity : 0 ≤ C * ((ρ ^ 4)⁻¹ + D ^ 2) * 4 * r ^ 2)
    have h3 := two_mul_le_smoothPositivePart (r * curvatureExcess he u v r z t y)
    have h4 : r * (2 * curvatureExcess he u v r z t y) ≤ r * (Q * r) := by
      simp only [Q]
      linarith
    have h5 := le_of_mul_le_mul_left h4 hr0
    have h6 : 0 ≤ Q * r := by positivity
    have h7 : 0 ≤ (l + D + 1) * r := by positivity
    linarith
  · have h1 := le_of_smoothPositivePart_bounds (k := 0) (w := curvatureExcess he u v r z s x)
      hD.le le_rfl hr1 (m := ‖alphaPath he u v z s x‖) ?_ (h r (by linarith) z s x
        (hz.isPathAt s x) (hφ s x)) (L' := metricLaplacian he
        (fun t y => smoothPositivePart (r * curvatureExcess he u v r z t y)) s x) ?_
    · simpa using h1
    · have h1 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 s x
      linarith [hφ s x, sq_nonneg ‖betaPath he u v z s x‖]
    · have h1 := mul_metricLaplacian_le_smoothPositivePart he hg s x
      rw [metricLaplacian_const_mul he hws] at h1
      simpa using h1

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
include hdir hn hv hv1 hb in
/-- The curvature along the slices is at most a multiple of `r` if the excess is. -/
theorem exists_abs_starCurvature_le_add : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) → ∀ t y k,
      |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ curvatureExcess he u v r z t y + κ * r := by
  obtain ⟨l, hl, hN⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨K, hK, hbK⟩ := exists_norm_le_of_continuous fun _ : Unit => hb.continuous
  refine ⟨l + K + 5, by positivity, fun r hr z B hz hB t y k => ?_⟩
  have hr0 : 0 < r := (add_pos (add_pos_of_pos_of_nonneg hl hK) (by norm_num)).trans_le hr
  have h1 : l / r ≤ 1 := (div_le_one hr0).2
      ((le_add_of_le_of_nonneg (le_add_of_nonneg_right hK) (by norm_num)).trans hr)
  have h2 := mul_le_mul_of_nonneg_left (hN r hr0 z B hz hB t y) hr0.le
  have h3 := mul_le_mul_of_nonneg_left h1 hr0.le
  have h4 : K ≤ K * r := le_mul_of_one_le_right hK (by linarith)
  have h5 := abs_starCurvature_le_of_curvatureExcess hn hv1
      ((le_add_of_nonneg_of_le (add_nonneg hl.le hK) (by norm_num)).trans hr) (hz.isPathAt t y) k
  linarith [hbK () y, mul_pos hl hr0]

include hdir hn hv hv1 hb in
/-- **The curvature along the slices** of a solution on a cylinder, if its energy is at most a
multiple of `r²`. -/
theorem exists_abs_starCurvature_path_le_of_energy (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ r, κ ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ s, ∫ t in s..(s + 1), ∫ y, ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 ∂frameVolume e ≤
      E * r ^ 2) → ∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ κ * r := by
  obtain ⟨p, hp, h₁⟩ := exists_abs_starCurvature_le_add (he := he) hdir hn hv hv1 hb
  obtain ⟨q, hq, h₂⟩ := exists_curvatureExcess_le_of_energy (he := he) hdir hn hv hv1 hb E
  refine ⟨p + q, by positivity, fun r hr z B hz hB hE t y k => ?_⟩
  linarith [h₁ r ((le_add_of_nonneg_right hq.le).trans hr) z B hz hB t y k, h₂ r
      ((le_add_of_nonneg_left hp.le).trans hr) z B hz
      hB hE t y]

end SeibergWitten.LargeField
