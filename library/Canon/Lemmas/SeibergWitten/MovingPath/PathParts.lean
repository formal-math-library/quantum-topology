/-
Integration by parts on the product of the line with a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WeakPathCurvature
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurl

/-!
# Integration by parts for paths

On the product of the line with a closed three-manifold the derivatives in the time and along the
frame, the divergence and the exterior derivative are moved from one factor to the other, if this
one has compact support.

## Main results

* `SeibergWitten.MovingPath.integral_mul_deriv`: the derivative in the time.
* `SeibergWitten.MovingPath.integral_sum_mul_frameDeriv`: the derivatives along the frame.
* `SeibergWitten.MovingPath.integral_sum_mul_pathCurl`: the exterior derivative.
* `SeibergWitten.MovingPath.integral_mul_metricLaplacian`: the Laplacian.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {K : Set (ℝ × Y)}

/-- The derivatives of a path of functions vanish off its support. -/
theorem pathDeriv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Y → V}
    (hK : IsClosed K) (h : ∀ p ∉ K, f p.1 p.2 = 0) (i : Option (Fin 3)) {p : ℝ × Y} (hp : p ∉ K) :
    pathDeriv e i f p.1 p.2 = 0 := by
  refine (pathDeriv_congr (g := fun _ _ => 0) (Filter.eventually_of_mem
    (hK.isOpen_compl.mem_nhds hp) h) i).trans ?_
  simp [pathDeriv_const]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

theorem pathCurl_eq_zero {c : ℝ → Y → Fin 3 → ℝ} (hK : IsClosed K) (h : ∀ p ∉ K, c p.1 p.2 = 0)
    {p : ℝ × Y} (hp : p ∉ K) (k : Fin 3) : pathCurl he c p.1 p.2 k = 0 := by
  refine (pathCurl_congr (x := fun _ _ _ => 0) (fun k => Filter.eventually_of_mem
    (hK.isOpen_compl.mem_nhds hp) fun q hq => congrFun (h q hq) k) k).trans ?_
  simp [pathCurl_eq, pathDeriv_const]

theorem codifferential_eq_zero {c : ℝ → Y → Fin 3 → ℝ} (hK : IsClosed K)
    (h : ∀ p ∉ K, c p.1 p.2 = 0) {p : ℝ × Y} (hp : p ∉ K) :
    FrameHodge.codifferential he (fun i y => c p.1 y i) p.2 = 0 := by
  refine (codifferential_path_congr (x := fun _ _ _ => 0) fun k => Filter.eventually_of_mem
    (hK.isOpen_compl.mem_nhds hp) fun q hq => congrFun (h q hq) k).trans ?_
  simp [FrameHodge.codifferential, frameDeriv_fun_const]

theorem metricLaplacian_eq_zero {f : ℝ → Y → ℝ} (hK : IsClosed K) (h : ∀ p ∉ K, f p.1 p.2 = 0)
    {p : ℝ × Y} (hp : p ∉ K) : metricLaplacian he f p.1 p.2 = 0 :=
  (metricLaplacian_congr he (g := fun _ _ => 0) (Filter.eventually_of_mem
    (hK.isOpen_compl.mem_nhds hp) h)).trans (metricLaplacian_const he 0 _ _)

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include he in
/-- **Integrals over the product** of functions with compact support are integrals over the time. -/
theorem exists_integral_eq (hK : IsCompact K) : ∃ a b : ℝ, a ≤ b ∧ (∀ p ∈ K, p.1 ∈ Ioo a b) ∧
    ∀ f : ℝ × Y → ℝ, Continuous f → (∀ p ∉ K, f p = 0) →
      Integrable f (volume.prod (frameVolume e)) ∧
      ∫ p, f p ∂(volume.prod (frameVolume e)) = ∫ t in a..b, ∫ y, f (t, y) ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_ball 0
  have h0 (p : ℝ × Y) (hp : p ∈ K) : |p.1| < R := by simpa using hR (mem_image_of_mem _ hp)
  refine ⟨-|R|, |R|, neg_le_self (abs_nonneg R), fun p hp =>
    abs_lt.1 ((h0 p hp).trans_le (le_abs_self R)), fun f hf h => ?_⟩
  have h1 : Integrable f (volume.prod (frameVolume e)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)
  refine ⟨h1, ?_⟩
  rw [integral_prod f h1, intervalIntegral.integral_eq_integral_of_support_subset]
  refine fun t ht => ?_
  by_contra h2
  refine ht ((integral_congr_ae (.of_forall fun y => h (t, y) fun h3 => h2 ?_)).trans
    (integral_zero _ _))
  exact Ioo_subset_Ioc_self (abs_lt.1 ((h0 _ h3).trans_le (le_abs_self R)))

variable (hK : IsCompact K)

omit [T2Space Y] in
include he hK in
theorem abs_integral_le {f : ℝ × Y → ℝ} {C : ℝ} (h0 : ∀ p ∉ K, f p = 0) (h : ∀ p ∈ K, |f p| ≤ C) :
    |∫ p, f p ∂(volume.prod (frameVolume e))| ≤ C * (volume.prod (frameVolume e)).real K := by
  have := isFiniteMeasure_frameVolume he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  exact norm_setIntegral_le_of_norm_le_const (f := f) hK.measure_lt_top h

include he hK in
/-- **The derivative in the time**: integration by parts. -/
theorem integral_mul_deriv {f g : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) (h0 : ∀ p ∉ K, f p.1 p.2 = 0) :
    ∫ p : ℝ × Y, f p.1 p.2 * deriv (fun s => g s p.2) p.1 ∂(volume.prod (frameVolume e)) =
      -∫ p : ℝ × Y, deriv (fun s => f s p.2) p.1 * g p.1 p.2 ∂(volume.prod (frameVolume e)) := by
  obtain ⟨a, b, hab, hKab, hI⟩ := exists_integral_eq (he := he) hK
  have hd (p : ℝ × Y) (hp : p ∉ K) : deriv (fun s => f s p.2) p.1 = 0 :=
    pathDeriv_eq_zero (e := e) hK.isClosed h0 none hp
  let F : C(ℝ × Y, ℝ) := ⟨fun p => f p.1 p.2 * g p.1 p.2, hf.continuous.mul hg.continuous⟩
  let F₁ : C(ℝ × Y, ℝ) := ⟨fun p => f p.1 p.2 * deriv (fun s => g s p.2) p.1,
    hf.continuous.mul hg.deriv.continuous⟩
  let F₂ : C(ℝ × Y, ℝ) := ⟨fun p => deriv (fun s => f s p.2) p.1 * g p.1 p.2,
    hf.deriv.continuous.mul hg.continuous⟩
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun s => F (s, y)) ((F₂ + F₁) (t, y)) t :=
    (hf.differentiableAt y t).hasDerivAt.fun_mul (hg.differentiableAt y t).hasDerivAt
  obtain ⟨hi₁, h₁⟩ := hI F₁ F₁.continuous fun p hp => by simp [F₁, h0 p hp]
  obtain ⟨hi₂, h₂⟩ := hI F₂ F₂.continuous fun p hp => by simp [F₂, hd p hp]
  obtain ⟨-, h₃⟩ := hI (F₂ + F₁) (F₂ + F₁).continuous fun p hp => by
    simp [F₁, F₂, hd p hp, h0 p hp]
  have h2 : ∫ t in a..b, ∫ y, (F₂ + F₁) (t, y) ∂frameVolume e = 0 := by
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t (_ : t ∈ uIcc a b) => hasDerivAt_setIntegral_frameVolume he univ h1 t)
      ((continuous_setIntegral_frameVolume he univ (F₂ + F₁)).intervalIntegrable _ _)
    simp only [setIntegral_univ] at h3
    rw [h3]
    have h4 (t : ℝ) (ht : t ∉ Ioo a b) (y : Y) : F (t, y) = 0 := by
      simp [F, h0 (t, y) fun h => ht (hKab _ h)]
    simp [h4]
  exact eq_neg_of_add_eq_zero_right ((integral_add hi₂ hi₁).symm.trans (h₃.trans h2))

include hK in
/-- **The derivatives along the frame**: integration by parts. -/
theorem integral_sum_mul_frameDeriv {c : ℝ → Y → Fin 3 → ℝ} {g : ℝ → Y → ℝ}
    (hc : IsSmoothFunctionFamily c) (hg : IsSmoothFunctionFamily g)
    (h0 : (∀ p ∉ K, c p.1 p.2 = 0) ∨ ∀ p ∉ K, g p.1 p.2 = 0) :
    ∫ p : ℝ × Y, ∑ k, c p.1 p.2 k * frameDeriv e k (g p.1) p.2 ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, FrameHodge.codifferential he (fun i y => c p.1 y i) p.2 * g p.1 p.2
        ∂(volume.prod (frameVolume e)) := by
  obtain ⟨a, b, -, -, hI⟩ := exists_integral_eq (he := he) hK
  have h1 (p : ℝ × Y) (hp : p ∉ K) : (∀ k, c p.1 p.2 k * frameDeriv e k (g p.1) p.2 = 0) ∧
      FrameHodge.codifferential he (fun i y => c p.1 y i) p.2 * g p.1 p.2 = 0 := by
    rcases h0 with h0 | h0
    · exact ⟨fun k => by simp [h0 p hp],
        mul_eq_zero_of_left (codifferential_eq_zero hK.isClosed h0 hp) _⟩
    · exact ⟨fun k => mul_eq_zero_of_right _
        (pathDeriv_eq_zero (e := e) hK.isClosed h0 (some k) hp), by simp [h0 p hp]⟩
  rw [(hI _ _ _).2, (hI _ _ _).2]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have h2 := (integral_sum_frameDeriv_mul_eq_neg he (c := c t)
      (fun i => ((isSmoothFunctionFamily_apply hc i).contMDiff t).of_le (by simp)) (hg.contMDiff t)
      (.of_compactSpace _)).2
    simp only [mul_comm (c _ _ _), FrameHodge.codifferential, neg_mul, integral_neg]
    rw [h2]
    simp only [mul_comm (g _ _)]
  · exact (isSmoothFunctionFamily_codifferential hc).continuous.mul hg.continuous
  · exact fun p hp => (h1 p hp).2
  · exact continuous_finsetSum _ fun k _ => (isSmoothFunctionFamily_apply hc k).continuous.mul
      (hg.pathDeriv he (some k)).continuous
  · exact fun p hp => Finset.sum_eq_zero fun k _ => (h1 p hp).1 k

include hK in
/-- **The exterior derivative**: integration by parts. -/
theorem integral_sum_mul_pathCurl {c w : ℝ → Y → Fin 3 → ℝ} (hc : IsSmoothFunctionFamily c)
    (hw : IsSmoothFunctionFamily w) (h0 : ∀ p ∉ K, c p.1 p.2 = 0) :
    ∫ p : ℝ × Y, ∑ k, c p.1 p.2 k * pathCurl he w p.1 p.2 k ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, ∑ k, (pathCurl he c p.1 p.2 k - 2 * deriv (fun s => c s p.2 k) p.1) *
        w p.1 p.2 k ∂(volume.prod (frameVolume e)) := by
  obtain ⟨a, b, -, hKab, hI⟩ := exists_integral_eq (he := he) hK
  have hi {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (k : Fin 3) :=
    isSmoothFunctionFamily_apply hw k
  have hcd (p : ℝ × Y) (hp : p ∉ K) (k : Fin 3) : deriv (fun s => c s p.2 k) p.1 = 0 :=
    pathDeriv_eq_zero (e := e) (f := fun t y => c t y k) hK.isClosed
      (fun p hp => congrFun (h0 p hp) k) none hp
  have hcc (p : ℝ × Y) (hp : p ∉ K) (k : Fin 3) : pathCurl he c p.1 p.2 k = 0 :=
    pathCurl_eq_zero hK.isClosed h0 hp k
  have h1 (t : ℝ) (ht : t ∉ Ioo a b) (y : Y) : c t y = 0 := h0 (t, y) fun h => ht (hKab _ h)
  have h2 := integral_sum_mul_deriv_sub_frameCurl_add (he := he) hc hw (a := a) (b := b)
    (h1 a (by simp)) (h1 b (by simp))
  let F₁ : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, c p.1 p.2 k * pathCurl he w p.1 p.2 k,
    continuous_finsetSum _ fun k _ => (hi hc k).continuous.mul
      (hi (isSmoothFunctionFamily_pathCurl hw) k).continuous⟩
  let F₂ : C(ℝ × Y, ℝ) := ⟨fun p => ∑ k, (pathCurl he c p.1 p.2 k -
      2 * deriv (fun s => c s p.2 k) p.1) * w p.1 p.2 k, continuous_finsetSum _ fun k _ =>
    ((hi (isSmoothFunctionFamily_pathCurl hc) k).continuous.sub
      (continuous_const.mul (hi hc k).deriv.continuous)).mul (hi hw k).continuous⟩
  obtain ⟨h3, -⟩ := hI F₁ F₁.continuous fun p hp => by simp [F₁, h0 p hp]
  obtain ⟨h4, -⟩ := hI F₂ F₂.continuous fun p hp => by simp [F₂, hcd p hp, hcc p hp]
  obtain ⟨-, h5⟩ := hI (F₁ - F₂) (F₁ - F₂).continuous fun p hp => by
    simp [F₁, F₂, h0 p hp, hcd p hp, hcc p hp]
  refine sub_eq_zero.1 ((integral_sub h3 h4).symm.trans (h5.trans (Eq.trans ?_ h2)))
  refine intervalIntegral.integral_congr fun t _ => integral_congr_ae (.of_forall fun y => ?_)
  simp only [F₁, F₂, ContinuousMap.coe_mk, Pi.sub_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, pathCurl]
  exact Finset.sum_congr rfl fun k _ => by ring

include hK in
/-- **The Laplacian**: the formula of Green. -/
theorem integral_mul_metricLaplacian {f g : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hg : IsSmoothFunctionFamily g) (h0 : ∀ p ∉ K, f p.1 p.2 = 0) :
    ∫ p : ℝ × Y, f p.1 p.2 * metricLaplacian he g p.1 p.2 ∂(volume.prod (frameVolume e)) =
      ∫ p : ℝ × Y, g p.1 p.2 * metricLaplacian he f p.1 p.2 ∂(volume.prod (frameVolume e)) := by
  obtain ⟨a, b, -, hKab, hI⟩ := exists_integral_eq (he := he) hK
  have h1 (p : ℝ × Y) (hp : p ∉ K) : metricLaplacian he f p.1 p.2 = 0 :=
    metricLaplacian_eq_zero hK.isClosed h0 hp
  have h2 (t : ℝ) (ht : t ∉ Ioo a b) (y : Y) : (t, y) ∉ K := fun h => ht (hKab _ h)
  have h3 (t : ℝ) (ht : t ∉ Ioo a b) (y : Y) : deriv (fun s => f s y) t = 0 :=
    pathDeriv_eq_zero (e := e) hK.isClosed h0 none (h2 t ht y)
  refine (hI _ (hf.continuous.mul (continuous_metricLaplacian he hg)) fun p hp => by
    simp [h0 p hp]).2.trans ((LargeField.integral_mul_metricLaplacian he hg hf
      (fun y => h0 _ (h2 a (by simp) y)) (h3 a (by simp)) (fun y => h0 _ (h2 b (by simp) y))
        (h3 b (by simp))).trans ?_)
  exact (hI _ (hg.continuous.mul (continuous_metricLaplacian he hf)) fun p hp => by
    simp [h1 p hp]).2.symm

end SeibergWitten.MovingPath
