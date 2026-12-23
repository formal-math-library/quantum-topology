import Canon.Other.Proofs.Lemmas.Analysis.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Shrinking space into a neighbourhood of a star-shaped compact set

A compact set of three-space that is star-shaped about the origin, an open set around it: there is
a smooth injective map of space into the open set which fixes the compact set and has everywhere a
derivative of positive determinant. Along each ray the map integrates a positive weight that is
one near the compact set and has small total mass outside a neighbourhood of it.

## Main results

* `Canon.exists_starShrink`
-/

noncomputable section

open Set Metric MeasureTheory intervalIntegral
open scoped ContDiff Topology Manifold

namespace Canon

namespace StarShrink

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mean of a weight over the segment from the origin. -/
def meanWeight (w : E → ℝ) (p : E) : ℝ := ∫ t in (0 : ℝ)..1, w (t • p)

/-- The radial map whose derivative along each ray is the weight. -/
def radialMap (w : E → ℝ) (p : E) : E := meanWeight w p • p

/-- The thickening of a set star-shaped about the origin is star-shaped about it. -/
theorem smul_mem_thickening {K : Set E} (hK : StarConvex ℝ 0 K) {δ : ℝ} {p : E}
    (hp : p ∈ thickening δ K) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : t • p ∈ thickening δ K := by
  obtain ⟨k, hk, hd⟩ := mem_thickening_iff.1 hp
  refine mem_thickening_iff.2 ⟨t • k, hK.smul_mem hk ht ht', ?_⟩
  calc dist (t • p) (t • k) ≤ dist p k := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht]
        exact mul_le_of_le_one_left (norm_nonneg _) ht'
    _ < δ := hd

variable {w : E → ℝ}

theorem continuous_weight_ray (hw : ContDiff ℝ ∞ w) (p : E) : Continuous fun t : ℝ => w (t • p) :=
  hw.continuous.comp (by fun_prop)

theorem contDiff_meanWeight [ProperSpace E] (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (meanWeight w) :=
  contDiff_infty.2 fun n => contDiff_integral_unitInterval n
    (F := fun q : E × ℝ => w (q.2 • q.1)) (hw.comp (contDiff_snd.smul contDiff_fst))

/-- Along a ray the radial map integrates the weight. -/
theorem mul_meanWeight_smul (w : E → ℝ) (p : E) (s : ℝ) :
    s * meanWeight w (s • p) = ∫ u in (0 : ℝ)..s, w (u • p) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun u => w (u • p)) s
  simp only [mul_zero, mul_one] at h
  rw [← h, meanWeight]
  refine congrArg (s * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  simp [smul_smul, mul_comm]

theorem meanWeight_pos (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) (p : E) :
    0 < meanWeight w p :=
  intervalIntegral.intervalIntegral_pos_of_pos ((continuous_weight_ray hw p).intervalIntegrable _ _)
    (fun _ => hpos _) one_pos

/-- A positive weight gives an injective radial map. -/
theorem injective_radialMap (hw : ContDiff ℝ ∞ w) (hpos : ∀ p, 0 < w p) :
    Function.Injective (radialMap w) := by
  intro p q h
  have hp := meanWeight_pos hw hpos p
  have hq := meanWeight_pos hw hpos q
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [radialMap, smul_zero] at h
    exact ((smul_eq_zero.1 h.symm).resolve_left hq.ne').symm
  · have hl : q = (meanWeight w p / meanWeight w q) • p := by
      rw [div_eq_inv_mul, mul_smul, show meanWeight w p • p = meanWeight w q • q from h,
        smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
    set l := meanWeight w p / meanWeight w q
    have hl0 : 0 < l := div_pos hp hq
    have hint : ∫ u in (0 : ℝ)..l, w (u • p) = ∫ u in (0 : ℝ)..1, w (u • p) := by
      rw [← mul_meanWeight_smul, ← hl]
      exact div_mul_cancel₀ _ hq.ne'
    have hi := fun a b => (continuous_weight_ray hw p).intervalIntegrable (μ := volume) a b
    have key : ∀ a b : ℝ, a < b → ∫ u in (0 : ℝ)..a, w (u • p) < ∫ u in (0 : ℝ)..b, w (u • p) :=
      fun a b hab => by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
        linarith [intervalIntegral.intervalIntegral_pos_of_pos (hi a b) (fun _ => hpos _) hab]
    rcases lt_trichotomy l 1 with h' | h' | h'
    · exact absurd hint (key _ _ h').ne
    · rw [hl, h', one_smul]
    · exact absurd hint.symm (key _ _ h').ne

/-- The derivative of the mean weight along the ray. -/
theorem meanWeight_add_fderiv [ProperSpace E] (hw : ContDiff ℝ ∞ w) (p : E) :
    meanWeight w p + fderiv ℝ (meanWeight w) p p = w p := by
  have hc := (contDiff_meanWeight hw).differentiable (by simp) p
  have h1 : HasDerivAt (fun s : ℝ => s * meanWeight w (s • p))
      (1 * meanWeight w ((1 : ℝ) • p) + 1 * fderiv ℝ (meanWeight w) p p) 1 := by
    refine (hasDerivAt_id (1 : ℝ)).mul ?_
    have hs : HasDerivAt (fun s : ℝ => s • p) p 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    exact hc.hasFDerivAt.comp_hasDerivAt_of_eq _ hs (by simp)
  have h2 : HasDerivAt (fun s : ℝ => s * meanWeight w (s • p)) (w ((1 : ℝ) • p)) 1 := by
    simp only [mul_meanWeight_smul]
    exact (continuous_weight_ray hw p).integral_hasStrictDerivAt 0 1 |>.hasDerivAt
  simpa using h1.unique h2

/-- The total mass on a ray of the tail weight is at most `η π / 2`. -/
theorem norm_mul_integral_tail_le {η : ℝ} (hη : 0 ≤ η) (p : E) :
    ‖p‖ * ∫ t in (0 : ℝ)..1, η / (1 + ‖t • p‖ ^ 2) ≤ η * (Real.pi / 2) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => η * (1 / (1 + u ^ 2))) ‖p‖
  simp only [mul_zero, mul_one, intervalIntegral.integral_const_mul,
    integral_one_div_one_add_sq, Real.arctan_zero, sub_zero] at h
  rw [show (∫ t in (0 : ℝ)..1, η / (1 + ‖t • p‖ ^ 2)) =
    ∫ t in (0 : ℝ)..1, η * (1 / (1 + (‖p‖ * t) ^ 2)) from
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp [norm_smul, Real.norm_of_nonneg ht.1, mul_comm, div_eq_mul_inv],
    intervalIntegral.integral_const_mul]
  rw [h]
  exact mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le hη

end StarShrink

open StarShrink

/-- Three-space can be shrunk into any open set around a compact set that is star-shaped about
the origin, without moving the compact set. -/
theorem exists_starShrink {K V : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hstar : StarConvex ℝ 0 K) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K) (hV : IsOpen V)
    (hKV : K ⊆ V) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ φ ∧ Function.Injective φ ∧ (∀ p, φ p ∈ V) ∧ (∀ p ∈ K, φ p = p) ∧
        ∀ p, ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
          HasFDerivAt φ L p ∧ 0 < LinearMap.det L.toLinearMap := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV hKV
  set T := thickening (δ / 2) K with hT
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := (⊤ : ℕ∞)) hK.isClosed
    (show K ⊆ interior T by
      rw [isOpen_thickening.interior_eq]; exact self_subset_thickening (half_pos hδ) K)
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  set η : ℝ := min 1 (δ / 8) with hη
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  set w : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p => f p + (1 - f p) * (η / (1 + ‖p‖ ^ 2)) with hwdef
  have hden : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < 1 + ‖p‖ ^ 2 := fun p => by positivity
  have hw : ContDiff ℝ ∞ w := hf.add ((contDiff_const.sub hf).mul
    (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) fun p => (hden p).ne'))
  have htail : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < η / (1 + ‖p‖ ^ 2) ∧
      η / (1 + ‖p‖ ^ 2) ≤ 1 := fun p =>
    ⟨div_pos hη0 (hden p), (div_le_one (hden p)).2
      ((min_le_left _ _).trans (le_add_of_nonneg_right (sq_nonneg _)))⟩
  have hpos : ∀ p, 0 < w p := fun p => by
    obtain ⟨hg0, hg1⟩ := hf01 p
    obtain ⟨ht0, ht1⟩ := htail p
    rcases hg1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos hg0 (mul_pos (sub_pos.2 h) ht0)
    · simp [hwdef, h]
  refine ⟨radialMap w, (contDiff_meanWeight hw).smul contDiff_id, injective_radialMap hw hpos,
    fun p => hδV ?_, fun p hp => ?_, fun p => ?_⟩
  · -- the image lies in the neighbourhood
    have hc := continuous_weight_ray hw p
    have hcf := continuous_weight_ray hf p
    set a : ℝ := ∫ t in (0 : ℝ)..1, f (t • p) with ha
    set τ : ℝ := ∫ t in (0 : ℝ)..1, η / (1 + ‖t • p‖ ^ 2) with hτ
    have ha0 : 0 ≤ a := intervalIntegral.integral_nonneg zero_le_one fun t _ => (hf01 _).1
    have hac : a ≤ meanWeight w p :=
      intervalIntegral.integral_mono_on zero_le_one (hcf.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) fun t _ =>
          le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (hf01 _).2) (htail _).1.le)
    have hctail : Continuous fun t : ℝ => η / (1 + ‖t • p‖ ^ 2) :=
      continuous_const.div (by fun_prop) fun t => (hden _).ne'
    have hca : meanWeight w p ≤ a + τ := by
      rw [ha, hτ, ← intervalIntegral.integral_add (hcf.intervalIntegrable _ _)
        (hctail.intervalIntegrable _ _)]
      exact intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
        ((hcf.add hctail).intervalIntegrable _ _) fun t _ =>
          add_le_add le_rfl (mul_le_of_le_one_left (htail _).1.le
            (by linarith [(hf01 (t • p)).1]))
    -- a point of `T` on the segment at distance less than `δ / 4` from `a • p`
    obtain ⟨b, hb0, hba, hbT, hb⟩ : ∃ b, 0 ≤ b ∧ b ≤ a ∧ b • p ∈ T ∧
        (a - b) * ‖p‖ < δ / 4 := by
      set ε : ℝ := δ / 4 / (‖p‖ + 1) with hε
      have hε0 : 0 < ε := by positivity
      have hεp : ε * ‖p‖ < δ / 4 := by
        rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      by_cases hsmall : a ≤ ε
      · exact ⟨0, le_rfl, ha0, by simpa using self_subset_thickening (half_pos hδ) K h0,
          by rw [sub_zero]; exact (mul_le_mul_of_nonneg_right hsmall (norm_nonneg p)).trans_lt hεp⟩
      have ha1 : a ≤ 1 := by
        simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (hcf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t _ => (hf01 (t • p)).2
      obtain ⟨t, ht, ht', htT⟩ : ∃ t, a - ε ≤ t ∧ t ≤ 1 ∧ t • p ∈ T := by
        by_contra hn
        push Not at hn
        have hzero : ∫ t in (a - ε)..1, f (t • p) = 0 := by
          refine (intervalIntegral.integral_congr fun t ht => ?_).trans
            intervalIntegral.integral_zero
          rw [Set.uIcc_of_le (by linarith)] at ht
          exact hf0 _ (hn t ht.1 ht.2)
        have hle : ∫ t in (0 : ℝ)..(a - ε), f (t • p) ≤ a - ε := by
          simpa using intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := a - ε)
            (by linarith)
            (hcf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
            fun t _ => (hf01 (t • p)).2
        have := intervalIntegral.integral_add_adjacent_intervals
          (hcf.intervalIntegrable (μ := volume) 0 (a - ε)) (hcf.intervalIntegrable (a - ε) 1)
        rw [hzero, add_zero] at this
        linarith
      refine ⟨a - ε, by linarith, by linarith, ?_, by simpa using hεp⟩
      have hts : (a - ε) / t * t = a - ε := div_mul_cancel₀ _ (by linarith)
      have := smul_mem_thickening hstar htT (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).2 ht)
      rwa [smul_smul, hts] at this
    obtain ⟨k, hk, hkd⟩ := mem_thickening_iff.1 hbT
    refine mem_cthickening_of_dist_le _ k _ _ hk ?_
    have hgap : (meanWeight w p - b) * ‖p‖ ≤ δ / 2 := by
      have h1 : τ * ‖p‖ ≤ δ / 4 := by
        rw [mul_comm]
        exact (norm_mul_integral_tail_le hη0.le p).trans ((mul_le_mul (min_le_right _ _)
          (by linarith [Real.pi_le_four] : Real.pi / 2 ≤ 2) (by positivity) (by linarith)).trans
            (by linarith))
      nlinarith [norm_nonneg p]
    calc dist (radialMap w p) k ≤ dist (radialMap w p) (b • p) + dist (b • p) k :=
          dist_triangle _ _ _
      _ ≤ δ := by
          rw [radialMap, dist_eq_norm, ← sub_smul, norm_smul,
            Real.norm_of_nonneg (by linarith : 0 ≤ meanWeight w p - b)]
          linarith
  · -- the compact set is fixed
    have : meanWeight w p = 1 := by
      refine ((intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_).trans
        (by simp))
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp [hwdef, hf1.self_of_nhdsSet _ (hstar.smul_mem hp ht.1 ht.2)]
    rw [radialMap, this, one_smul]
  · -- the derivative has positive determinant
    set c := meanWeight w p
    set D := fderiv ℝ (meanWeight w) p
    refine ⟨_, ((contDiff_meanWeight hw).differentiable (by simp) p).hasFDerivAt.smul
      (hasFDerivAt_id p), ?_⟩
    have hdet : LinearMap.det (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        D.smulRight p).toLinearMap = c ^ 2 * (c + D p) := by
      have hp : D p = p 0 * D (EuclideanSpace.single 0 1) + p 1 * D (EuclideanSpace.single 1 1) +
          p 2 * D (EuclideanSpace.single 2 1) := by
        conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr p]
        simp [Fin.sum_univ_three]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three, hp]
      simp [LinearMap.toMatrix_apply]
      ring
    show 0 < LinearMap.det (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        D.smulRight p).toLinearMap
    rw [hdet, meanWeight_add_fderiv hw p]
    exact mul_pos (pow_pos (meanWeight_pos hw hpos p) 2) (hpos p)

end Canon
