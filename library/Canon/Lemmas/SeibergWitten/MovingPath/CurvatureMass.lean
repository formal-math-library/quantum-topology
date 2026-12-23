/-
The curvature of a solution inside a compact set, from its mass.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorBounds
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.MovingPath.PathParts

/-!
# The curvature and the mass

Let the energy and the mass of a solution with the perturbation `r l v` be bounded near a compact
set. Inside the set the length of the curvature is at most a multiple of the mass, up to a constant:
the excess of the part that the equations do not determine is at most a multiple of `√r` times the
defect. So the integral of the length of the curvature over an interval of time is bounded, and the
bound does not depend on the time.

## Main results

* `SeibergWitten.MovingPath.exists_norm_starCurvature_le`: the curvature inside a compact set.
* `SeibergWitten.MovingPath.exists_setIntegral_norm_starCurvature_le`: the curvature at all times.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {A B : Set (ℝ × Y)} {K K' : Set Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- Functions that are small inside a set and large at its border, with a small Laplacian. -/
theorem exists_barrier_inside (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hA : IsCompact A) (hAB : A ⊆ interior B) {D : ℝ} (hD : 0 < D) (κ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r → ∃ X : ℝ → Y → ℝ, IsSmoothFunctionFamily X ∧ (∀ t y, 0 ≤ X t y) ∧
      (∀ t y, metricLaplacian he X t y ≤ r / (2 * D) * X t y) ∧
      (∀ p ∉ interior B, κ * √r ≤ X p.1 p.2) ∧ ∀ p ∈ A, X p.1 p.2 ≤ C := by
  obtain ⟨f, hf, hf01, hfA, L, hL, hLB, hfL⟩ := exists_cutoff isOpen_interior hA hAB
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn (continuous_metricLaplacian he hf).continuousOn
  refine ⟨2 * D * (|κ| * |M|), by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hs : √r ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, le_self_pow₀ hr two_ne_zero⟩
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => 2 * D * (|κ| * |M|) + |κ| * √r :=
    contMDiff_const
  have hf2 : IsSmoothFunctionFamily fun t y => |κ| * √r * f t y := hf.const_smul (|κ| * √r)
  have hf1 (t : ℝ) (y : Y) : |κ| * √r * f t y ≤ |κ| * √r :=
    mul_le_of_le_one_right (by positivity) (hf01 t y).2
  refine ⟨fun t y => 2 * D * (|κ| * |M|) + |κ| * √r - |κ| * √r * f t y,
    hc.sub hf2, fun t y => ?_, fun t y => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have : 0 ≤ 2 * D * (|κ| * |M|) := by positivity
    linarith [hf1 t y]
  · have h1 : -|M| ≤ metricLaplacian he f t y := by
      by_cases hp : (t, y) ∈ L
      · exact (abs_le.1 ((hM _ hp).trans (le_abs_self M))).1
      · rw [metricLaplacian_eq_zero hL.isClosed hfL hp]
        exact neg_nonpos.2 (abs_nonneg M)
    rw [metricLaplacian_sub he hc hf2, metricLaplacian_const,
      metricLaplacian_const_mul he hf]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |κ| * √r)
    have h3 : |κ| * |M| * √r ≤ |κ| * |M| * r := by gcongr
    have h4 := mul_nonneg (by positivity : 0 ≤ r / (2 * D)) (sub_nonneg.2 (hf1 t y))
    have h5 : r / (2 * D) * (2 * D * (|κ| * |M|)) = |κ| * |M| * r := by field_simp
    linarith
  · have h1 : f p.1 p.2 = 0 := hfL p fun h => hp (hLB h)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self κ) (Real.sqrt_nonneg r)
    have h3 : 0 ≤ 2 * D * (|κ| * |M|) := by positivity
    simp only [h1]
    linarith
  · simp [hfA p hp]

variable [MeasurableSpace Y] [BorelSpace Y]

include hdir hn

/-- **The curvature inside a compact set** is at most a multiple of the mass, up to a constant. -/
theorem exists_norm_starCurvature_le (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2) →
      ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume e)) ≤
        E * r ^ 2 →
      ∫ p in B, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤ E → ∀ p ∈ A,
        ‖MonopoleFloer.starCurvature he u (z p.1).1 p.2‖ ≤ C * (1 + r * |defect l z p.1 p.2|) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨B₁, hB₁, hAB₁, hBB₁⟩ := exists_compact_between hA isOpen_interior hAB
  obtain ⟨B₂, hB₂, hAB₂, hBB₂⟩ := exists_compact_between hA isOpen_interior hAB₁
  have hB₁B := hBB₁.trans interior_subset
  have hB₂B₁ := hBB₂.trans interior_subset
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_sizes_inside (he := he) (u := u) hdir hn D hB hB₁ hBB₁
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, D₁ = |D| + κ₁ := ⟨_, rfl⟩
  have hD₁1 : 1 ≤ D₁ := by linarith [abs_nonneg D]
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_isBoundedAt_inside (he := he) (u := u) hdir hn D₁ |E| hB₁ hB₂ hBB₂
  obtain ⟨C₀, h₃⟩ := exists_isExcessAt (he := he) (u := u) hdir hn D₁ κ₂
  obtain ⟨D₂, hD₂, hCD⟩ : ∃ D₂, 1 ≤ D₂ ∧ C₀ ≤ D₂ := ⟨max C₀ 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₂, hC₂, h₄⟩ := exists_barrier_inside he hA hAB₂ (by linarith : 0 < D₂) κ₂
  obtain ⟨S, hS, h₅⟩ := exists_point_bounds (he := he) (u := u) hn D₁ κ₂
  obtain ⟨N, hN⟩ : ∃ N, N = 9 * D₂ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ₂ * (D₁ + κ₂) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨κ₁ + κ₂ + S + S * (D₁ * (1 + Q) + S) + (1 + Q + N * κ₂ * (1 + N) + N + C₂), ?_,
    fun l v r z hr hz hI hm p hp => ?_⟩
  · have : 0 ≤ S * (D₁ * (1 + Q) + S) := by positivity
    have : 0 ≤ N * κ₂ * (1 + N) := by positivity
    linarith
  have hr1 : κ₁ ≤ r ∧ κ₂ ≤ r ∧ S ≤ r := by
    have h6 : 0 ≤ S * (D₁ * (1 + Q) + S) := by positivity
    have h7 : 0 ≤ N * κ₂ * (1 + N) := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  have hr2 : 1 ≤ r := hκ₁.trans hr1.1
  have hr0 : 0 < r := by linarith
  have hsr : √r ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, le_self_pow₀ hr2 two_ne_zero⟩
  have hpB₂ := interior_subset (hAB₂ hp)
  have hf (q : ℝ × Y) (hq : q ∈ B₁) : IsFieldAt e D₁ l v q.1 q.2 :=
    (hz q (hB₁B hq)).1.mono (by linarith [le_abs_self D])
  have hlD (q : ℝ × Y) (hq : q ∈ B₁) : l q.1 q.2 ≤ |D| :=
    (hz q (hB₁B hq)).1.length_bounds.2.2.trans (le_abs_self D)
  have hs := (hz p (hB₁B (hB₂B₁ hpB₂))).2.smooth
  have hl := (hf p (hB₂B₁ hpB₂)).smooth_length
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hs.1
  have h6 (q : ℝ × Y) (hq : q ∈ B₁) : ‖(z q.1).2 q.2‖ ≤ D₁ := by
    have h7 := (h₁ l v r z hr1.1 hz q hq).1
    have h8 : κ₁ / r ≤ κ₁ := div_le_self (by linarith) hr2
    rw [defect] at h7
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith [hlD q hq]
  have h7 := h₂ l v r z hr1.2.1 (fun q hq => ⟨hf q hq, (hz q (hB₁B hq)).2, h6 q hq⟩) ?_ ?_
  · have h8 (q : ℝ × Y) (hq : q ∈ B₂) : IsExcessAt he D₂ r (excess he u l r z) (defect l z)
        (fun t y => ‖(z t).2 y‖ ^ 2) q :=
      (h₃ l v r z q.1 q.2 hr2 (hf q (hB₂B₁ hq)) (h7 q hq).toIsPathAt (h6 q (hB₂B₁ hq))
        (h7 q hq).defect_nonneg ((h7 q hq).excess_le.trans (mul_le_mul_of_nonneg_left hsr
          (by linarith)))).mono hCD hr0.le
    obtain ⟨X, hX, hX0, hXΔ, hXB, hXA⟩ := h₄ r hr2
    have h9 := le_defect_of_le_metricLaplacian (x := κ₂ * √r / 4) hD₂ hr0 hN
      (isSmoothFunctionFamily_excess (he := he) (u := u) (r := r) hdir hl hs)
      (isSmoothFunctionFamily_defect hl hs) hX hX0 hXΔ hB₂ isOpen_interior interior_subset
      (by positivity) h8 (fun q hq => (h7 q hq).excess_le.trans_eq (by ring))
      (fun q hq hq' => (h7 q hq).excess_le.trans (hXB q hq')) hpB₂
    have hfp := hf p (hB₂B₁ hpB₂)
    obtain ⟨-, -, hP, -, -, -, hF, -⟩ := h₅ r hr1.2.2 l v z p.1 p.2 hfp (h7 p hpB₂) _ _ rfl rfl
    have e1 : ‖(z p.1).2 p.2‖ ^ 2 = ‖alphaField he u v z p.1 p.2‖ ^ 2 +
      ‖betaField he u v z p.1 p.2‖ ^ 2 :=
        norm_sq_eq hfp.eventually_dotProduct_self.self_of_nhds (hn p.2)
    have e2 := (h7 p hpB₂).norm_sq_betaField_le
    have e3 : defect l z p.1 p.2 = l p.1 p.2 - ‖(z p.1).2 p.2‖ ^ 2 := rfl
    obtain ⟨-, hl0, hl1⟩ := hfp.length_bounds
    have hl2 := hfp.one_le
    have hXp := hXA p hp
    set d := defect l z p.1 p.2
    set a := ‖alphaField he u v z p.1 p.2‖ ^ 2
    set b := ‖betaField he u v z p.1 p.2‖ ^ 2
    set L := l p.1 p.2
    have hLs : L * (1 - a / L) = d + b := by
      rw [e3, e1]
      field_simp
      ring
    have hd0 : 0 ≤ r * |d| := by positivity
    have hrd : r * d ≤ r * |d| := by gcongr; exact le_abs_self d
    have hκr : κ₂ / r ≤ κ₂ := div_le_self (by linarith) hr2
    have hrb : r * b ≤ Q := by
      rw [hQ]
      refine e2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      linarith [sq_nonneg ‖(z p.1).2 p.2‖]
    have hrs : r * (1 - a / L) ≤ D₁ * (r * |d| + Q) := by
      have h10 : r * (L * (1 - a / L)) ≤ r * |d| + Q := by
        rw [hLs]
        linarith
      rcases le_total (r * (1 - a / L)) 0 with h11 | h11
      · exact h11.trans (by positivity)
      · have h12 := mul_le_mul_of_nonneg_left hl2 h11
        have h13 := mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ D₁)
        linarith
    have hx : κ₂ * √r / 4 * (d + N / r) ≤ κ₂ * (r * |d| + N) := by
      have h10 : √r * (|d| + N / r) ≤ r * (|d| + N / r) := by gcongr
      have h11 : r * (|d| + N / r) = r * |d| + N := by field_simp
      have h12 : κ₂ * √r / 4 * (d + N / r) ≤ κ₂ * √r / 4 * (|d| + N / r) := by
        gcongr
        exact le_abs_self d
      have h13 : 0 ≤ κ₂ * √r * (|d| + N / r) := by positivity
      have h14 := mul_le_mul_of_nonneg_left (h10.trans_eq h11) (by linarith : 0 ≤ κ₂)
      linarith
    have hxN := mul_le_mul_of_nonneg_left hx hN0
    have hS0 : 0 ≤ S := by linarith
    have hSs := mul_le_mul_of_nonneg_left (add_le_add_left hrs S) hS0
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have k1 := (abs_apply_le_norm_imQ _ k).trans hP
    have k2 := (abs_apply_le_norm_imQ _ k).trans hF
    rw [antiSelfDual] at k2
    rw [hLs] at k2
    rw [Real.norm_eq_abs]
    generalize r * |d| = x at *
    have p1 : 0 ≤ S * D₁ * (1 + Q * x) := by positivity
    have p2 : 0 ≤ S * S * x := by positivity
    have p3 : 0 ≤ N * κ₂ * (1 + N * x) := by positivity
    have p4 : 0 ≤ (Q + N + C₂) * x := by positivity
    have p5 : 0 ≤ (κ₁ + κ₂ + S) * (1 + x) := by positivity
    have p6 : S * (D₁ * (x + Q) + S) + (x + Q + N * (κ₂ * (x + N)) + N + C₂) ≤
        (κ₁ + κ₂ + S + S * (D₁ * (1 + Q) + S) + (1 + Q + N * κ₂ * (1 + N) + N + C₂)) * (1 + x) := by
      linarith
    refine le_trans ?_ p6
    rw [abs_le] at k1 k2 ⊢
    constructor <;> linarith
  · have hd : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
      continuous_finsetSum _ fun k _ => (isSmoothFunctionFamily_apply ha k).deriv.continuous.pow 2
    exact ((setIntegral_mono_set (hd.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => Finset.sum_nonneg fun k _ => sq_nonneg _) hB₁B.eventuallyLE).trans
        hI).trans (mul_le_mul_of_nonneg_right (le_abs_self E) (sq_nonneg r))
  · have hd : Continuous fun p : ℝ × Y => r * |defect l z p.1 p.2| :=
      continuous_const.mul (isSmoothFunctionFamily_defect hl hs).continuous.abs
    exact ((setIntegral_mono_set (hd.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => by positivity) hB₁B.eventuallyLE).trans hm).trans (le_abs_self E)

/-- **The curvature at all times**: its integrals over unit intervals of time are bounded. -/
theorem exists_setIntegral_norm_starCurvature_le (D E : ℝ) (hK : IsCompact K) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') : ∃ C, 1 ≤ C ∧ ∀ l v r z, C ≤ r →
      (∀ t, ∀ y ∈ K', IsFieldAt e D l v t y ∧ IsPathAt he u l v r z t y) → ∀ s,
      ∫ p in Icc (s - 1) (s + 2) ×ˢ K', ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2
        ∂(volume.prod (frameVolume e)) ≤ E * r ^ 2 →
      ∫ p in Icc (s - 1) (s + 2) ×ˢ K', r * |defect l z p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ E →
      ∫ p in Icc s (s + 1) ×ˢ K, ‖MonopoleFloer.starCurvature he u (z p.1).1 p.2‖
        ∂(volume.prod (frameVolume e)) ≤ C := by
  have := isFiniteMeasure_frameVolume he
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨1, le_rfl, fun l v r z _ _ s _ _ => by simp⟩
  have hA := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK
  have hB := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod hK'
  have hAB : Icc (0 : ℝ) 1 ×ˢ K ⊆ interior (Icc (-1 : ℝ) 2 ×ˢ K') := by
    rw [interior_prod_eq, interior_Icc]
    exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) hKK'
  obtain ⟨C, hC, h1⟩ := exists_norm_starCurvature_le (he := he) (u := u) hdir hn D E hB hA hAB
  set V := (volume.prod (frameVolume e)).real (Icc (0 : ℝ) 1 ×ˢ K)
  have hV : 0 ≤ C * (V + |E|) := by positivity
  refine ⟨C + C * (V + |E|), by linarith, fun l v r z hr hz s hI hm => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hfield, hpath⟩ := hz 0 y₀ (interior_subset (hKK' hy₀))
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hpath.smooth.1
  have hd : Continuous fun p : ℝ × Y => r * |defect l z p.1 p.2| := continuous_const.mul
    (isSmoothFunctionFamily_defect hfield.smooth_length hpath.smooth).continuous.abs
  have hc : Continuous fun p : ℝ × Y => MonopoleFloer.starCurvature he u (z p.1).1 p.2 :=
    continuous_pi fun k => (isSmoothFunctionFamily_starCurvature (he := he) hdir ha k).continuous
  have ht : Continuous fun p : ℝ × Y => (p.1 + s, p.2) := by fun_prop
  have h2 := setIntegral_comp_add_const (ν := frameVolume e)
    (fun p : ℝ × Y => r * |defect l z p.1 p.2|) K' s (-1) 2
  have h3 := setIntegral_comp_add_const (ν := frameVolume e)
    (fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2) K' s (-1) 2
  have h4 := setIntegral_comp_add_const (ν := frameVolume e)
    (fun p : ℝ × Y => ‖MonopoleFloer.starCurvature he u (z p.1).1 p.2‖) K s 0 1
  rw [neg_add_eq_sub, add_comm 2 s] at h2 h3
  rw [zero_add, add_comm 1 s] at h4
  have h5 := h1 (fun t => l (t + s)) (fun t => v (t + s)) r (fun t => z (t + s)) (by linarith)
    (fun p hp => ⟨(hz _ _ hp.2).1.comp_add_const s, (hz _ _ hp.2).2.comp_add_const s⟩)
    (le_trans (le_of_eq ?_) hI) (h2.trans_le hm)
  · rw [← h4]
    have hi : IntegrableOn (fun _ : ℝ × Y => (1 : ℝ)) (Icc 0 1 ×ˢ K)
        (volume.prod (frameVolume e)) := integrableOn_const hA.measure_lt_top.ne
    have hi' := (hd.comp ht).continuousOn.integrableOn_compact (μ := volume.prod (frameVolume e)) hA
    refine (setIntegral_mono_on ((hc.comp ht).norm.continuousOn.integrableOn_compact hA)
      ((hi.add hi').const_mul C) hA.measurableSet h5).trans ?_
    rw [integral_const_mul, integral_add' hi hi', setIntegral_const, smul_eq_mul, mul_one]
    have h6 := (setIntegral_mono_set ((hd.comp ht).continuousOn.integrableOn_compact hB)
      (.of_forall fun p => mul_nonneg hr0.le (abs_nonneg _))
        (hAB.trans interior_subset).eventuallyLE).trans (h2.trans_le (hm.trans (le_abs_self E)))
    have h7 := mul_le_mul_of_nonneg_left (add_le_add_right h6 V) (by linarith : 0 ≤ C)
    exact h7.trans (by linarith)
  · rw [← h3]
    refine setIntegral_congr_fun hB.measurableSet fun p _ => Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (· ^ 2) (deriv_comp_add_const (fun s => (z s).1 p.2 k) s p.1)

end SeibergWitten.MovingPath
