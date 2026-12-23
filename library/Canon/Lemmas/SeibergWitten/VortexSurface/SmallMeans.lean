/-
Small square means of variations from estimates on the pieces of a cover.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.RoughSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinPiece

/-!
# Small square means from pieces of different size

A small variation that nearly solves the linearised Seiberg-Witten equations is small in square mean
if this holds near the supports of the functions of a partition, where finitely many of these sets
meet and the sum of their lengths is bounded.

## Main result

* `SeibergWitten.VortexSurface.exists_hasSmallMeans_of_local`
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The estimate on one piece, squared. -/
private theorem sq_le_of_piece {K l δ B x y z m : ℝ} (hK : 1 ≤ K) (hl : 0 < l) (hl1 : l ≤ 1)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hm : 0 ≤ m)
    (h : m ≤ K * (4 * K ^ 2 * δ * √(l * B) + l * (x / l + y + z) / (4 * K ^ 2))) :
    m ^ 2 ≤ 32 * K ^ 6 * δ ^ 2 * B * l + 3 / (8 * K ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h1 : l * (x / l + y + z) = x + l * y + l * z := by field_simp
  have h2 := Real.sq_sqrt (mul_nonneg hl.le hB)
  have h3 : (x + l * y + l * z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h4 := mul_le_of_le_one_left hy hl1
    have h5 := mul_le_of_le_one_left hz hl1
    refine (pow_le_pow_left₀ (by positivity) (show _ ≤ x + y + z by linarith) 2).trans ?_
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  rw [h1] at h
  calc m ^ 2 ≤ (K * (4 * K ^ 2 * δ * √(l * B) + (x + l * y + l * z) / (4 * K ^ 2))) ^ 2 :=
        pow_le_pow_left₀ hm h 2
    _ ≤ K ^ 2 * (2 * ((4 * K ^ 2 * δ * √(l * B)) ^ 2 +
          ((x + l * y + l * z) / (4 * K ^ 2)) ^ 2)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left add_sq_le (sq_nonneg K)
    _ = 32 * K ^ 6 * δ ^ 2 * B * l + 1 / (8 * K ^ 2) * (x + l * y + l * z) ^ 2 := by
        rw [mul_pow _ (√_), h2]
        field_simp
        ring
    _ ≤ 32 * K ^ 6 * δ ^ 2 * B * l + 1 / (8 * K ^ 2) * (3 * (x ^ 2 + y ^ 2 + z ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- The sum of the estimates on all pieces. -/
private theorem le_of_sq_le {K δ B R x : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : x ^ 2 ≤ 32 * K ^ 6 * δ ^ 2 * B * K + 3 / (8 * K ^ 2) * (K * (x ^ 2 + 2 * R ^ 2))) :
    x ≤ 8 * K ^ 4 * (δ * √B + R) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have h1 : 3 / (8 * K ^ 2) * (K * (x ^ 2 + 2 * R ^ 2)) ≤ 1 / 2 * (x ^ 2 + 2 * R ^ 2) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 := Real.sq_sqrt hB
  have h3 : 0 ≤ δ * √B * R := by positivity
  have h4 : (1 : ℝ) ≤ K ^ 7 := one_le_pow₀ hK
  have h5 : K ^ 7 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
  refine le_of_sq_le_sq (a := x) ?_ (by positivity)
  have h6 : (8 * K ^ 4 * (δ * √B + R)) ^ 2 =
      64 * (K ^ 8 * (δ ^ 2 * √B ^ 2)) + 128 * (K ^ 8 * (δ * √B * R)) + 64 * (K ^ 8 * R ^ 2) := by
    ring
  rw [h6, h2]
  linarith [mul_le_mul_of_nonneg_right h5 (mul_nonneg (sq_nonneg δ) hB), sq_nonneg R,
    mul_le_mul_of_nonneg_right (h4.trans h5) (sq_nonneg R), mul_nonneg (pow_nonneg hK0.le 8) h3]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

section

variable {F ι : Type*} [NormedAddCommGroup F] [Fintype ι] {f : ℝ → Y → F}

include he

/-- Square means on sets of which at most `K` meet. -/
private theorem sum_meanOn_sq_le {T : ι → Set (ℝ × Y)} (hT : ∀ i, IsClosed (T i)) {K : ℝ}
    (hK : ∀ p, ({i | p ∈ T i}.ncard : ℝ) ≤ K) (hf : IsCompactPath f) :
    ∑ i, meanOn e (T i) f ^ 2 ≤ K * pathMean e f ^ 2 := by
  have h1 := (hf.memLp he 2).integrable_norm_pow two_ne_zero
  have h2 (i) : meanOn e (T i) f ^ 2 = ∫ p, (T i).indicator (fun p => ‖f p.1 p.2‖ ^ 2) p
      ∂(volume.prod (frameVolume e)) := by
    rw [meanOn, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      integral_indicator (hT i).measurableSet]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← integral_finsetSum _ fun i _ =>
    h1.indicator (hT i).measurableSet, pathMean, Real.sq_sqrt (integral_nonneg fun _ =>
      sq_nonneg _), ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => h1.indicator (hT i).measurableSet)
    (h1.const_mul K) fun p => ?_
  classical
  have h3 : ∑ i, (T i).indicator (fun p => ‖f p.1 p.2‖ ^ 2) p =
      {i | p ∈ T i}.ncard * ‖f p.1 p.2‖ ^ 2 := by
    simp only [indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, ncard_eq_toFinset_card', toFinset_ofPred]
  exact h3.trans_le (mul_le_mul_of_nonneg_right (hK p) (sq_nonneg _))

/-- The square mean is that of the products with the functions of a partition. -/
private theorem pathMean_sq_eq_sum [NormedSpace ℝ F] {ξ : ι → ℝ → Y → ℝ}
    (hξ : ∀ i, Continuous fun p : ℝ × Y => ξ i p.1 p.2) (h1 : ∀ t y, ∑ i, ξ i t y ^ 2 = 1)
    (hf : IsCompactPath f) :
    pathMean e f ^ 2 = ∑ i, pathMean e (fun t y => ξ i t y • f t y) ^ 2 := by
  have h2 (i) : IsCompactPath fun t y => ξ i t y • f t y :=
    hf.of_eq_zero ((hξ i).smul hf.1) fun t y h => by rw [h, smul_zero]
  simp only [pathMean, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rw [← integral_finsetSum _ fun i _ => ((h2 i).memLp he 2).integrable_norm_pow two_ne_zero]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Finset.sum_mul, h1, one_mul]

/-- The sum of the estimates on all pieces, for functions `f`, `g` and `h`. -/
private theorem pathMean_le_of_pieces [NormedSpace ℝ F] {g h : ℝ → Y → F} (hf : IsCompactPath f)
    (hg : IsCompactPath g) (hh : IsCompactPath h) {ξ : ι → ℝ → Y → ℝ} {l : ι → ℝ} {K δ R : ℝ}
    (hK : 1 ≤ K) (hδ : 0 ≤ δ) (hξ : ∀ i, Continuous fun p : ℝ × Y => ξ i p.1 p.2)
    (hl : ∀ i, 0 < l i ∧ l i ≤ 1) (hlK : ∑ i, l i ≤ K) (h1 : ∀ t y, ∑ i, ξ i t y ^ 2 = 1)
    {T : ι → Set (ℝ × Y)} (hT : ∀ i, IsClosed (T i)) (hTK : ∀ p, ({i | p ∈ T i}.ncard : ℝ) ≤ K)
    {B : ℝ} (hB : 0 ≤ B) (hgR : pathMean e g ≤ R) (hhR : pathMean e h ≤ R)
    (H : ∀ i R', meanOn e (T i) f ≤ l i * R' → meanOn e (T i) g ≤ R' → meanOn e (T i) h ≤ R' →
      pathMean e (fun t y => ξ i t y • f t y) ≤
        K * (4 * K ^ 2 * δ * √(l i * B) + l i * R' / (4 * K ^ 2))) :
    pathMean e f ≤ 8 * K ^ 4 * (δ * √B + R) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine le_of_sq_le hK hδ hB ((Real.sqrt_nonneg _).trans hgR) ?_
  have h2 (i) := sq_le_of_piece (x := meanOn e (T i) f) (y := meanOn e (T i) g)
    (z := meanOn e (T i) h) hK (hl i).1 (hl i).2 hB (meanOn_nonneg _) (meanOn_nonneg _)
    (meanOn_nonneg _) (Real.sqrt_nonneg _) (H i _ ?_ ?_ ?_)
  · calc pathMean e f ^ 2 = ∑ i, pathMean e (fun t y => ξ i t y • f t y) ^ 2 :=
          pathMean_sq_eq_sum (he := he) hξ h1 hf
      _ ≤ _ := Finset.sum_le_sum fun i _ => h2 i
      _ = 32 * K ^ 6 * δ ^ 2 * B * ∑ i, l i + 3 / (8 * K ^ 2) *
          (∑ i, meanOn e (T i) f ^ 2 + ∑ i, meanOn e (T i) g ^ 2 + ∑ i, meanOn e (T i) h ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
      _ ≤ 32 * K ^ 6 * δ ^ 2 * B * K + 3 / (8 * K ^ 2) *
          (K * pathMean e f ^ 2 + K * R ^ 2 + K * R ^ 2) := by
        have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgR 2
        have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhR 2
        have h6 := sum_meanOn_sq_le (he := he) hT hTK hf
        have h7 := (sum_meanOn_sq_le (he := he) hT hTK hg).trans
          (mul_le_mul_of_nonneg_left h3 hK0.le)
        have h8 := (sum_meanOn_sq_le (he := he) hT hTK hh).trans
          (mul_le_mul_of_nonneg_left h4 hK0.le)
        gcongr
      _ = _ := by ring
  · obtain ⟨hl0, -⟩ := hl i
    rw [mul_add, mul_add, mul_div_cancel₀ _ hl0.ne']
    have := mul_nonneg hl0.le (meanOn_nonneg (e := e) (T := T i) g)
    have := mul_nonneg hl0.le (meanOn_nonneg (e := e) (T := T i) h)
    linarith
  · have := div_nonneg (meanOn_nonneg (e := e) (T := T i) f) (hl i).1.le
    linarith [meanOn_nonneg (e := e) (T := T i) h]
  · have := div_nonneg (meanOn_nonneg (e := e) (T := T i) f) (hl i).1.le
    linarith [meanOn_nonneg (e := e) (T := T i) g]

end

variable [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Small square means** from estimates on pieces, of which finitely many meet. -/
theorem exists_hasSmallMeans_of_local {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, ∀ (Λ : ℝ → Y → ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) {ι : Type} [Fintype ι] (ξ : ι → ℝ → Y → ℝ) (l : ι → ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
    (∀ i, Continuous fun p : ℝ × Y => ξ i p.1 p.2) → (∀ i, 0 < l i ∧ l i ≤ 1) → ∑ i, l i ≤ K →
    (∀ t y, ∑ i, ξ i t y ^ 2 = 1) →
    (∀ p, ({i | p ∈ tsupport fun p : ℝ × Y => ξ i p.1 p.2}.ncard : ℝ) ≤ K) →
    (∀ i, HasLocalMeans he u K (l i) (ξ i) Λ A φ) → HasSmallMeans he u C Λ A φ := by
  refine ⟨8 * K ^ 4, fun Λ A φ ι _ ξ l hA hφ hξ hl hlK hξ1 hξK h b V δ R hb hb0 hV hδ hCδ hVΛ hR₁
    hR₂ => ?_⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hKδ : K * δ ≤ 1 := (mul_le_mul_of_nonneg_right ((le_self_pow₀ hK four_ne_zero).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))) hδ).trans hCδ
  have hD : Continuous fun p : ℝ × Y => pathHessian he u 1 A φ V p.1 p.2 +
      pathQuadratic (direction he u p.2) (V p.1 p.2) (V p.1 p.2) :=
    (contMDiff_pathHessian hu hu0 hA hφ hV 1).continuous.add (continuous_pathQuadratic_self.comp
      (f := fun p : ℝ × Y => (direction he u p.2, V p.1 p.2))
        (((contMDiff_direction he u hu hu0).continuous.comp continuous_snd).prodMk hV.continuous))
  have h1 := hb0.isCompactPath_smul hb.continuous hV.continuous
  have h2 := hb0.deriv.isCompactPath_smul (hb.continuous_deriv (by simp)) hV.continuous
  have h3 := hb0.isCompactPath_smul (f := fun t y => pathHessian he u 1 A φ V t y +
    pathQuadratic (direction he u y) (V t y) (V t y)) hb.continuous hD
  refine pathMean_le_of_pieces (he := he) h1 h2 h3 hK hδ hξ hl hlK hξ1
    (fun i => isClosed_tsupport _) hξK (integral_nonneg fun _ => by positivity) hR₁ hR₂
    fun i R' h4 h5 h6 => ?_
  simpa only [mul_smul] using h i b V δ R' (4 * K ^ 2) hb hb0 hV hδ hKδ (by nlinarith) hVΛ h4 h5 h6

end SeibergWitten.VortexSurface
