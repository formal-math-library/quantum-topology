/-
Covers of the product of the line with a three-manifold by pieces of different size.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean

/-!
# Pieces of different size

We compare square means on the product of the line with a closed three-manifold with those on pieces
of different size, if each point belongs to few pieces only and pieces that meet have comparable
size.

## Main definitions

* `SeibergWitten.VortexSurface.IsScaledCover`: the pieces.
* `SeibergWitten.VortexSurface.lengthWeight`: the square of the inverse of their size.

## Main results

They are in the namespace `SeibergWitten.VortexSurface.IsScaledCover`.

* `sum_meanOn_sq_le`: sums of squares over the pieces.
* `pathFour_sq_le`: norms with exponent four.
* `abs_integral_lengthWeight_le`, `sum_meanOn_div_le`: products with the weight.
* `sqrt_sum_add_le`: two fields that differ by a multiple of a third one.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Integrals over sets such that each point belongs to few of them. -/
theorem sum_setIntegral_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι]
    {T : ι → Set X} (hT : ∀ i, MeasurableSet (T i)) {K : ℝ}
    (hK : ∀ x, ({i | x ∈ T i}.ncard : ℝ) ≤ K) {g : X → ℝ} (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) : ∑ i, ∫ x in T i, g x ∂μ ≤ K * ∫ x, g x ∂μ := by
  classical
  have h1 (i : ι) := hg.indicator (hT i)
  simp only [← integral_indicator (hT _)]
  rw [← integral_finsetSum _ fun i _ => h1 i, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => h1 i) (hg.const_mul K) fun x => ?_
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right (hK x) (hg0 x))
  simp only [indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ncard_eq_toFinset_card', toFinset_ofPred]

private theorem isCompactPath_sq {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    {f : ℝ → Y → E} (hf : IsCompactPath f) : IsCompactPath fun t y => ‖f t y‖ ^ 2 :=
  hf.of_eq_zero (hf.1.norm.pow 2) fun t y h => by simp [h]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Functions `ξ i` on the product with the line whose squares have the sum one. Each point belongs
to the supports of at most `K` of them, and the lengths `l i` are comparable if the supports meet.
-/
structure IsScaledCover {ι : Type*} [Fintype ι] (K : ℝ) (ξ : ι → ℝ → Y → ℝ) (l : ι → ℝ) :
    Prop where
  one_le : 1 ≤ K
  contMDiff (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => ξ i p.1 p.2
  length_mem (i : ι) : l i ∈ Ioc 0 1
  sum_sq (t : ℝ) (y : Y) : ∑ i, ξ i t y ^ 2 = 1
  ncard_le (p : ℝ × Y) : ({i | p ∈ tsupport fun p : ℝ × Y => ξ i p.1 p.2}.ncard : ℝ) ≤ K
  length_le (p : ℝ × Y) (i j : ι) (hi : p ∈ tsupport fun p : ℝ × Y => ξ i p.1 p.2)
    (hj : p ∈ tsupport fun p : ℝ × Y => ξ j p.1 p.2) : l i ≤ K * l j

variable {ι : Type*} [Fintype ι] {K : ℝ} {ξ : ι → ℝ → Y → ℝ} {l : ι → ℝ}

/-- The square of the inverse of the length, as a function on the product. -/
def lengthWeight (ξ : ι → ℝ → Y → ℝ) (l : ι → ℝ) (t : ℝ) (y : Y) : ℝ :=
  ∑ i, (ξ i t y / l i) ^ 2

namespace IsScaledCover

variable (h : IsScaledCover K ξ l)

include h

theorem abs_le_one (i : ι) (t : ℝ) (y : Y) : |ξ i t y| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  rw [← sq, ← h.sum_sq t y]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (ξ i t y)) (Finset.mem_univ i)

theorem contMDiff_lengthWeight :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => lengthWeight ξ l p.1 p.2 :=
  contMDiff_finsetSum fun i _ => ((h.contMDiff i).div_const _).pow 2

theorem isTestField_lengthWeight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × Y)} {f : ℝ → Y → E} (hf : IsTestField Ω f) :
    IsTestField Ω fun t y => lengthWeight ξ l t y • f t y :=
  hf.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip h.contMDiff_lengthWeight

theorem one_le_lengthWeight {i : ι} {t : ℝ} {y : Y}
    (hi : (t, y) ∈ tsupport fun p : ℝ × Y => ξ i p.1 p.2) :
    1 ≤ (K * l i) ^ 2 * lengthWeight ξ l t y := by
  rw [lengthWeight, Finset.mul_sum, ← h.sum_sq t y]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne (ξ j t y) 0 with h0 | h0
  · simp [h0]
  · have h1 := h.length_le (t, y) j i (subset_tsupport _ h0) hi
    have h2 := (h.length_mem j).1
    have h3 := pow_le_pow_left₀ h2.le h1 2
    rw [div_pow, mul_div_left_comm]
    refine le_mul_of_one_le_right (sq_nonneg _) ((one_le_div (by positivity)).2 h3)

theorem lengthWeight_le {i : ι} {t : ℝ} {y : Y}
    (hi : (t, y) ∈ tsupport fun p : ℝ × Y => ξ i p.1 p.2) :
    l i ^ 2 * lengthWeight ξ l t y ≤ K ^ 2 := by
  rw [lengthWeight, Finset.mul_sum, ← mul_one (K ^ 2), ← h.sum_sq t y, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne (ξ j t y) 0 with h0 | h0
  · simp [h0]
  · have h1 := h.length_le (t, y) i j hi (subset_tsupport _ h0)
    have h2 := (h.length_mem j).1
    have h3 := pow_le_pow_left₀ (h.length_mem i).1.le h1 2
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    rw [mul_pow] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (ξ j t y))
    linarith

end IsScaledCover

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

include he

/-- Functions that are bounded by another one on the set. -/
theorem IsCompactPath.meanOn_le_mul_of_mem {T : Set (ℝ × Y)} (hT : MeasurableSet T)
    {f : ℝ → Y → E} {g : ℝ → Y → F} (hg : IsCompactPath g) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t y, (t, y) ∈ T → ‖f t y‖ ≤ c * ‖g t y‖) : meanOn e T f ≤ c * meanOn e T g := by
  rw [meanOn, meanOn, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun p => by positivity)
    ((((hg.memLp he 2).restrict T).integrable_norm_pow two_ne_zero).const_mul _)
    ((ae_restrict_iff' hT).2 (.of_forall fun p hp => ?_)))
  exact (pow_le_pow_left₀ (norm_nonneg _) (h p.1 p.2 hp) 2).trans_eq (mul_pow _ _ _)

/-- The norm with exponent four on an interval, as that of the square. -/
private theorem windowFour_sq_eq {f : ℝ → Y → E} (hf : IsCompactPath f) (s : ℝ) :
    windowFour e f s ^ 2 = lpNorm (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) 2
      ((volume.prod (frameVolume e)).restrict (Icc s (s + 1) ×ˢ univ)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    (((isCompactPath_sq hf).memLp he 2).restrict _).aestronglyMeasurable, windowFour,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_eq_rpow]
  norm_num [← pow_mul]

namespace IsScaledCover

variable (h : IsScaledCover K ξ l)

include h

/-- The square means on the pieces. -/
theorem sum_meanOn_sq_le {f : ℝ → Y → E} (hf : IsCompactPath f) :
    ∑ i, meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) f ^ 2 ≤ K * pathMean e f ^ 2 := by
  have h1 := sum_setIntegral_le (fun i => (isClosed_tsupport fun p : ℝ × Y => ξ i p.1 p.2
    ).measurableSet) h.ncard_le ((hf.memLp he 2).integrable_norm_pow two_ne_zero)
    fun p => sq_nonneg ‖f p.1 p.2‖
  rw [pathMean, Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _)]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le h1
  exact Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _)

/-- The product of two functions, with the square of the inverse of the length as a weight. -/
theorem abs_integral_lengthWeight_le [InnerProductSpace ℝ E] {f g : ℝ → Y → E}
    (hf : IsCompactPath f) (hg : IsCompactPath g) :
    |∫ p : ℝ × Y, ⟪lengthWeight ξ l p.1 p.2 • f p.1 p.2, g p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| ≤
      √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) f / l i) ^ 2) *
        √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) g / l i) ^ 2) := by
  have h1 (i : ι) {f : ℝ → Y → E} (hf : IsCompactPath f) :
      IsCompactPath fun t y => (ξ i t y / l i) • f t y :=
    hf.of_eq_zero (((h.contMDiff i).continuous.div_const _).smul hf.1) fun t y h => by
      rw [h, smul_zero]
  have h2 (i : ι) {f : ℝ → Y → E} (hf : IsCompactPath f) :
      pathMean e (fun t y => (ξ i t y / l i) • f t y) ≤
        meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) f / l i := by
    rw [← meanOn_eq_pathMean (T := tsupport fun p : ℝ × Y => ξ i p.1 p.2), div_eq_inv_mul]
    · refine hf.meanOn_le_mul he (inv_nonneg.2 (h.length_mem i).1.le) fun t y => ?_
      rw [norm_smul, norm_div, Real.norm_of_nonneg (h.length_mem i).1.le, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
        (inv_nonneg.2 (h.length_mem i).1.le) (h.abs_le_one i t y)) (norm_nonneg _)
    · intro t y hp
      rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => ξ i p.1 p.2) hp, zero_div,
        zero_smul]
  have h3 (p : ℝ × Y) : ⟪lengthWeight ξ l p.1 p.2 • f p.1 p.2, g p.1 p.2⟫ =
      ∑ i, ⟪(ξ i p.1 p.2 / l i) • f p.1 p.2, (ξ i p.1 p.2 / l i) • g p.1 p.2⟫ := by
    simp only [lengthWeight, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul, sq,
      mul_assoc]
  simp only [h3]
  rw [integral_finsetSum _ fun i _ => (h1 i hf).integrable_inner he (h1 i hg)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _))
  exact ((h1 i hf).abs_integral_inner_le he (h1 i hg)).trans
    (mul_le_mul (h2 i hf) (h2 i hg) (Real.sqrt_nonneg _)
      (div_nonneg (meanOn_nonneg _) (h.length_mem i).1.le))

/-- The square means on the pieces, divided by the lengths, from the product with the weight. -/
theorem sum_meanOn_div_le [InnerProductSpace ℝ E] {f : ℝ → Y → E} (hf : IsCompactPath f) :
    ∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) f / l i) ^ 2 ≤
      K ^ 3 * ∫ p : ℝ × Y, ⟪lengthWeight ξ l p.1 p.2 • f p.1 p.2, f p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) := by
  have hK := h.one_le
  have h0 (t : ℝ) (y : Y) : 0 ≤ lengthWeight ξ l t y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : IsCompactPath fun t y => √(lengthWeight ξ l t y) • f t y :=
    hf.of_eq_zero (h.contMDiff_lengthWeight.continuous.sqrt.smul hf.1) fun t y h => by
      rw [h, smul_zero]
  have h2 (p : ℝ × Y) : ‖√(lengthWeight ξ l p.1 p.2) • f p.1 p.2‖ ^ 2 =
      ⟪lengthWeight ξ l p.1 p.2 • f p.1 p.2, f p.1 p.2⟫ := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h0 _ _),
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  have h3 := mul_le_mul_of_nonneg_left (h.sum_meanOn_sq_le he h1) (sq_nonneg K)
  rw [pathMean, Real.sq_sqrt (integral_nonneg fun p => sq_nonneg _), Finset.mul_sum] at h3
  simp only [h2] at h3
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h3.trans_eq (by ring))
  have h4 := (h.length_mem i).1
  rw [← mul_pow]
  refine pow_le_pow_left₀ (div_nonneg (meanOn_nonneg _) h4.le) ?_ 2
  rw [div_le_iff₀ h4, mul_right_comm]
  refine h1.meanOn_le_mul_of_mem he (isClosed_tsupport _).measurableSet (by positivity)
    fun t y hp => ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ K * l i), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.one_le_sqrt.2 (h.one_le_lengthWeight hp)

/-- The square means on one piece, with the weight. -/
theorem meanOn_lengthWeight_le {f : ℝ → Y → E} [NormedSpace ℝ E] (hf : IsCompactPath f) (i : ι) :
    l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
      (fun t y => lengthWeight ξ l t y • f t y) ≤
      K ^ 2 * (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) f / l i) := by
  have h0 (t : ℝ) (y : Y) : 0 ≤ lengthWeight ξ l t y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 := (h.length_mem i).1
  rw [← le_div_iff₀' h4]
  refine (hf.meanOn_le_mul_of_mem he (isClosed_tsupport _).measurableSet (c := K ^ 2 / l i ^ 2)
    (by positivity) fun t y hp => ?_).trans_eq (by ring)
  rw [norm_smul, Real.norm_of_nonneg (h0 t y)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [le_div_iff₀' (by positivity)]
  exact h.lengthWeight_le hp

/-- Norms with exponent four from those on the pieces. -/
theorem pathFour_sq_le [NormedSpace ℝ E] {f : ℝ → Y → E} (hf : IsCompactPath f) :
    pathFour e f ^ 2 ≤ ∑ i, pathFour e (fun t y => ξ i t y • f t y) ^ 2 := by
  have h1 (i : ι) : IsCompactPath fun t y => ξ i t y • f t y :=
    hf.of_eq_zero ((h.contMDiff i).continuous.smul hf.1) fun t y h => by rw [h, smul_zero]
  have h2 (i : ι) : Integrable fun s => windowFour e (fun t y => ξ i t y • f t y) s ^ 2 :=
    (((h1 i).continuous_windowFour he).1.pow 2).integrable_of_hasCompactSupport
      (((h1 i).continuous_windowFour he).2.comp_left (zero_pow two_ne_zero))
  have h3 (f : ℝ → Y → E) : pathFour e f ^ 2 = ∫ s, windowFour e f s ^ 2 :=
    Real.sq_sqrt (integral_nonneg fun s => sq_nonneg _)
  simp only [h3]
  rw [← integral_finsetSum _ fun i _ => h2 i]
  refine integral_mono_of_nonneg (.of_forall fun s => sq_nonneg _)
    (integrable_finsetSum _ fun i _ => h2 i) (.of_forall fun s => ?_)
  simp only [windowFour_sq_eq he hf, windowFour_sq_eq he (h1 _)]
  refine Eq.trans_le ?_ (lpNorm_sum_le (fun i _ => ?_) one_le_two)
  · refine congrArg (lpNorm · 2 _) (funext fun p => ?_)
    simp only [Finset.sum_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.sum_mul]
    rw [h.sum_sq, one_mul]
  · exact ((isCompactPath_sq (h1 i)).memLp he 2).restrict _

/-- The square means of `U` and `L` on the pieces, if `L` is near the product of `F` and the weight.
-/
theorem sqrt_sum_add_le [NormedSpace ℝ E] {a : ℝ} {F U L : ℝ → Y → E} (hF : IsCompactPath F)
    (hU : IsCompactPath U) (hL : IsCompactPath L)
    (ha : a = √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) F / l i) ^ 2))
    (hU1 : pathMean e U ≤ 2 * K * a)
    (hU2 : pathMean e (fun t y => L t y - lengthWeight ξ l t y • F t y) ≤ 2 * K * a) :
    √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U +
      l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) L) ^ 2) ≤ 6 * K ^ 2 * a := by
  have hK := h.one_le
  have ha0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have hW : IsCompactPath fun t y => lengthWeight ξ l t y • F t y :=
    hF.of_eq_zero (h.contMDiff_lengthWeight.continuous.smul hF.1) fun t y h => by rw [h, smul_zero]
  have k1 := (h.sum_meanOn_sq_le he hU).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pathMean_nonneg _) hU1 2) (by linarith))
  have k2 := (h.sum_meanOn_sq_le he (hL.sub hW)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pathMean_nonneg _) hU2 2) (by linarith))
  have k3 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (meanOn e
    (tsupport fun p : ℝ × Y => ξ i p.1 p.2) F / l i))
  rw [← ha] at k3
  have k4 (i : ι) : (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U +
      l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) L) ^ 2 ≤
        3 * (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U ^ 2 +
          meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
            (fun t y => L t y - lengthWeight ξ l t y • F t y) ^ 2 +
          K ^ 4 * (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) F / l i) ^ 2) := by
    obtain ⟨hi0, hi1⟩ := h.length_mem i
    have m1 := (hL.sub hW).meanOn_le_add he hW (T := tsupport fun p : ℝ × Y => ξ i p.1 p.2)
      zero_le_one zero_le_one (h := L) fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_sub_add _ _
    have m2 := h.meanOn_lengthWeight_le he hF i
    have m3 := mul_le_mul_of_nonneg_left m1 hi0.le
    obtain ⟨p, hp⟩ : ∃ p, p = meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2)
      (fun t y => L t y - lengthWeight ξ l t y • F t y) := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) F / l i := ⟨_, rfl⟩
    have m4 := mul_le_of_le_one_left (hq ▸ meanOn_nonneg _ : 0 ≤ q) hi1
    have m5 : 0 ≤ l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) L :=
      mul_nonneg hi0.le (meanOn_nonneg _)
    have m6 : 0 ≤ p := hp ▸ meanOn_nonneg _
    rw [← hp, ← hq, ← hx]
    rw [← hq, one_mul, one_mul, mul_add] at m3
    rw [← hx] at m2
    refine (pow_le_pow_left₀ (add_nonneg m6 m5) (add_le_add_right (m3.trans (add_le_add m4 m2)) p)
      2).trans ?_
    linarith [sq_nonneg (p - q), sq_nonneg (p - K ^ 2 * x), sq_nonneg (q - K ^ 2 * x)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun i _ => k4 i).trans ?_⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← k3]
  have k5 : K ^ 3 * a ^ 2 ≤ K ^ 4 * a ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (sq_nonneg a)
  linarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ K) 4) (sq_nonneg a)]

/-- The square means of two functions on the pieces. -/
theorem sqrt_sum_length_le {U L : ℝ → Y → E} (hU : IsCompactPath U) (hL : IsCompactPath L) :
    √(∑ i, (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U +
      l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) L) ^ 2) ≤
        2 * K * (pathMean e U + pathMean e L) := by
  have hK := h.one_le
  have i1 := pathMean_nonneg (e := e) U
  have i2 := pathMean_nonneg (e := e) L
  have k1 (i : ι) : (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U +
      l i * meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) L) ^ 2 ≤
        2 * (meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) U ^ 2 +
          meanOn e (tsupport fun p : ℝ × Y => ξ i p.1 p.2) L ^ 2) := by
    have j1 := meanOn_nonneg (e := e) (T := tsupport fun p : ℝ × Y => ξ i p.1 p.2) U
    have j2 := meanOn_nonneg (e := e) (T := tsupport fun p : ℝ × Y => ξ i p.1 p.2) L
    refine (pow_le_pow_left₀ (add_nonneg j1 (mul_nonneg (h.length_mem i).1.le j2))
      (add_le_add_right (mul_le_of_le_one_left j2 (h.length_mem i).2) _) 2).trans add_sq_le
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun i _ => k1 i).trans ?_⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have k2 := h.sum_meanOn_sq_le he hU
  have k3 := h.sum_meanOn_sq_le he hL
  have k4 := mul_le_mul_of_nonneg_right (by nlinarith : K ≤ K ^ 2)
    (sq_nonneg (pathMean e U + pathMean e L))
  have k5 : 0 ≤ K * (pathMean e U * pathMean e L) := by positivity
  nlinarith

end IsScaledCover

end SeibergWitten.VortexSurface
