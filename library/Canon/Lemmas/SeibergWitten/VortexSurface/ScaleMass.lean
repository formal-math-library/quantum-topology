/-
Where the zeros of a vortex force functions to be small.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The local scale bounds the mass of functions

Let `Λ` be a large function on the product of the line with a closed framed three-manifold, for
example the inverse of the local scale of a vortex, and `b` the length of the spinor. If `b` is
comparable with `Λ` at the points farther than `ε / Λ` from the zeros of a section, then the norm
of `Λ f` in mean square is bounded by those of the gradient of `f` and of `b f`, for every test
function `f`.

## Main results

* `SeibergWitten.VortexSurface.exists_pathMean_mul_sq_le`: from fields with large divergence.
* `SeibergWitten.VortexSurface.exists_pathMean_mul_sq_le_of_zeros`: near the zeros of a section.
* `SeibergWitten.VortexSurface.exists_pathMean_mul_sq_le_of_cover`: from the parts of a cover.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A field that is the identity near zero, and zero far from there. -/
private theorem exists_cutOff_id (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {ε : ℝ} (hε : 0 < ε) : ∃ (H : W → W) (M : ℝ), ContDiff ℝ ∞ H ∧
      (∀ x, ‖H x‖ ≤ M ∧ ‖fderiv ℝ H x‖ ≤ M) ∧
      (∀ x, ‖x‖ ≤ ε → H x = x ∧ fderiv ℝ H x = .id ℝ W) ∧
      ∀ x, 4 * ε ≤ ‖x‖ → H x = 0 ∧ fderiv ℝ H x = 0 := by
  let B : ContDiffBump (0 : W) := ⟨2 * ε, 3 * ε, by positivity, by linarith⟩
  have h1 : ContDiff ℝ ∞ fun x : W => B x • x := B.contDiff.smul contDiff_id
  have h2 : HasCompactSupport fun x : W => B x • x := B.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := h2.exists_bound_of_continuous h1.continuous
  obtain ⟨M', hM'⟩ := (h2.fderiv ℝ).exists_bound_of_continuous (h1.continuous_fderiv (by simp))
  refine ⟨_, max M M', h1, fun x => ⟨(hM x).trans (le_max_left _ _),
    (hM' x).trans (le_max_right _ _)⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have h3 : (fun x : W => B x • x) =ᶠ[𝓝 x] id := by
      filter_upwards [Metric.ball_mem_nhds x hε] with z hz
      rw [B.one_of_mem_closedBall, one_smul, id]
      rw [mem_closedBall_zero_iff]
      linarith [norm_sub_norm_le z x, mem_ball_iff_norm.1 hz]
    exact ⟨h3.eq_of_nhds, h3.fderiv_eq.trans fderiv_id⟩
  · have h3 : (fun x : W => B x • x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds x hε] with z hz
      rw [B.zero_of_le_dist, zero_smul]
      rw [dist_zero_right]
      linarith [norm_sub_norm_le x z, mem_ball_iff_norm'.1 hz]
    exact ⟨h3.eq_of_nhds, h3.fderiv_eq.trans (fderiv_const_apply _)⟩

section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {K L M ε l : ℝ} {s a a' h : W}

private theorem abs_inner_le_mul {a b : W} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    |⟪a, b⟫| ≤ A * B :=
  (abs_real_inner_le_norm a b).trans (mul_le_mul ha hb (norm_nonneg b) ((norm_nonneg a).trans ha))

/-- The divergence near the zeros. -/
private theorem le_divergence (hl : 0 ≤ l) (hK : 1 ≤ K) (hs : ‖l • s‖ ≤ ε) (hL : |L| ≤ K * l ^ 2)
    (ha : ‖a‖ ≤ K) (ha' : ‖a'‖ ≤ K * l) : l ^ 2 * ‖a‖ ^ 2 - 3 * K ^ 2 * ε * l ^ 2 ≤
      L * ⟪l • s, a⟫ + l * (⟪L • s + l • a, a⟫ + ⟪l • s, a'⟫) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hs
  have h1 := (abs_le.1 (abs_inner_le_mul hs ha')).1
  have h2 := (abs_le.1 ((abs_mul L _).trans_le (mul_le_mul hL (abs_inner_le_mul hs ha)
    (abs_nonneg _) (by positivity)))).1
  have h3 : K * (ε * l ^ 2) ≤ K ^ 2 * (ε * l ^ 2) := by
    rw [sq K, mul_assoc K K]
    exact le_mul_of_one_le_left (by positivity) hK
  have h4 := mul_le_mul_of_nonneg_left h1 hl
  have h5 (r : ℝ) (z : W) : ⟪r • z, a⟫ = r * ⟪z, a⟫ := real_inner_smul_left z a r
  rw [h5] at h2
  rw [inner_add_left, h5, h5 L, h5 l a, real_inner_self_eq_norm_sq]
  linarith

/-- The divergence is bounded. -/
private theorem abs_divergence_le {A : W →L[ℝ] W} (hl : 0 ≤ l) (hK : 0 ≤ K) (hs : ‖l • s‖ ≤ 4 * ε)
    (hL : |L| ≤ K * l ^ 2) (ha : ‖a‖ ≤ K) (ha' : ‖a'‖ ≤ K * l) (hh : ‖h‖ ≤ M) (hA : ‖A‖ ≤ M) :
    |L * ⟪h, a⟫ + l * (⟪A (L • s + l • a), a⟫ + ⟪h, a'⟫)| ≤
      (K ^ 2 * M + M * (4 * ε * K + K) * K + M * K) * l ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg h).trans hh
  have hε : 0 ≤ 4 * ε := (norm_nonneg _).trans hs
  have h1 : |L * ⟪h, a⟫| ≤ K * l ^ 2 * (M * K) := (abs_mul L _).trans_le
    (mul_le_mul hL (abs_inner_le_mul hh ha) (abs_nonneg _) (by positivity))
  have h2 : l * ‖L • s + l • a‖ ≤ (4 * ε * K + K) * l ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left (norm_add_le (L • s) (l • a)) hl
    have h4 := mul_le_mul hL hs (norm_nonneg _) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left ha (sq_nonneg l)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hl] at h3
    rw [norm_smul, Real.norm_of_nonneg hl] at h4
    linarith
  have h3 : |l * ⟪A (L • s + l • a), a⟫| ≤ M * ((4 * ε * K + K) * l ^ 2) * K := by
    have h4 := mul_le_mul_of_nonneg_left (abs_inner_le_mul ((A.le_opNorm (L • s + l • a)).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) ha) hl
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM) hK
    rw [abs_mul, abs_of_nonneg hl]
    linarith
  have h4 : |l * ⟪h, a'⟫| ≤ l * (M * (K * l)) := by
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left (abs_inner_le_mul hh ha') hl
  rw [mul_add]
  have h5 := (abs_add_le (L * ⟪h, a⟫) (l * ⟪A (L • s + l • a), a⟫ + l * ⟪h, a'⟫)).trans
    (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h3 h4)))
  linarith

end

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- **Functions are not concentrated where `b` is small** if the divergence of some field is large
there. -/
theorem exists_pathMean_mul_sq_le : ∃ C, 0 ≤ C ∧ ∀ (K : ℝ) (Ω : Set (ℝ × Y)) (Λ b : ℝ → Y → ℝ)
    (Z : Fin 4 → ℝ → Y → ℝ), 1 ≤ K →
    (∀ t y, (t, y) ∈ Ω → ContinuousAt (fun p : ℝ × Y => Λ p.1 p.2) (t, y) ∧
      ContinuousAt (fun p : ℝ × Y => b p.1 p.2) (t, y) ∧ C * K ≤ Λ t y ∧
      (∀ i, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => Z i p.1 p.2) (t, y) ∧
        |Z i t y| ≤ K * Λ t y) ∧
      Λ t y ^ 2 ≤ K * b t y ^ 2 + ∑ i, pathDeriv e (Z i) t y (unit i)) →
    ∀ f : ℝ → Y → ℝ, IsTestField Ω f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
      32 * K ^ 2 * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
        pathMean e (fun t y => b t y * f t y) ^ 2) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_pathDeriv_le he
  refine ⟨16 * C + 1, by positivity, fun K Ω Λ b Z hK hΩ f hf => ?_⟩
  set S := tsupport fun p : ℝ × Y => f p.1 p.2
  have hf' {t : ℝ} {y : Y} (hp : (t, y) ∉ S) : f t y = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) hp
  set g : Fin 4 → ℝ → Y → ℝ := fun i t y => f t y * (f t y * Z i t y) with hg
  have hgS (i : Fin 4) : tsupport (fun p : ℝ × Y => g i p.1 p.2) ⊆ S :=
    closure_mono fun p hp h => hp (by simp only [hg]; rw [show f p.1 p.2 = 0 from h]; simp)
  have hgt (i : Fin 4) : IsTestField S (g i) :=
    ⟨contMDiff_of_tsupport fun p hp =>
      (hf.1 p).mul ((hf.1 p).mul ((hΩ p.1 p.2 (hf.2.2 (hgS i hp))).2.2.2.1 i).1),
      hf.2.1.mono' ((subset_tsupport _).trans (hgS i)), hgS i⟩
  have hdg (i : Fin 4) {t : ℝ} {y : Y} (hp : (t, y) ∈ S) : pathDeriv e (g i) t y (unit i) =
      2 * (f t y * pathDeriv e f t y (unit i) * Z i t y) +
        f t y ^ 2 * pathDeriv e (Z i) t y (unit i) := by
    have h2 := hf.1.mdifferentiableAt (x := (t, y)) (by simp)
    have h3 := ((hΩ t y (hf.2.2 hp)).2.2.2.1 i).1.mdifferentiableAt (by simp)
    have h4 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) h2 h3 (unit i)
    have h5 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) (g := fun t y => f t y * Z i t y) h2 (h2.mul h3)
      (unit i)
    simp only [ContinuousLinearMap.mul_apply'] at h4 h5
    rw [h5, h4]
    ring
  have h2 (t : ℝ) (y : Y) : (Λ t y * f t y) ^ 2 ≤ K * (b t y * f t y) ^ 2 +
      ∑ i, pathDeriv e (g i) t y (unit i) +
        2 * K * ∑ i, |Λ t y * f t y| * |pathDeriv e f t y (unit i)| := by
    by_cases hp : (t, y) ∈ S
    · obtain ⟨-, -, a1, a2, a3⟩ := hΩ t y (hf.2.2 hp)
      have a4 : 0 ≤ Λ t y := le_trans (by positivity) a1
      have a5 (i : Fin 4) : -(2 * (f t y * pathDeriv e f t y (unit i) * Z i t y)) ≤
          2 * K * (|Λ t y * f t y| * |pathDeriv e f t y (unit i)|) := by
        have a6 := mul_le_mul_of_nonneg_left (a2 i).2
          (abs_nonneg (f t y * pathDeriv e f t y (unit i)))
        rw [← abs_mul, abs_mul (f t y)] at a6
        rw [abs_mul (Λ t y), abs_of_nonneg a4]
        linarith [neg_le_abs (f t y * pathDeriv e f t y (unit i) * Z i t y)]
      have a6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a5 i
      have a7 := mul_le_mul_of_nonneg_right a3 (sq_nonneg (f t y))
      simp only [hdg _ hp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] at a6 ⊢
      rw [mul_pow, mul_pow]
      linarith
    · have h6 (i : Fin 4) : pathDeriv e (g i) t y (unit i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => pathDeriv e (g i) p.1 p.2 (unit i))
          fun h => hp (((hgt i).pathDeriv he (unit i)).2.2 h)
      simp [hf' hp, h6]
  -- integrals
  have hfc := hf.isCompactPath
  have hmul {a : ℝ → Y → ℝ}
      (ha : ∀ t y, (t, y) ∈ Ω → ContinuousAt (fun p : ℝ × Y => a p.1 p.2) (t, y)) :
      IsCompactPath fun t y => a t y * f t y := by
    refine hfc.of_eq_zero (continuous_iff_continuousAt.2 fun p => ?_) fun t y h => by
      rw [h, mul_zero]
    by_cases hp : p ∈ S
    · exact (ha p.1 p.2 (hf.2.2 hp)).mul hf.1.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      rw [show f q.1 q.2 = 0 from hq, mul_zero]
  have hΛ := hmul fun t y h => (hΩ t y h).1
  have hb := hmul fun t y h => (hΩ t y h).2.1
  have hDf (i : Fin 4) := (hf.pathDeriv he (unit i)).isCompactPath
  have i1 := (hΛ.memLp he 2).integrable_norm_pow two_ne_zero
  have i2 := (hb.memLp he 2).integrable_norm_pow two_ne_zero
  have i3 (i : Fin 4) := hΛ.integrable_norm_mul_norm he (hDf i)
  have i4 (i : Fin 4) := ((hgt i).pathDeriv he (unit i)).integrable he
  have i5 := integrable_finsetSum Finset.univ fun i _ => i4 i
  have i6 := (integrable_finsetSum Finset.univ fun i _ => i3 i).const_mul (2 * K)
  have h3 := integral_mono i1 (((i2.const_mul K).fun_add i5).fun_add i6) fun p => by
    simpa [mul_pow, sq_abs] using h2 p.1 p.2
  rw [integral_add ((i2.const_mul K).fun_add i5) i6, integral_add (i2.const_mul K) i5,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => i3 i,
    integral_finsetSum _ fun i _ => i4 i, ← pathMean_sq (e := e) fun t y => Λ t y * f t y,
    ← pathMean_sq (e := e) fun t y => b t y * f t y] at h3
  set A := pathMean e fun t y => Λ t y * f t y
  set B := pathMean e fun t y => b t y * f t y
  have h4 (i : Fin 4) : ∫ p : ℝ × Y, pathDeriv e (g i) p.1 p.2 (unit i)
      ∂(volume.prod (frameVolume e)) ≤ 1 / 16 * A ^ 2 := by
    refine (le_abs_self _).trans ((h1 (g i) i ⟨(hgt i).1, (hgt i).2.1, Set.subset_univ _⟩).trans ?_)
    rw [pathMean_sq, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (((hgt i).integrable he).abs.const_mul C) (i1.const_mul _) fun p => ?_
    by_cases hp : p ∈ S
    · obtain ⟨-, -, a1, a2, -⟩ := hΩ p.1 p.2 (hf.2.2 hp)
      have a3 : 0 ≤ Λ p.1 p.2 := le_trans (by positivity) a1
      have a4 : C * |Z i p.1 p.2| ≤ 1 / 16 * Λ p.1 p.2 ^ 2 := by
        have a5 := mul_le_mul_of_nonneg_left (a2 i).2 hC
        have a6 := mul_le_mul_of_nonneg_right a1 a3
        nlinarith [mul_nonneg (zero_le_one.trans hK) a3]
      have a5 := mul_le_mul_of_nonneg_right a4 (sq_nonneg (f p.1 p.2))
      simp only [hg, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← sq]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_pow]
      linarith
    · simp [hg, hf' hp]
  have h5 (i : Fin 4) : 2 * K * ∫ p : ℝ × Y, ‖Λ p.1 p.2 * f p.1 p.2‖ *
      ‖pathDeriv e f p.1 p.2 (unit i)‖ ∂(volume.prod (frameVolume e)) ≤
        1 / 16 * A ^ 2 + 16 * K ^ 2 * pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (hΛ.integral_norm_mul_norm_le he (hDf i))
      (by positivity)).trans ?_
    have h6 := sq_nonneg (A / 4 - 4 * K * pathMean e fun t y => pathDeriv e f t y (unit i))
    linarith
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
  have h7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h6 h7
  have h8 : K * B ^ 2 ≤ 16 * K ^ 2 * B ^ 2 := by
    have h9 := mul_le_mul_of_nonneg_right hK (mul_nonneg (zero_le_one.trans hK) (sq_nonneg B))
    nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg B)]
  push_cast at h6 h7
  linarith

/-- **Functions are not concentrated near the zeros** of a section. -/
theorem exists_pathMean_mul_sq_le_of_zeros (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {K : ℝ} (hK : 1 ≤ K) : ∃ ε > 0, ∀ K' : ℝ, ∃ C,
    ∀ (Ω : Set (ℝ × Y)) (Λ b : ℝ → Y → ℝ) (σ : ℝ → Y → W),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => Λ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ (fun p : ℝ × Y => σ p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ContinuousAt (fun p : ℝ × Y => b p.1 p.2) (t, y) ∧ C ≤ Λ t y ∧
        (∀ i, |pathDeriv e Λ t y (unit i)| ≤ K * Λ t y ^ 2 ∧ ‖pathDeriv e σ t y (unit i)‖ ≤ K ∧
          ‖pathDeriv e (fun t y => pathDeriv e σ t y (unit i)) t y (unit i)‖ ≤ K * Λ t y) ∧
        (Λ t y * ‖σ t y‖ ≤ ε → 1 ≤ K * ∑ i, ‖pathDeriv e σ t y (unit i)‖ ^ 2) ∧
        (ε ≤ Λ t y * ‖σ t y‖ → Λ t y ≤ K' * |b t y|)) →
      ∀ f : ℝ → Y → ℝ, IsTestField Ω f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
        C * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
          pathMean e (fun t y => b t y * f t y) ^ 2) := by
  obtain ⟨C₀, hC₀, h0⟩ := exists_pathMean_mul_sq_le he
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(24 * K ^ 3)⁻¹, by positivity, fun K' => ?_⟩
  set ε := (24 * K ^ 3)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨H, M, hH, hM, hH1, hH2⟩ := exists_cutOff_id W hε0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  -- a bound for the divergence
  set D := 2 * K * (K ^ 2 * M + M * (4 * ε * K + K) * K + M * K) with hD
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, ∀ x ∈ ({1, 2 * K ^ 2 * M, (1 + 4 * D) * K' ^ 2} : Finset ℝ),
    x ≤ K₁ := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK₁
  obtain ⟨k1, k2, k3⟩ := hK₁
  refine ⟨max (C₀ * K₁) (32 * K₁ ^ 2), fun Ω Λ b σ hΛ hσ hΩ f hf => ?_⟩
  have hσ' (i : Fin 4) := contMDiff_pathDeriv he hσ (unit i)
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => Λ p.1 p.2 • σ p.1 p.2 :=
    hΛ.smul hσ
  set Z : Fin 4 → ℝ → Y → ℝ := fun i t y =>
    2 * K * (Λ t y * ⟪H (Λ t y • σ t y), pathDeriv e σ t y (unit i)⟫) with hZ
  have hHS : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞
      fun p : ℝ × Y => H (Λ p.1 p.2 • σ p.1 p.2) := hH.contMDiff.comp hS
  have hi (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y =>
      ⟪H (Λ p.1 p.2 • σ p.1 p.2), pathDeriv e σ p.1 p.2 (unit i)⟫ :=
    (contDiff_inner (𝕜 := ℝ)).contMDiff.comp (hHS.prodMk_space (hσ' i))
  have hZs (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => Z i p.1 p.2 :=
    contMDiff_const.mul (hΛ.mul (hi i))
  have hdZ (i : Fin 4) (t : ℝ) (y : Y) : pathDeriv e (Z i) t y (unit i) = 2 * K *
      (pathDeriv e Λ t y (unit i) * ⟪H (Λ t y • σ t y), pathDeriv e σ t y (unit i)⟫ +
        Λ t y * (⟪fderiv ℝ H (Λ t y • σ t y) (pathDeriv e Λ t y (unit i) • σ t y +
          Λ t y • pathDeriv e σ t y (unit i)), pathDeriv e σ t y (unit i)⟫ +
            ⟪H (Λ t y • σ t y),
              pathDeriv e (fun t y => pathDeriv e σ t y (unit i)) t y (unit i)⟫)) := by
    have h1 := (hΛ.mul (hi i)).mdifferentiableAt (x := (t, y)) (by simp)
    have h2 := pathDeriv_comp (e := e) (g := fun x => 2 * K * x) (f := fun t y =>
      Λ t y * ⟪H (Λ t y • σ t y), pathDeriv e σ t y (unit i)⟫) h1 (by fun_prop) (unit i)
    have h3 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) (f := Λ) (g := fun t y =>
      ⟪H (Λ t y • σ t y), pathDeriv e σ t y (unit i)⟫)
      (hΛ.mdifferentiableAt (x := (t, y)) (by simp)) ((hi i).mdifferentiableAt (by simp)) (unit i)
    have h4 : pathDeriv e (fun t y => ⟪H (Λ t y • σ t y), pathDeriv e σ t y (unit i)⟫) t y
        (unit i) =
        ⟪pathDeriv e (fun t y => H (Λ t y • σ t y)) t y (unit i), pathDeriv e σ t y (unit i)⟫ +
          ⟪H (Λ t y • σ t y), pathDeriv e (fun t y => pathDeriv e σ t y (unit i)) t y (unit i)⟫ :=
      pathDeriv_bilin (innerSL ℝ) (hHS.mdifferentiableAt (x := (t, y)) (by simp))
        ((hσ' i).mdifferentiableAt (by simp)) (unit i)
    have h5 := pathDeriv_comp (e := e) (f := fun t y => Λ t y • σ t y)
      (hS.mdifferentiableAt (x := (t, y)) (by simp))
      (hH.differentiable (by simp) _) (unit i)
    have h6 := pathDeriv_bilin (e := e) (.lsmul ℝ ℝ) (f := Λ) (g := σ)
      (hΛ.mdifferentiableAt (x := (t, y)) (by simp)) (hσ.mdifferentiableAt (by simp)) (unit i)
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply] at h3 h6
    rw [fderiv_const_mul (by fun_prop), fderiv_fun_id] at h2
    rw [h6] at h5
    rw [h5] at h4
    rw [h4] at h3
    rw [h3] at h2
    refine h2.trans ?_
    simp
  refine (h0 K₁ Ω Λ b Z k1 (fun t y hp => ?_) f hf).trans (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)))
  obtain ⟨a1, a2, a3, a4, a5⟩ := hΩ t y hp
  obtain ⟨a6, a7⟩ := max_le_iff.1 a2
  simp only [hdZ]
  set l := Λ t y
  set x := l • σ t y
  have hl : 0 ≤ l := le_trans (by positivity) a6
  have hx : ‖x‖ = l * ‖σ t y‖ := by rw [norm_smul, Real.norm_of_nonneg hl]
  refine ⟨hΛ.continuous.continuousAt, a1, a6, fun i => ⟨hZs i _, ?_⟩, ?_⟩
  · have h1 : |l * ⟪H x, pathDeriv e σ t y (unit i)⟫| ≤ l * (M * K) := by
      rw [abs_mul, abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left (abs_inner_le_mul (hM x).1 (a3 i).2.1) hl
    have h2 : |Z i t y| = 2 * K * |l * ⟪H x, pathDeriv e σ t y (unit i)⟫| :=
      (abs_mul _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * K)])
    rw [h2]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have h3 := mul_le_mul_of_nonneg_right k2 hl
    linarith
  rcases le_total ‖x‖ ε with hxε | hxε
  · obtain ⟨b1, b2⟩ := hH1 x hxε
    have h1 (i : Fin 4) : l ^ 2 * ‖pathDeriv e σ t y (unit i)‖ ^ 2 - 3 * K ^ 2 * ε * l ^ 2 ≤
        pathDeriv e Λ t y (unit i) * ⟪H x, pathDeriv e σ t y (unit i)⟫ +
          l * (⟪fderiv ℝ H x (pathDeriv e Λ t y (unit i) • σ t y +
            l • pathDeriv e σ t y (unit i)), pathDeriv e σ t y (unit i)⟫ +
              ⟪H x, pathDeriv e (fun t y => pathDeriv e σ t y (unit i)) t y (unit i)⟫) := by
      rw [b1, b2]
      exact le_divergence hl hK hxε (a3 i).1 (a3 i).2.1 (a3 i).2.2
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * K)
    have h4 := mul_le_mul_of_nonneg_left (a4 (hx ▸ hxε)) (sq_nonneg l)
    have h5 : 24 * K ^ 3 * ε = 1 := mul_inv_cancel₀ (by positivity)
    have h6 : 24 * K ^ 3 * ε * l ^ 2 = l ^ 2 := by rw [h5, one_mul]
    have h7 : 0 ≤ K₁ * b t y ^ 2 := by positivity
    push_cast at h3
    linarith
  · have h1 (i : Fin 4) : -(D * l ^ 2) ≤ 2 * K *
        (pathDeriv e Λ t y (unit i) * ⟪H x, pathDeriv e σ t y (unit i)⟫ +
          l * (⟪fderiv ℝ H x (pathDeriv e Λ t y (unit i) • σ t y +
            l • pathDeriv e σ t y (unit i)), pathDeriv e σ t y (unit i)⟫ +
              ⟪H x, pathDeriv e (fun t y => pathDeriv e σ t y (unit i)) t y (unit i)⟫)) := by
      rcases le_total ‖x‖ (4 * ε) with h2 | h2
      · have h3 := (abs_le.1 (abs_divergence_le hl hK0.le h2 (a3 i).1 (a3 i).2.1 (a3 i).2.2 (hM x).1
          (hM x).2)).1
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * K)
        linarith
      · rw [(hH2 x h2).1, (hH2 x h2).2]
        simp only [inner_zero_left, zero_apply]
        have h3 : 0 ≤ D * l ^ 2 := by positivity
        linarith
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    have h3 := pow_le_pow_left₀ hl (a5 (hx ▸ hxε)) 2
    rw [mul_pow, sq_abs] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 + 4 * D)
    have h5 := mul_le_mul_of_nonneg_right k3 (sq_nonneg (b t y))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith

omit [T2Space Y] in
/-- **Functions are not concentrated where `b` is small** if this is so on some sets that cover the
product. -/
theorem exists_pathMean_mul_sq_le_of_cover (ι : Type*) [Fintype ι] {K : ℝ} (hK : 0 ≤ K) : ∃ C,
    ∀ (Λ b : ℝ → Y → ℝ) (χ : ι → ℝ → Y → ℝ), Continuous (fun p : ℝ × Y => Λ p.1 p.2) →
      Continuous (fun p : ℝ × Y => b p.1 p.2) →
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ j p.1 p.2) →
      (∀ t y, C ≤ Λ t y ∧ ∑ j, χ j t y = 1 ∧
        ∀ j, |χ j t y| ≤ K ∧ ∀ i, |pathDeriv e (χ j) t y (unit i)| ≤ K) →
      (∀ (j : ι) (f : ℝ → Y → ℝ), IsTestField (tsupport fun p : ℝ × Y => χ j p.1 p.2) f →
        pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
          K * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
            pathMean e (fun t y => b t y * f t y) ^ 2)) →
      ∀ f : ℝ → Y → ℝ, IsTestField Set.univ f → pathMean e (fun t y => Λ t y * f t y) ^ 2 ≤
        C * ((∑ i, pathMean e (fun t y => pathDeriv e f t y (unit i)) ^ 2) +
          pathMean e (fun t y => b t y * f t y) ^ 2) := by
  set N := Fintype.card ι
  set B := N * √K * K with hB
  refine ⟨max 1 (max (8 * B) (20 * B ^ 2)), fun Λ b χ hΛ hb hχ h hm f hf => ?_⟩
  have hfc := hf.isCompactPath
  have hmul {a : ℝ → Y → ℝ} (ha : Continuous fun p : ℝ × Y => a p.1 p.2) {g : ℝ → Y → ℝ}
      (hg : IsCompactPath g) : IsCompactPath fun t y => a t y * g t y :=
    hg.of_eq_zero (ha.mul hg.1) fun t y h => by rw [h, mul_zero]
  have hDf (i : Fin 4) := (hf.pathDeriv he (unit i)).isCompactPath
  set F := pathMean e f
  set A := pathMean e fun t y => Λ t y * f t y
  set M := pathMean e fun t y => b t y * f t y
  set D : Fin 4 → ℝ := fun i => pathMean e fun t y => pathDeriv e f t y (unit i)
  have hχf (j : ι) : IsTestField (tsupport fun p : ℝ × Y => χ j p.1 p.2)
      fun t y => χ j t y * f t y :=
    ⟨(hχ j).mul hf.1, hf.2.1.mul_left, tsupport_mul_subset_left⟩
  -- one of the sets
  have h1 (j : ι) : pathMean e (fun t y => Λ t y * (χ j t y * f t y)) ≤
      √K * (K * (∑ i, D i + 4 * F + M)) := by
    have h2 (i : Fin 4) : pathMean e (fun t y =>
        pathDeriv e (fun t y => χ j t y * f t y) t y (unit i)) ≤ K * F + K * D i := by
      refine (hfc.norm_le_add he (hDf i) hK hK fun t y => ?_).1
      have h3 := pathDeriv_bilin (e := e) (.mul ℝ ℝ) ((hχ j).mdifferentiableAt (x := (t, y))
        (by simp)) (hf.1.mdifferentiableAt (by simp)) (unit i)
      simp only [ContinuousLinearMap.mul_apply'] at h3
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ((h t y).2.2 j |>.2 i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ((h t y).2.2 j).1 (norm_nonneg _))
    have h3 : pathMean e (fun t y => b t y * (χ j t y * f t y)) ≤ K * M := by
      refine (hmul hb hfc).pathMean_le_mul he hK fun t y => ?_
      rw [mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right ((h t y).2.2 j).1 (norm_nonneg _)
    have h4 := hm j _ (hχf j)
    set X : Fin 4 → ℝ := fun i => pathMean e fun t y =>
      pathDeriv e (fun t y => χ j t y * f t y) t y (unit i)
    set B' := pathMean e fun t y => b t y * (χ j t y * f t y)
    have hX (i : Fin 4) : 0 ≤ X i := pathMean_nonneg _
    have hB' : 0 ≤ B' := pathMean_nonneg _
    have h5 : ∑ i, X i + B' ≤ K * (∑ i, D i + 4 * F + M) := by
      have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h6
      push_cast at h6
      linarith
    have h6 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hX i
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg K) (add_nonneg h6 hB'))).2.trans
      (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg K))
    rw [mul_pow, Real.sq_sqrt hK]
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ hK)
    have h7 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) fun i _ => hX i
    nlinarith [mul_nonneg h6 hB']
  have h2 : A ≤ B * (∑ i, D i + 4 * F + M) := by
    have h3 := IsCompactPath.pathMean_sum_le he Finset.univ
      (f := fun j t y => Λ t y * (χ j t y * f t y)) fun j _ => hmul hΛ (hχf j).isCompactPath
    have h4 (t : ℝ) (y : Y) : ∑ j, Λ t y * (χ j t y * f t y) = Λ t y * f t y := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, (h t y).2.1, one_mul]
    simp only [h4] at h3
    refine h3.trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, hB]
    ring
  have hB0 : 0 ≤ B := by positivity
  have h3 : 8 * B * F ≤ A := by
    obtain h4 | h4 := hB0.eq_or_lt
    · rw [← h4, mul_zero, zero_mul]
      exact pathMean_nonneg _
    have h5 := (hmul hΛ hfc).pathMean_le_mul he (f := f) (c := (8 * B)⁻¹) (by positivity)
      fun t y => by
        have h6 := (le_max_left _ _).trans ((le_max_right _ _).trans (h t y).1)
        rw [norm_mul, ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [inv_mul_eq_div, one_le_div (by positivity)]
        exact h6.trans (le_abs_self _)
    rwa [inv_mul_eq_div, le_div_iff₀' (by positivity)] at h5
  have h4 : A ≤ 2 * B * (∑ i, D i + M) := by linarith
  have h5 : (∑ i, D i + M) ^ 2 ≤ 5 * (∑ i, D i ^ 2 + M ^ 2) := by
    have h6 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := D)
    rw [Finset.card_univ, Fintype.card_fin] at h6
    push_cast at h6
    linarith [sq_nonneg ((∑ i, D i) / 2 - 2 * M)]
  have h6 : A ^ 2 ≤ 4 * B ^ 2 * (∑ i, D i + M) ^ 2 := by
    have h7 := pow_le_pow_left₀ (pathMean_nonneg _) h4 2
    linarith
  have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * B ^ 2)
  have h8 : 0 ≤ ∑ i, D i ^ 2 + M ^ 2 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h8)
  linarith

end SeibergWitten.VortexSurface
