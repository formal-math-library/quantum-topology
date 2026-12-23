/-
Configurations with small residuals and tails converge in the screened gauge on a manifold with
an end.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Finite
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Monopole
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.ScreenedGauge.Tails

/-!
# Compactness in the screened gauge

On a manifold with a cylindrical end let the gauge directions at a smooth reference `c` bound
their functions, and let the equations at `c` be square integrable with bounded smooth defect.
A sequence of configurations on which the equations tend to zero in `L²`, whose
differences from `c` are bounded in `L²`, with spinors bounded in `L⁴` and with tails uniformly
small in `L²`, has a subsequence of conjugates whose differences from `c` converge in `L²_1`.  In
the screened gauge the operator on the difference is the quadratic part plus the residual minus
the equations at `c` and a bounded field applied to values of bounded `L²` norm, so the jets are
bounded; their values converge in `L²`, hence in `L⁴`, and the estimate of the operator makes the
jets converge.

## Main results

* `SeibergWitten.Cylinder.exists_screened_subseq_of_tendsto`: compactness in the screened gauge.
* `SeibergWitten.Cylinder.exists_screened_subseq`: compactness of monopoles.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

attribute [local instance] SeibergWitten.fact_one_le_four

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- A continuous map with a limit along the end is bounded. -/
theorem IsCylindricalEnd.exists_norm_le_of_tendsto (h : IsCylindricalEnd he u τ) {W : Type*}
    [NormedAddCommGroup W] {g : M → W} (hg : Continuous g) {w₀ : W}
    (hlim : Tendsto g (comap τ atTop) (𝓝 w₀)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨t, ht, hsub⟩ := mem_comap.1 (hlim (Metric.ball_mem_nhds w₀ zero_lt_one))
  obtain ⟨R, hR⟩ := mem_atTop_sets.1 ht
  obtain ⟨B, hB⟩ := ((h.isCompact_le R).image hg.norm).bddAbove
  refine ⟨max B (‖w₀‖ + 1), le_max_of_le_right (by positivity), fun x => ?_⟩
  rcases le_or_gt (τ x) R with hx | hx
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · have h1 : dist (g x) w₀ < 1 := hsub (hR (τ x) hx.le)
    rw [dist_eq_norm] at h1
    linarith [norm_le_norm_add_norm_sub' (g x) w₀, le_max_right B (‖w₀‖ + 1)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of the direction are bounded: on the end it is parallel and the structure
functions are bounded. -/
theorem IsCylindricalEnd.exists_bound_frameDeriv_direction (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x i, ‖imQ (frameDeriv e i (direction he u) x)‖ ≤ N := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hc : Continuous fun x => ∑ i, ‖imQ (frameDeriv e i (direction he u) x)‖ :=
    continuous_finsetSum _ fun i _ => (continuous_imQ.comp (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hdir (by simp))).norm
  obtain ⟨B, hB⟩ := ((h.isCompact_le 0).image hc).bddAbove
  obtain ⟨S, hS⟩ := h.exists_bound_structureFunction
  refine ⟨max B (‖imQCLM‖ * (2 * (3 / 2 * max S 0))), le_max_of_le_right (by positivity),
    fun x i => ?_⟩
  rcases le_or_gt (τ x) 0 with hx | hx
  · exact ((Finset.single_le_sum (f := fun i => ‖imQ (frameDeriv e i (direction he u) x)‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (hB (mem_image_of_mem _ hx))).trans (le_max_left _ _)
  · have hp := h.isRotatedFlatRegion.isParallelRegion.isParallelAt x hx
    refine le_trans ?_ (le_max_right _ _)
    refine (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg imQCLM))
    have hW : ∀ a, |spinVector he i x a| ≤ 3 / 2 * max S 0 := fun a => by
      have h1 : ∀ p q r, |structureFunction he p q r x| ≤ max S 0 := fun p q r =>
        (hS x hx p q r).trans (le_max_left _ _)
      fin_cases a <;> simp only [spinVector, frameLeviCivitaCoeff] <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        rw [abs_le] <;>
        constructor <;>
        linarith [abs_le.1 (h1 i 1 2), abs_le.1 (h1 1 2 i), abs_le.1 (h1 2 i 1),
          abs_le.1 (h1 i 2 0), abs_le.1 (h1 2 0 i), abs_le.1 (h1 0 i 2),
          abs_le.1 (h1 i 0 1), abs_le.1 (h1 0 1 i), abs_le.1 (h1 1 i 0)]
    have hn : ∀ a, |direction he u x a| ≤ 1 := fun a =>
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm _ a).trans (norm_direction_le_one he u x))
    have hm : ∀ a b, |direction he u x a * spinVector he i x b| ≤ 3 / 2 * max S 0 := fun a b => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hn a)).trans (hW b)
    rw [hp.frameDeriv_eq i, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [Real.norm_eq_abs]
    fin_cases a <;> simp [cross_apply] <;>
      refine (abs_sub _ _).trans ?_ <;>
      linarith [hm 1 2, hm 2 1, hm 2 0, hm 0 2, hm 0 1, hm 1 0]

/-- A number bounded by a constant and a power less than one of itself is bounded. -/
private theorem le_of_le_add_mul_rpow {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A)
    (h : x ≤ A + B * x ^ (3 / 4 : ℝ)) : x ≤ max 1 ((A + B) ^ 4) := by
  rcases le_or_gt x 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    set y := x ^ (1 / 4 : ℝ) with hy
    have hy4 : y ^ 4 = x := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have hy34 : x ^ (3 / 4 : ℝ) = y ^ 3 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
    have hy1 : 1 ≤ y := Real.one_le_rpow h1.le (by norm_num)
    rw [hy34] at h
    have h3 : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ hy1
    have h4 : y ≤ A + B := le_of_mul_le_mul_right
      (by calc y * y ^ 3 = x := by rw [← hy4]; ring
        _ ≤ A + B * y ^ 3 := h
        _ ≤ (A + B) * y ^ 3 := by nlinarith) (by positivity)
    exact hy4 ▸ pow_le_pow_left₀ (by positivity) h4 4

omit [TopologicalSpace M] [BorelSpace M] in
/-- A square integrable field bounded by two others. -/
private theorem norm_le_of_ae_le_add {W W' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W']
    {μ : Measure M} {f : Lp TripleSpace 2 μ} {g : M → W} {h : Lp W' 2 μ} {A A' Mg : ℝ}
    (hA : 0 ≤ A) (hA' : 0 ≤ A') (hMg : 0 ≤ Mg) (hgm : AEStronglyMeasurable g μ)
    (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal Mg)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ A * ‖g x‖ + A' * ‖h x‖) : ‖f‖ ≤ A * Mg + A' * ‖h‖ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_mono_ae_real hf).trans ((eLpNorm_add_le (hgm.norm.const_mul A)
    ((Lp.aestronglyMeasurable h).norm.const_mul A') one_le_two).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hA,
    ENNReal.ofReal_mul hA', ofReal_norm, Lp.enorm_def]
  refine add_le_add ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := A) (g := g)
    (ae_of_all _ fun x => ?_) 2).trans (mul_le_mul' le_rfl hg))
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := A') (g := (h : M → W')) (ae_of_all _ fun x => ?_) 2)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA, abs_norm]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA', abs_norm]

/-- The Cauchy property passes to values in `L⁴` of bounded sequences. -/
private theorem cauchySeq_jetFour {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →ₗ[ℝ] Y) (P : X →L[ℝ] Z) {S₄ R : ℝ} (hS : 0 ≤ S₄)
    (hL : ∀ x, ‖L x‖ ≤ S₄ * ‖P x‖ ^ (1 / 4 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) {x : ℕ → X}
    (hR : ∀ n, ‖x n‖ ≤ R) (hP : CauchySeq fun n => P (x n)) : CauchySeq fun n => L (x n) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  set K := S₄ * (2 * R) ^ (3 / 4 : ℝ) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hP ((ε / K) ^ 4) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm n hn
  rw [dist_eq_norm, ← map_sub] at h1
  rw [dist_eq_norm, ← map_sub]
  have h2 : ‖P (x m - x n)‖ ^ (1 / 4 : ℝ) ≤ ε / K := by
    refine (Real.rpow_le_rpow (norm_nonneg _) h1.le (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3 : ‖x m - x n‖ ^ (3 / 4 : ℝ) ≤ (2 * R) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hR m, hR n]))
      (by norm_num)
  calc ‖L (x m - x n)‖ ≤ S₄ * ‖P (x m - x n)‖ ^ (1 / 4 : ℝ) * ‖x m - x n‖ ^ (3 / 4 : ℝ) := hL _
    _ ≤ S₄ * (ε / K) * (2 * R) ^ (3 / 4 : ℝ) := by gcongr
    _ < ε := by
      rw [show S₄ * (ε / K) * (2 * R) ^ (3 / 4 : ℝ) = ε * ((K - 1) / K) by rw [hK]; ring]
      exact mul_lt_of_lt_one_right hε ((div_lt_one hK0).2 (by linarith))

/-- An elliptic estimate and an equation with quadratic part on values in `L⁴` pass bounds and
convergence from the values to the jets. -/
private theorem exists_tendsto_of_equation {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {T P : X →L[ℝ] Y} {Θ : Y →L[ℝ] Y} {C₀ : ℝ}
    (hC₀ : ∀ J, ‖J‖ ≤ C₀ * (‖T J‖ + ‖Θ (P J)‖)) {Λ : X →ₗ[ℝ] W} {S₄ : ℝ} (hS₄ : 0 ≤ S₄)
    (hΛn : ∀ J, ‖Λ J‖ ≤ S₄ * ‖P J‖ ^ (1 / 4 : ℝ) * ‖J‖ ^ (3 / 4 : ℝ))
    (Q : W →L[ℝ] W →L[ℝ] Y) (G₁ G₂ : Y →L[ℝ] Y) (e₀ : Y) {D : ℕ → X} {z : ℕ → Y}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hT : ∀ n,
      ‖T (D n) - (-((1 / 2 : ℝ) • Q (Λ (D n)) (Λ (D n))) + (G₁ (P (D n)) - G₂ (z n)) + e₀)‖
        ≤ ε n)
    {K Ri Rz : ℝ} (hK : 0 ≤ K) (hQn : ∀ n, ‖Q (Λ (D n)) (Λ (D n))‖ ≤ K * ‖Λ (D n)‖)
    (hi : ∀ n, ‖P (D n)‖ ≤ Ri) (hz : ∀ n, ‖z n‖ ≤ Rz) :
    (∃ R, ∀ n, ‖D n‖ ≤ R) ∧ ∀ (ψ : ℕ → ℕ) {g₁ g₂ : Y}, Tendsto ψ atTop atTop →
      Tendsto (fun n => z (ψ n)) atTop (𝓝 g₁) → Tendsto (fun n => P (D (ψ n))) atTop (𝓝 g₂) →
      ∃ D₀, Tendsto (fun n => D (ψ n)) atTop (𝓝 D₀) := by
  have hRi : 0 ≤ Ri := (norm_nonneg _).trans (hi 0)
  have hRz : 0 ≤ Rz := (norm_nonneg _).trans (hz 0)
  obtain ⟨N, hN⟩ := hε.bddAbove_range
  have hN0 : 0 ≤ N := ((norm_nonneg _).trans (hT 0)).trans (hN (mem_range_self 0))
  set A := |C₀| * ((‖G₁‖ * Ri + ‖G₂‖ * Rz + (‖e₀‖ + N)) + ‖Θ‖ * Ri)
  set A₁ := |C₀| * (K * (S₄ * Ri ^ (1 / 4 : ℝ)))
  have hC : ∀ J, ‖J‖ ≤ |C₀| * (‖T J‖ + ‖Θ (P J)‖) := fun J =>
    (hC₀ J).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))
  have hbound : ∀ n, ‖D n‖ ≤ max 1 ((A + A₁) ^ 4) := fun n => by
    refine le_of_le_add_mul_rpow (norm_nonneg _) (by positivity) ?_
    have hΛ' : ‖Λ (D n)‖ ≤ S₄ * Ri ^ (1 / 4 : ℝ) * ‖D n‖ ^ (3 / 4 : ℝ) :=
      (hΛn _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hi n) (by norm_num)) hS₄) (by positivity))
    have hTn : ‖T (D n)‖ ≤
        K * (S₄ * Ri ^ (1 / 4 : ℝ) * ‖D n‖ ^ (3 / 4 : ℝ)) +
          (‖G₁‖ * Ri + ‖G₂‖ * Rz + (‖e₀‖ + N)) := by
      refine (norm_le_norm_add_norm_sub' (T (D n)) _).trans (le_trans
        (b := K * (S₄ * Ri ^ (1 / 4 : ℝ) * ‖D n‖ ^ (3 / 4 : ℝ)) + (‖G₁‖ * Ri + ‖G₂‖ * Rz) +
          ‖e₀‖ + N)
        (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
          ((hT n).trans (hN (mem_range_self n)))) (le_of_eq (by ring)))
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ?_)))
      · rw [norm_neg, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
          ((hQn n).trans (mul_le_mul_of_nonneg_left hΛ' hK))
      · exact (G₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hi n) (norm_nonneg _))
      · exact (G₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz n) (norm_nonneg _))
    refine (hC (D n)).trans ((mul_le_mul_of_nonneg_left (add_le_add hTn ((Θ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hi n) (norm_nonneg _)))) (abs_nonneg _)).trans_eq ?_)
    simp only [A, A₁]
    ring
  refine ⟨⟨_, hbound⟩, fun ψ g₁ g₂ hψ hg₁ hg₂ => ?_⟩
  obtain ⟨g₄, hg₄⟩ := cauchySeq_tendsto_of_complete (cauchySeq_jetFour Λ P hS₄ hΛn
    (x := fun n => D (ψ n)) (fun n => hbound _) hg₂.cauchySeq)
  have h0 : Tendsto (fun n => T (D (ψ n)) - (-((1 / 2 : ℝ) • Q (Λ (D (ψ n))) (Λ (D (ψ n)))) +
      (G₁ (P (D (ψ n))) - G₂ (z (ψ n))) + e₀)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hT (ψ n)) (hε.comp hψ)
  have hT' : CauchySeq fun n => T (D (ψ n)) := by
    refine (Tendsto.congr (fun n => sub_add_cancel (T (D (ψ n))) _)
      (h0.add (((((Q.continuous₂.tendsto (g₄, g₄)).comp (hg₄.prodMk_nhds hg₄)).const_smul
        (1 / 2 : ℝ)).neg.add (((G₁.continuous.tendsto g₂).comp hg₂).sub
        ((G₂.continuous.tendsto g₁).comp hg₁))).add_const e₀))).cauchySeq
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_norm_sub_le hT'
    ((Θ.continuous.tendsto g₂).comp hg₂).cauchySeq (abs_nonneg C₀) fun m n => by
      simpa only [map_sub, Function.comp_apply] using hC (D (ψ m) - D (ψ n)))

variable [T2Space M] [SigmaCompactSpace M]
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))

omit [SigmaCompactSpace M] in
/-- Products with cut-offs commute with the triples of functions. -/
private theorem fieldMulL_tripleIncl_functionTriple {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (k : ↥(frameSobolevJets ℝ he)) :
    fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (tripleIncl he (jetCompL he functionTriple k)) =
      tripleIncl he (jetCompL he functionTriple (jetSmul he hθ k)) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ)
      (tripleIncl he (jetCompL he functionTriple k)),
    coeFn_tripleIncl he (jetCompL he functionTriple k),
    coeFn_tripleIncl he (jetCompL he functionTriple (jetSmul he hθ k)),
    coeFn_jetCompL he functionTriple k, coeFn_jetCompL he functionTriple (jetSmul he hθ k),
    coeFn_jetSmul he hθ k] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6, map_smul functionTriple, map_smul tripleEquiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The value of the difference in the new gauge, by the difference and the gauge direction. -/
private theorem norm_value_le {w : M → ℝ} {f : M → C₇} {x : M}
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) :
    ‖pairToTriple (phaseGauge he u w f x - c x)‖ ≤
      ‖f x - c x‖ + ‖pairToTriple (gaugeDirectionField he u c w x)‖ := by
  have hpt : ∀ p : C₇, ‖pairToTriple p‖ = ‖p‖ := fun p => by simp [Prod.norm_def]
  rw [hpt, hpt]
  refine norm_prod_le_iff.2 ⟨(norm_phaseGauge_fst_sub_le hn x).trans (add_le_add
    (norm_fst_le (f x - c x)) ((le_of_eq ?_).trans (norm_fst_le (gaugeDirectionField he u c w x)))),
    ?_⟩
  · simp [gaugeDirectionField, norm_smul, norm_imQ (hn x)]
  · rw [show (phaseGauge he u w f x - c x).2 =
      (f x - c x).2 + (gaugeDirectionField he u c w x).2 by
        simp [phaseGauge, gaugeDirectionField]; abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_snd_le _) (norm_snd_le _))

omit [SigmaCompactSpace M] [T2Space M] in
include hc in
/-- The equation in the screened gauge in classes: what is left is the equations at the pair. -/
private theorem coeFn_sub_screened {f R : M → C₇} {w : M → ℝ}
    {k : ↥(frameSobolevJets ℝ he)} {D : ↥(frameSobolevJets V₈ he)}
    (hk : ∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x))
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (phaseGauge he u w f x - c x))
    (heq : ∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x =
      -((1 / 2 : ℝ) • pairPotentialAt (direction he u x) (phaseGauge he u w f x - c x)
          (pairToTriple (phaseGauge he u w f x - c x))) +
        tripleEquiv (functionTriple (functionPart (tripleEquiv.symm (linearizationField he u c x
          ((phaseGauge he u w f x).1 - (c x).1 - (gaugeDirectionField he u c w x).1, 0, 0))))) +
        tripleEquiv (pairToTriple (R x)))
    {Q : Lp V₈ 4 (frameVolume e) →L[ℝ] Lp V₈ 4 (frameVolume e) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ a b, Q a b =ᵐ[frameVolume e] fun x =>
      pairPotentialAt (direction he u x) (tripleToPair (a x)) (b x))
    {v : Lp V₈ 4 (frameVolume e)} (hv : v =ᵐ[frameVolume e] fun x => (D.1 x).1)
    {sp : TripleSpace →L[ℝ] V₈} (hsp : ∀ y, sp y = ((tripleEquiv.symm y).1, 0, 0))
    {Pf : TripleSpace →L[ℝ] TripleSpace}
    (hPf : ∀ y, Pf y = tripleEquiv (functionTriple (functionPart (tripleEquiv.symm y)))) :
    ∀ᵐ x ∂frameVolume e, (boundedLinearization he u c hc D - (-((1 / 2 : ℝ) • Q v v) +
      Pf.compLpL 2 (frameVolume e) (fieldMulL (frameVolume e) (linearizationField he u c) hc
        (sp.compLpL 2 (frameVolume e) (tripleIncl he D) -
          sp.compLpL 2 (frameVolume e) (fieldMulL (frameVolume e) (linearizationField he u c) hc
            (jetValue he V₈ (jetCompL he functionTriple k))))))) x =
      tripleEquiv (pairToTriple (R x)) := by
  set Z := fieldMulL (frameVolume e) (linearizationField he u c) hc
  set y := jetValue he V₈ (jetCompL he functionTriple k)
  set a := sp.compLpL 2 (frameVolume e) (tripleIncl he D) - sp.compLpL 2 (frameVolume e) (Z y)
  have ha : a =ᵐ[frameVolume e] fun x => (((phaseGauge he u w f x).1 - (c x).1 -
      (gaugeDirectionField he u c w x).1, 0, 0) : V₈) := by
    filter_upwards [Lp.coeFn_sub (sp.compLpL 2 (frameVolume e) (tripleIncl he D))
        (sp.compLpL 2 (frameVolume e) (Z y)), sp.coeFn_compLpL (tripleIncl he D),
      sp.coeFn_compLpL (Z y), coeFn_tripleIncl he D, coeFn_fieldMulL hc y, hD,
      coeFn_jetValue he (jetCompL he functionTriple k), coeFn_jetCompL he functionTriple k, hk]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, Pi.sub_apply, h2, h3, h4, h5, h7, h8, h9, h6, linearizationField_apply_zero, hsp, hsp,
      ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    have h0 := linearizationSymbol_function_jet (he := he) (u := u) x (c x) (w x) 0
    rw [functionTriple_apply]
    have hz : ((0 : Fin 3 → V₈)) = fun i => ((0, 0, (0 : Fin 3 → ℝ) i) : V₈) := by
      funext i; rfl
    rw [hz, h0]
    simp [gaugeDirectionField]
    rfl
  filter_upwards [heq, Lp.coeFn_sub (boundedLinearization he u c hc D)
      (-((1 / 2 : ℝ) • Q v v) + Pf.compLpL 2 (frameVolume e) (Z a)),
    Lp.coeFn_add (-((1 / 2 : ℝ) • Q v v)) (Pf.compLpL 2 (frameVolume e) (Z a)),
    Lp.coeFn_neg ((1 / 2 : ℝ) • Q v v), Lp.coeFn_smul (1 / 2 : ℝ) (Q v v), hQ v v, hv, hD,
    Pf.coeFn_compLpL (Z a), coeFn_fieldMulL hc a, ha] with x h1 h0 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h0, Pi.sub_apply, h1, h2, Pi.add_apply, h3, Pi.neg_apply, h4, Pi.smul_apply, h5, h6, h7, h8,
    h9, h10, hPf]
  exact add_sub_cancel_left _ _

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The quadratic part at values whose spinor is bounded in `L⁴`. -/
private theorem norm_quadratic_le {Q : Lp V₈ 4 (frameVolume e) →L[ℝ] Lp V₈ 4 (frameVolume e) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)}
    (hQ : ∀ a b, Q a b =ᵐ[frameVolume e] fun x =>
      pairPotentialAt (direction he u x) (tripleToPair (a x)) (b x))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, ∀ p : C₇, ‖pairPotentialAt (direction he u x) p (pairToTriple p)‖ ≤ K * ‖p.1‖ * ‖p‖)
    {v : Lp V₈ 4 (frameVolume e)} (hv0 : ∀ᵐ x ∂frameVolume e, (v x).2.2 = 0) {M₄ : ℝ}
    (hM₄0 : 0 ≤ M₄)
    (hM₄ : eLpNorm (fun x => (v x).1) 4 (frameVolume e) ≤ ENNReal.ofReal M₄) :
    ‖Q v v‖ ≤ K * M₄ * ‖v‖ := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  set B : M → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ => K • ContinuousLinearMap.mul ℝ ℝ
  have hB : ∀ x, ‖B x‖ ≤ K := fun x => ContinuousLinearMap.opNorm_le_bound₂ _ hK0 fun a b => by
    simp only [B, smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg hK0]
    exact le_of_eq (mul_assoc _ _ _).symm
  have h1 : eLpNorm (Q v v) 2 (frameVolume e) ≤
      eLpNorm (fun x => B x ‖(v x).1‖ ‖v x‖) 2 (frameVolume e) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [hQ v v, hv0] with x h2 h0
    have hvx : v x = pairToTriple (tripleToPair (v x)) := Prod.ext rfl (Prod.ext rfl h0)
    rw [h2]
    conv_lhs => rw [hvx]
    show _ ≤ ‖K • (‖(v x).1‖ * ‖v x‖)‖
    rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact (hK x (tripleToPair (v x))).trans (mul_le_mul_of_nonneg_left
      (norm_prod_le_iff.2 ⟨norm_fst_le (v x), (norm_fst_le (v x).2).trans (norm_snd_le (v x))⟩)
      (by positivity))
  refine h1.trans ((eLpNorm_bilin_coeff_le hB
    (continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).norm
    (Lp.aestronglyMeasurable v).norm).trans ?_)
  rw [eLpNorm_norm, eLpNorm_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK0,
    ofReal_norm, Lp.enorm_def]
  exact mul_le_mul' (mul_le_mul' le_rfl hM₄) le_rfl

omit [SigmaCompactSpace M] in
include hu hc in
/-- The estimates of one monopole in the screened gauge: phase, value and their tails. -/
private theorem screened_estimates {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖) {f : M → C₇}
    (hsm : AEStronglyMeasurable (fun x => f x - c x) (frameVolume e)) {M₂ : ℝ} (hM₂0 : 0 ≤ M₂)
    (hM₂ : eLpNorm (fun x => f x - c x) 2 (frameVolume e) ≤ ENNReal.ofReal M₂)
    {w : M → ℝ} {k : ↥(frameSobolevJets ℝ he)} {b : Lp TripleSpace 2 (frameVolume e)}
    {D : ↥(frameSobolevJets V₈ he)}
    (hk : ∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x))
    (horth : ∀ z, ⟪gaugeImage he u c hc k, gaugeImage he u c hc z⟫ =
      -⟪b, gaugeImage he u c hc z⟫) (hPk : ‖gaugeImage he u c hc k‖ ≤ ‖b‖)
    (hb : ∀ᵐ x ∂frameVolume e,
      b x = tripleEquiv (pairToTriple (((0 : ℍ[ℝ]), (f x).2 - (c x).2) : C₇)))
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (phaseGauge he u w f x - c x)) :
    let a := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
    let a' := ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
    ‖k‖ ≤ C * (a * M₂) ∧ ‖tripleIncl he D‖ ≤ a * M₂ + a * a' * (a * M₂) ∧
      ∀ {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) {δ t : ℝ}, (∀ x i, |frameDeriv e i θ x| ≤ δ) →
        0 ≤ δ → 0 ≤ t → eLpNorm (fun x => θ x • (f x - c x)) 2 (frameVolume e) ≤ ENNReal.ofReal t →
        let ρ := a * t + 2 * (2 * a * δ * (C * (a * M₂)))
        ‖gaugeImage he u c hc (jetSmul he hθ k)‖ ≤ ρ ∧
          ‖fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ) (tripleIncl he D)‖ ≤
            a * t + a * a' * ρ := by
  intro a a'
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  set P := gaugeImage he u c hc
  have ha : 0 ≤ a := norm_nonneg _
  have ha' : 0 ≤ a' := norm_nonneg _
  have hbp : ∀ᵐ x ∂frameVolume e, ‖b x‖ ≤ a * ‖f x - c x‖ := by
    filter_upwards [hb] with x hx
    rw [hx]
    refine ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ ha)
    simp [Prod.norm_def]
  have hbn : ‖b‖ ≤ a * M₂ := by
    refine (norm_le_of_ae_le_add (h := (0 : Lp TripleSpace 2 (frameVolume e))) ha le_rfl
      hM₂0 hsm hM₂ ?_).trans_eq (by simp)
    filter_upwards [hbp] with x hx
    simpa using hx
  have hkn : ‖k‖ ≤ C * (a * M₂) := (hCb _).trans
    (mul_le_mul_of_nonneg_left (hPk.trans hbn) hC)
  have hval : ∀ᵐ x ∂frameVolume e,
      ‖tripleIncl he D x‖ ≤ a * ‖f x - c x‖ + a * a' * ‖P k x‖ := by
    filter_upwards [coeFn_tripleIncl he D, hD, coeFn_gaugeImage hc k, hk]
      with x h1 h2 h3 h4
    have h5 : pairToTriple (gaugeDirectionField he u c w x) = tripleEquiv.symm (P k x) := by
      rw [h3, h4, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [h1, h2, mul_assoc, ← mul_add]
    refine ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_value_le hn).trans (add_le_add le_rfl ?_)) ha)
    rw [h5]
    exact (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).le_opNorm _
  refine ⟨hkn, (norm_le_of_ae_le_add ha (by positivity) hM₂0 hsm hM₂ hval).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hPk.trans hbn) (by positivity))),
    fun {θ} hθ {δ t} hδ hδ0 ht ht2 => ?_⟩
  intro ρ
  set Θ := fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
  have hgm : AEStronglyMeasurable (fun x => θ x • (f x - c x)) (frameVolume e) :=
    hθ.contMDiff.continuous.aestronglyMeasurable.smul hsm
  have hΘb : ‖Θ b‖ ≤ a * t := by
    refine (norm_le_of_ae_le_add (h := (0 : Lp TripleSpace 2 (frameVolume e))) ha le_rfl
      ht hgm ht2 ?_).trans_eq (by simp)
    filter_upwards [coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) b, hbp]
      with x h1 h2
    rw [h1, zero_mul, add_zero]
    show ‖θ x • b x‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  obtain ⟨h1, h2⟩ := norm_gaugeImage_jetSmul_le hc hθ hδ horth
  have h3 : 2 * a * δ * ‖k‖ ≤ 2 * a * δ * (C * (a * M₂)) :=
    mul_le_mul_of_nonneg_left hkn (by positivity)
  have h4 : 0 ≤ 2 * a * δ * ‖k‖ := by positivity
  refine ⟨by linarith, ?_⟩
  refine (norm_le_of_ae_le_add ha (A' := a * a') (by positivity) ht hgm ht2
    (h := Θ (P k)) ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show ‖Θ (P k)‖ ≤ ρ by linarith) (by positivity)))
  filter_upwards [coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (tripleIncl he D),
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (P k), hval] with x h5 h6 h7
  rw [h5, h6]
  show ‖θ x • tripleIncl he D x‖ ≤ _ + _ * ‖θ x • P k x‖
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left h7 (abs_nonneg (θ x))]

omit [SigmaCompactSpace M] [T2Space M] in
include hc in
/-- The part of order zero of the equation through two bounded operators on the values. -/
private theorem exists_valueOperators (sp : TripleSpace →L[ℝ] V₈)
    (Pf : TripleSpace →L[ℝ] TripleSpace) :
    ∃ G₁ G₂ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      ∀ (d : Lp TripleSpace 2 (frameVolume e)) (J : ↥(frameSobolevJets V₈ he)),
        Pf.compLpL 2 (frameVolume e) (fieldMulL (frameVolume e) (linearizationField he u c) hc
          (sp.compLpL 2 (frameVolume e) d - sp.compLpL 2 (frameVolume e)
            (fieldMulL (frameVolume e) (linearizationField he u c) hc (jetValue he V₈ J)))) =
        G₁ d - G₂ (tripleIncl he J) := by
  set Z := fieldMulL (frameVolume e) (linearizationField he u c) hc
  set G₁ := Pf.compLpL 2 (frameVolume e) ∘L Z ∘L sp.compLpL 2 (frameVolume e) with hG₁
  refine ⟨G₁, G₁ ∘L Z ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLpL 2 (frameVolume e),
    fun d J => ?_⟩
  have hy : jetValue he V₈ J = (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).compLpL 2
      (frameVolume e) (tripleIncl he J) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_jetValue he J, coeFn_tripleIncl he J,
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).coeFn_compLpL (tripleIncl he J)] with x h1 h2 h3
    rw [h1, h3, h2]
    exact (tripleEquiv.symm_apply_apply _).symm
  rw [hy, map_sub, map_sub]
  rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hu in
/-- The quadratic part as a bilinear map on values in `L⁴`. -/
private theorem exists_quadratic :
    ∃ (K : ℝ) (Q : Lp V₈ 4 (frameVolume e) →L[ℝ] Lp V₈ 4 (frameVolume e) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e)), 0 ≤ K ∧
      (∀ a b, Q a b =ᵐ[frameVolume e] fun x =>
        pairPotentialAt (direction he u x) (tripleToPair (a x)) (b x)) ∧
      ∀ (v : Lp V₈ 4 (frameVolume e)) {M₄ : ℝ}, (∀ᵐ x ∂frameVolume e, (v x).2.2 = 0) → 0 ≤ M₄ →
        eLpNorm (fun x => (v x).1) 4 (frameVolume e) ≤ ENNReal.ofReal M₄ →
        ‖Q v v‖ ≤ K * M₄ * ‖v‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_pairPotentialAt_diag_le
  obtain ⟨Q, hQ⟩ := exists_bilinLp_of_four (ν := frameVolume e)
    (ContinuousLinearMap.id ℝ (Lp V₈ 4 (frameVolume e)))
    (q := fun x => pairPotentialAt (direction he u x) ∘L tripleToPair)
    (((contMDiff_pairPotentialAt he hu).continuous.clm_comp continuous_const).aestronglyMeasurable)
    (B := K * ‖tripleToPair‖) fun x v v' => by
      refine ((pairPotentialAt (direction he u x)).le_opNorm₂ (tripleToPair v) v').trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_assoc]
      exact mul_le_mul (hK _ (norm_direction_le_one he u x)).1 (tripleToPair.le_opNorm v)
        (norm_nonneg _) hK0
  exact ⟨K, Q, hK0, hQ, fun v M₄ h0 hM hv4 =>
    norm_quadratic_le hQ hK0 (fun x => (hK _ (norm_direction_le_one he u x)).2) h0 hM hv4⟩

omit [TopologicalSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] in
/-- A class that is a difference of pairs, less the class of the subtracted pair, is bounded by the
pair. -/
private theorem norm_sub_le_of_ae_pair {μ : Measure M} {A e₀ : Lp TripleSpace 2 μ} {R R₀ : M → C₇}
    (hA : ∀ᵐ x ∂μ, A x = tripleEquiv (pairToTriple (R x - R₀ x)))
    (he₀ : ∀ᵐ x ∂μ, e₀ x = -tripleEquiv (pairToTriple (R₀ x))) {ε : ℝ} (hε : 0 ≤ ε)
    (hR : eLpNorm R 2 μ ≤ ENNReal.ofReal ε) :
    ‖A - e₀‖ ≤ ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ε := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := R)
    (c := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖) ?_ 2).trans ?_
  · filter_upwards [hA, he₀, Lp.coeFn_sub A e₀] with x h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2, sub_neg_eq_add, ← map_add, ← map_add, sub_add_cancel]
    refine ((tripleEquiv : V₈ →L[ℝ] TripleSpace).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp [Prod.norm_def]
  · rw [ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' le_rfl hR

omit [SigmaCompactSpace M] [T2Space M] in
include hu hc in
/-- The operators of the equation in the screened gauge. -/
private theorem exists_screened_equation :
    ∃ (K : ℝ) (Q : Lp V₈ 4 (frameVolume e) →L[ℝ] Lp V₈ 4 (frameVolume e) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e))
      (G₁ G₂ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)), 0 ≤ K ∧
      (∀ (f R R₀ : M → C₇) (e₀ : Lp TripleSpace 2 (frameVolume e)) (w : M → ℝ)
        (k : ↥(frameSobolevJets ℝ he)) (D : ↥(frameSobolevJets V₈ he))
        (v : Lp V₈ 4 (frameVolume e)),
        (∀ᵐ x ∂frameVolume e, e₀ x = -tripleEquiv (pairToTriple (R₀ x))) →
        (∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) →
        (∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (phaseGauge he u w f x - c x)) →
        (∀ᵐ x ∂frameVolume e, boundedLinearization he u c hc D x =
          -((1 / 2 : ℝ) • pairPotentialAt (direction he u x) (phaseGauge he u w f x - c x)
              (pairToTriple (phaseGauge he u w f x - c x))) +
            tripleEquiv (functionTriple (functionPart (tripleEquiv.symm (linearizationField he u c x
              ((phaseGauge he u w f x).1 - (c x).1 -
                (gaugeDirectionField he u c w x).1, 0, 0))))) +
            tripleEquiv (pairToTriple (R x - R₀ x))) →
        (v =ᵐ[frameVolume e] fun x => (D.1 x).1) →
        ∀ ε : ℝ, 0 ≤ ε → eLpNorm R 2 (frameVolume e) ≤ ENNReal.ofReal ε →
        ‖boundedLinearization he u c hc D - (-((1 / 2 : ℝ) • Q v v) +
            (G₁ (tripleIncl he D) - G₂ (tripleIncl he (jetCompL he functionTriple k))) + e₀)‖ ≤
          ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * ε) ∧
      ∀ (v : Lp V₈ 4 (frameVolume e)) {M₄ : ℝ}, (∀ᵐ x ∂frameVolume e, (v x).2.2 = 0) → 0 ≤ M₄ →
        eLpNorm (fun x => (v x).1) 4 (frameVolume e) ≤ ENNReal.ofReal M₄ →
        ‖Q v v‖ ≤ K * M₄ * ‖v‖ := by
  obtain ⟨K, Q, hK0, hQ, hQn⟩ := exists_quadratic (he := he) hu
  set sp : TripleSpace →L[ℝ] V₈ := (ContinuousLinearMap.inl ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) ∘L
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)) ∘L
      (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  set Pf : TripleSpace →L[ℝ] TripleSpace := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L
    functionTriple ∘L functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  obtain ⟨G₁, G₂, hG⟩ := exists_valueOperators (he := he) hc sp Pf
  refine ⟨K, Q, G₁, G₂, hK0, fun f R R₀ e₀ w k D v he₀ hk hD hDeq hv ε hε hR => ?_, hQn⟩
  rw [← hG, sub_add_eq_sub_sub]
  exact norm_sub_le_of_ae_pair (coeFn_sub_screened hc (R := fun x => R x - R₀ x) hk hD hDeq
    (Q := Q) hQ hv (sp := sp) (fun y => rfl) (Pf := Pf) (fun y => rfl)) he₀ hε hR

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hu in
/-- The spinor of the difference in the new gauge is bounded in `L⁴`. -/
private theorem eLpNorm_spinor_le {f : M → C₇} {w : M → ℝ}
    (hsm : AEStronglyMeasurable (fun x => (f x).1 - (c x).1) (frameVolume e)) {B M₄ R : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ‖(c x).1‖ ≤ B) (hM₄0 : 0 ≤ M₄)
    (hM₄ : eLpNorm (fun x => (f x).1 - (c x).1) 4 (frameVolume e) ≤ ENNReal.ofReal M₄)
    {v v' : Lp V₈ 4 (frameVolume e)}
    (hv : ∀ᵐ x ∂frameVolume e, v x = pairToTriple (phaseGauge he u w f x - c x))
    (hv' : ∀ᵐ x ∂frameVolume e, v' x = functionTriple (w x)) (hR : ‖v'‖ ≤ R) :
    eLpNorm (fun x => (v x).1) 4 (frameVolume e) ≤ ENNReal.ofReal (M₄ + B * R) := by
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  refine (eLpNorm_mono_ae_real (g := fun x => ‖(f x).1 - (c x).1‖ + B * ‖v' x‖)
    ?_).trans ((eLpNorm_add_le hsm.norm ((Lp.aestronglyMeasurable _).norm.const_mul B)
      (by norm_num)).trans ?_)
  · filter_upwards [hv, hv'] with x h1 h2
    rw [h1, h2]
    refine (norm_phaseGauge_fst_sub_le hn x).trans (add_le_add le_rfl ?_)
    rw [mul_comm]
    exact mul_le_mul (hB x) (by simp [functionTriple_apply, Prod.norm_def]) (abs_nonneg _) hB0
  · rw [ENNReal.ofReal_add hM₄0 (mul_nonneg hB0 ((norm_nonneg _).trans hR)),
      ENNReal.ofReal_mul hB0, eLpNorm_norm]
    refine add_le_add hM₄ ((eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := B)
      (g := (v' : M → V₈)) (ae_of_all _ fun x => ?_) 4).trans (mul_le_mul' le_rfl ?_))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB0, abs_norm]
    · rw [← Lp.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hR

include hc in
/-- The estimate of the operator with its remainder on the values. -/
private theorem exists_elliptic_estimate (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    ∃ (Θ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e)) (C₀ : ℝ),
      ∀ J : ↥(frameSobolevJets V₈ he), ‖J‖ ≤ C₀ * (‖boundedLinearization he u c hc J‖ +
        ‖Θ (tripleIncl he J)‖) := by
  obtain ⟨θ₀, hθ₀, C₀, -, hC₀⟩ := exists_norm_le_boundedLinearization hend hs hc hlim
  refine ⟨fieldMulL (frameVolume e) (scalarField θ₀) (memLp_scalarField hθ₀), C₀, fun J => ?_⟩
  rw [← tripleIncl_jetSmul_eq_fieldMulL hθ₀]
  exact hC₀ J

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A cut-off that vanishes before a level and is at most one makes the tail smaller. -/
private theorem eLpNorm_smul_le_restrict {θ : M → ℝ} {t : ℝ} (hτ : Continuous τ)
    (hθ : ∀ x, |θ x| ≤ 1) (h0 : ∀ x, τ x ≤ t → θ x = 0) (g : M → C₇) :
    eLpNorm (fun x => θ x • g x) 2 (frameVolume e) ≤
      eLpNorm g 2 ((frameVolume e).restrict {x | t < τ x}) := by
  refine (eLpNorm_mono (g := ({x | t < τ x}).indicator g) fun x => ?_).trans
    (le_of_eq (eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_lt measurable_const hτ.measurable)))
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hx : t < τ x
  · rw [indicator_of_mem (show x ∈ {x | t < τ x} from hx)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ x)
  · rw [h0 x (not_lt.1 hx), abs_zero, zero_mul]
    exact norm_nonneg _

omit [SigmaCompactSpace M] [T2Space M] in
include hu in
/-- The bound of the quadratic part of a monopole in the screened gauge by its value in `L⁴`. -/
private theorem norm_quadratic_screened_le
    {Q : Lp V₈ 4 (frameVolume e) →L[ℝ] Lp V₈ 4 (frameVolume e) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e)} {K : ℝ}
    (hQ : ∀ (v : Lp V₈ 4 (frameVolume e)) {M₄ : ℝ}, (∀ᵐ x ∂frameVolume e, (v x).2.2 = 0) →
      0 ≤ M₄ → eLpNorm (fun x => (v x).1) 4 (frameVolume e) ≤ ENNReal.ofReal M₄ →
      ‖Q v v‖ ≤ K * M₄ * ‖v‖)
    {Λ : ↥(frameSobolevJets V₈ he) →ₗ[ℝ] Lp V₈ 4 (frameVolume e)} {S₄ : ℝ} (hS₄ : 0 ≤ S₄)
    (hΛ : ∀ J, Λ J =ᵐ[frameVolume e] fun x => (J.1 x).1)
    (hΛn : ∀ J, ‖Λ J‖ ≤ S₄ * ‖tripleIncl he J‖ ^ (1 / 4 : ℝ) * ‖J‖ ^ (3 / 4 : ℝ))
    {f : M → C₇} {w : M → ℝ}
    (hsm : AEStronglyMeasurable (fun x => (f x).1 - (c x).1) (frameVolume e)) {B M₄ Rk : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, ‖(c x).1‖ ≤ B) (hM₄0 : 0 ≤ M₄)
    (hM₄ : eLpNorm (fun x => (f x).1 - (c x).1) 4 (frameVolume e) ≤ ENNReal.ofReal M₄)
    {D : ↥(frameSobolevJets V₈ he)}
    (hD : ∀ᵐ x ∂frameVolume e, (D.1 x).1 = pairToTriple (phaseGauge he u w f x - c x))
    {k : ↥(frameSobolevJets ℝ he)}
    (hk : ∀ᵐ x ∂frameVolume e, k.1 x = (w x, fun i => frameDeriv e i w x)) (hkn : ‖k‖ ≤ Rk) :
    ‖Q (Λ D) (Λ D)‖ ≤ K * (M₄ + B * (S₄ *
      (‖tripleIncl he ∘L jetCompL he functionTriple‖ * Rk) ^ (1 / 4 : ℝ) *
      (‖jetCompL he functionTriple (e := e)‖ * Rk) ^ (3 / 4 : ℝ))) * ‖Λ D‖ := by
  set F := jetCompL he functionTriple (e := e)
  have hRk : 0 ≤ Rk := (norm_nonneg _).trans hkn
  refine hQ _ (((hΛ D).and hD).mono fun x hx => by rw [hx.1.trans hx.2]; simp) (by positivity)
    (eLpNorm_spinor_le hu hsm hB0 hB hM₄0 hM₄ (((hΛ D).and hD).mono fun x hx => hx.1.trans hx.2)
      (v' := Λ (F k)) ?_ ?_)
  · filter_upwards [hΛ (F k), coeFn_jetCompL he functionTriple k, hk] with x h3 h4 h5
    rw [h3, h4, h5]
  · exact (hΛn _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (((tripleIncl he ∘L F).le_opNorm k).trans (mul_le_mul_of_nonneg_left hkn (norm_nonneg _)))
      (by norm_num)) hS₄)
      (Real.rpow_le_rpow (norm_nonneg _) ((F.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hkn (norm_nonneg _))) (by norm_num))
      (by positivity) (by positivity))

include hc in
/-- Uniformly small tails give a subsequence with converging values. -/
private theorem exists_subseq_values {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ k, ‖k‖ ≤ C * ‖gaugeImage he u c hc k‖) {k : ℕ → ↥(frameSobolevJets ℝ he)} {Rk : ℝ}
    (hkn : ∀ n, ‖k n‖ ≤ Rk) {D : ℕ → ↥(frameSobolevJets V₈ he)} {R : ℝ} (hR : ∀ n, ‖D n‖ ≤ R)
    {θ : ℕ → M → ℝ} (hθ : ∀ m, IsBoundedCutoff e (θ m))
    (hθc : ∀ m, HasCompactSupport (fun x => 1 - θ m x)) {ρ₁ ρ₂ : ℕ → ℝ}
    (hρ₁ : Tendsto ρ₁ atTop (𝓝 0)) (hρ₂ : Tendsto ρ₂ atTop (𝓝 0))
    (htails : ∀ n m, ‖gaugeImage he u c hc (jetSmul he (hθ m) (k n))‖ ≤ ρ₁ m ∧
      ‖fieldMulL (frameVolume e) (scalarField (θ m)) (memLp_scalarField (hθ m))
        (tripleIncl he (D n))‖ ≤ ρ₂ m) :
    ∃ (φ : ℕ → ℕ) (g₁ g₂ : Lp TripleSpace 2 (frameVolume e)), StrictMono φ ∧
      Tendsto (fun n => tripleIncl he (jetCompL he functionTriple (k (φ n)))) atTop (𝓝 g₁) ∧
      Tendsto (fun n => tripleIncl he (D (φ n))) atTop (𝓝 g₂) := by
  set F := jetCompL he functionTriple (e := e)
  set IF := tripleIncl he ∘L F
  obtain ⟨φ₁, g₁, hφ₁, hg₁⟩ := exists_subseq_tendsto_tripleIncl hθ hθc
    (J := fun n => F (k n))
    (fun n => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hkn n) (norm_nonneg _)))
    (r := fun m => ‖IF‖ * (C * ρ₁ m))
    (by simpa using (hρ₁.const_mul C).const_mul ‖IF‖) fun n m => by
      rw [fieldMulL_tripleIncl_functionTriple (hθ m)]
      exact (IF.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((hCb _).trans (mul_le_mul_of_nonneg_left (htails n m).1 hC)) (norm_nonneg _))
  obtain ⟨φ₂, g₂, hφ₂, hg₂⟩ := exists_subseq_tendsto_tripleIncl hθ hθc
    (J := fun n => D (φ₁ n)) (fun n => hR _) hρ₂ fun n m => (htails _ m).2
  exact ⟨fun n => φ₁ (φ₂ n), g₁, g₂, hφ₁.comp hφ₂, hg₁.comp hφ₂.tendsto_atTop, hg₂⟩

include hu hc in
/-- **Compactness in the screened gauge.**  Configurations with uniformly small tails on which the
equations tend to zero in `L²` have a subsequence of conjugates with differences from the
reference, which need not be a monopole, converging in `L²_1`. -/
theorem exists_screened_subseq_of_tendsto (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (hZ : MemLp (gaugeDefect he u c) ∞ (frameVolume e))
    (hZs : ContMDiff I 𝓘(ℝ, TripleSpace →L[ℝ] TripleSpace) ∞ (gaugeDefect he u c))
    (hres₀ : MemLp (fun x => seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x)) 2
      (frameVolume e))
    (hinj : ∀ k, gaugeImage he u c hc k = 0 → k = 0)
    (hsob : ∃ S : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {f : ℕ → M → C₇} (hf : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f n))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hres : ∀ n, eLpNorm (fun x => seibergWittenAt he u η x
      (f n x, fun i => frameDeriv e i (f n) x)) 2 (frameVolume e) ≤ ENNReal.ofReal (ε n))
    (hdf2 : ∀ n i,
      MemLp (fun x => frameDeriv e i (f n) x - frameDeriv e i c x) 2 (frameVolume e))
    {M₂ M₄ : ℝ≥0} (hM₂ : ∀ n, eLpNorm (fun x => f n x - c x) 2 (frameVolume e) ≤ M₂)
    (hM₄ : ∀ n, eLpNorm (fun x => (f n x).1 - (c x).1) 4 (frameVolume e) ≤ M₄)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (htail : ∀ (n m : ℕ), eLpNorm (fun x => f n x - c x) 2
      ((frameVolume e).restrict {x | (m : ℝ) < τ x}) ≤ ENNReal.ofReal (r m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (f' : ℕ → M → C₇) (D : ℕ → ↥(frameSobolevJets V₈ he))
      (D₀ : ↥(frameSobolevJets V₈ he)),
      (∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f' n) ∧
        (∀ x, ‖seibergWittenAt he u η x (f' n x, fun i => frameDeriv e i (f' n) x)‖ =
          ‖seibergWittenAt he u η x (f (φ n) x, fun i => frameDeriv e i (f (φ n)) x)‖) ∧
        IsConjugate he (u, f (φ n)) (u, f' n) ∧
        ∀ᵐ x ∂frameVolume e, (D n).1 x = (pairToTriple (f' n x - c x),
          fun i => frameDeriv e i (fun y => pairToTriple (f' n y - c y)) x)) ∧
      Tendsto D atTop (𝓝 D₀) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  obtain ⟨S, hS⟩ := hsob
  obtain ⟨Λ, S₄, hS₄, hΛ, hΛn⟩ := exists_jetFour hS
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_gaugeImage hc hend hs hlim hinj
  obtain ⟨B, hB0, hB⟩ := hend.exists_norm_le_of_tendsto
    (g := fun x => (c x).1) (continuous_fst.comp hcs.continuous)
    ((continuous_fst.tendsto _).comp hlim)
  obtain ⟨N, -, hN⟩ := hend.exists_bound_frameDeriv_direction hu
  have hsm : ∀ n, AEStronglyMeasurable (fun x => f n x - c x) (frameVolume e) := fun n =>
    ((hf n).continuous.sub hcs.continuous).aestronglyMeasurable
  have hsm' : ∀ n, AEStronglyMeasurable (fun x => (f n x).1 - (c x).1) (frameVolume e) := fun n =>
    ((continuous_fst.comp (hf n).continuous).sub
      (continuous_fst.comp hcs.continuous)).aestronglyMeasurable
  choose w k b D hw hk horth hPk hb hD hDeq using fun n =>
    exists_gaugeFixed (η := η) hu hc hend hs hlim hcs hZ hZs hC hCb hS hB hN (hf n)
      ⟨hsm n, (hM₂ n).trans_lt ENNReal.coe_lt_top⟩ (hdf2 n)
      ⟨hsm' n, (hM₄ n).trans_lt ENNReal.coe_lt_top⟩
  obtain ⟨K, Q, G₁, G₂, hK, hT, hQ⟩ := exists_screened_equation (he := he) hu hc
  let F := jetCompL he functionTriple (e := e)
  let a := ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  let a' := ‖(tripleEquiv.symm : TripleSpace →L[ℝ] V₈)‖
  have hM₂' : ∀ n, eLpNorm (fun x => f n x - c x) 2 (frameVolume e) ≤ ENNReal.ofReal M₂ :=
    fun n => (hM₂ n).trans_eq (ENNReal.ofReal_coe_nnreal).symm
  have hD' : ∀ n, ∀ᵐ x ∂frameVolume e,
      ((D n).1 x).1 = pairToTriple (phaseGauge he u (w n) (f n) x - c x) := fun n =>
    (hD n).mono fun x hx => congrArg Prod.fst hx
  have hest := fun n => screened_estimates hu hc hC hCb (hsm n) M₂.coe_nonneg (hM₂' n) (hk n)
    (horth n) (hPk n) (hb n) (hD' n)
  let Rk := C * (a * M₂)
  have hQn := fun n => norm_quadratic_screened_le hu hQ hS₄ hΛ hΛn (hsm' n) hB0 hB M₄.coe_nonneg
    ((hM₄ n).trans_eq (ENNReal.ofReal_coe_nnreal).symm) (hD' n) (hk n) (hest n).1
  have hε' : Tendsto (fun n => ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * max (ε n) 0) atTop
      (𝓝 0) := by
    simpa using (hε.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul
      ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖
  have hres' : ∀ n, eLpNorm (fun x => seibergWittenAt he u η x (phaseGauge he u (w n) (f n) x,
      fun i => frameDeriv e i (phaseGauge he u (w n) (f n)) x)) 2 (frameVolume e) ≤
      ENNReal.ofReal (max (ε n) 0) := fun n =>
    ((eLpNorm_congr_norm_ae (ae_of_all _ fun x =>
      norm_seibergWittenAt_phaseGauge hu hn (hf n) (hw n) x)).trans_le (hres n)).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨Θ, C₀, hC₀⟩ := exists_elliptic_estimate hc hend hs hlim
  set e₀ := -(tripleEquiv.toContinuousLinearMap ∘L pairToTriple).compLpL 2 (frameVolume e)
    (hres₀.toLp _)
  have he₀ : ∀ᵐ x ∂frameVolume e, e₀ x = -tripleEquiv (pairToTriple (seibergWittenAt he u η x
      (c x, fun i => frameDeriv e i c x))) := by
    filter_upwards [Lp.coeFn_neg ((tripleEquiv.toContinuousLinearMap ∘L pairToTriple).compLpL 2
        (frameVolume e) (hres₀.toLp _)),
      (tripleEquiv.toContinuousLinearMap ∘L pairToTriple).coeFn_compLpL (hres₀.toLp _),
      hres₀.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.neg_apply, h2, h3]
    rfl
  obtain ⟨⟨R, hR⟩, hconv⟩ := exists_tendsto_of_equation (P := tripleIncl he) (Θ := Θ) hC₀
    hS₄ hΛn Q G₁ G₂ e₀ (D := D) (z := fun n => tripleIncl he (F (k n)))
    (ε := fun n => ‖(tripleEquiv : V₈ →L[ℝ] TripleSpace)‖ * max (ε n) 0) hε'
    (fun n => hT _ _ _ _ _ _ _ _ he₀ (hk n) (hD' n) (hDeq n) (hΛ (D n)) _ (le_max_right _ _)
      (hres' n))
    (mul_nonneg hK (add_nonneg M₄.coe_nonneg (mul_nonneg hB0 (by positivity)))) hQn
    (fun n => (hest n).2.1) (Rz := ‖tripleIncl he ∘L F‖ * Rk)
    fun n => ((tripleIncl he ∘L F).le_opNorm (k n)).trans
      (mul_le_mul_of_nonneg_left (hest n).1 (norm_nonneg _))
  obtain ⟨θ, Cθ, hCθ, hθ⟩ := hend.exists_tailCutoff
  let ρ : ℕ → ℝ := fun m => a * max (r m) 0 + 2 * (2 * a * (Cθ / (m + 1)) * Rk)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => Cθ / (m + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul Cθ
    simpa using ((hr.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul a).add
      (((h1.const_mul (2 * a)).mul_const Rk).const_mul 2)
  have hρ₂ : Tendsto (fun m => a * max (r m) 0 + a * a' * ρ m) atTop (𝓝 0) := by
    simpa using ((hr.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul a).add
      (hρ.const_mul (a * a'))
  obtain ⟨φ, g₁, g₂, hφ, hg₁, hg₂⟩ := exists_subseq_values hc hC hCb (fun n => (hest n).1) hR
    (fun m => (hθ m).1) (fun m => (hθ m).2.1) hρ
    (ρ₂ := fun m => a * max (r m) 0 + a * a' * ρ m) hρ₂
    fun n m => (hest n).2.2 (hθ m).1 (fun x i => ((hθ m).2.2 x).2.2 i) (by positivity)
      (le_max_right _ _) ((eLpNorm_smul_le_restrict hend.contMDiff.continuous
        (fun x => ((hθ m).2.2 x).1) (fun x => ((hθ m).2.2 x).2.1) _).trans
        ((htail n m).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))))
  obtain ⟨D₀, hD₀⟩ := hconv φ hφ.tendsto_atTop hg₁ hg₂
  exact ⟨φ, hφ, fun n => phaseGauge he u (w (φ n)) (f (φ n)), fun n => D (φ n), D₀,
    fun n => ⟨contMDiff_phaseGauge hu (hf _) (hw _),
      norm_seibergWittenAt_phaseGauge hu hn (hf _) (hw _),
      isConjugate_phaseGauge hu hn (hw _), hD _⟩, hD₀⟩

include hu hc in
/-- **Compactness of monopoles in the screened gauge.**  Monopoles near the reference with
uniformly small tails have a subsequence of conjugates converging to it up to a class of `L²_1`. -/
theorem exists_screened_subseq (hend : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)))
    (hcs : ContMDiff I 𝓘(ℝ, C₇) ∞ c)
    (heq : ∀ x, seibergWittenAt he u η x (c x, fun i => frameDeriv e i c x) = 0)
    (hinj : ∀ k, gaugeImage he u c hc k = 0 → k = 0)
    (hsob : ∃ S : ℝ≥0, ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {f : ℕ → M → C₇} (hf : ∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f n))
    (hfeq : ∀ n x, seibergWittenAt he u η x (f n x, fun i => frameDeriv e i (f n) x) = 0)
    (hdf2 : ∀ n i,
      MemLp (fun x => frameDeriv e i (f n) x - frameDeriv e i c x) 2 (frameVolume e))
    {M₂ M₄ : ℝ≥0} (hM₂ : ∀ n, eLpNorm (fun x => f n x - c x) 2 (frameVolume e) ≤ M₂)
    (hM₄ : ∀ n, eLpNorm (fun x => (f n x).1 - (c x).1) 4 (frameVolume e) ≤ M₄)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (htail : ∀ (n m : ℕ), eLpNorm (fun x => f n x - c x) 2
      ((frameVolume e).restrict {x | (m : ℝ) < τ x}) ≤ ENNReal.ofReal (r m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (f' : ℕ → M → C₇) (D : ℕ → ↥(frameSobolevJets V₈ he))
      (D₀ : ↥(frameSobolevJets V₈ he)),
      (∀ n, ContMDiff I 𝓘(ℝ, C₇) ∞ (f' n) ∧
        (∀ x, seibergWittenAt he u η x (f' n x, fun i => frameDeriv e i (f' n) x) = 0) ∧
        IsConjugate he (u, f (φ n)) (u, f' n) ∧
        ∀ᵐ x ∂frameVolume e, (D n).1 x = (pairToTriple (f' n x - c x),
          fun i => frameDeriv e i (fun y => pairToTriple (f' n y - c y)) x)) ∧
      Tendsto D atTop (𝓝 D₀) := by
  obtain ⟨φ, hφ, f', D, D₀, h, hD₀⟩ := exists_screened_subseq_of_tendsto (η := η) hu hc hend hs
    hlim hcs (memLp_gaugeDefect_of_monopole heq)
    (by rw [gaugeDefect_eq_zero heq]; exact contMDiff_const)
    (MemLp.zero.ae_eq (ae_of_all _ fun x => (heq x).symm))
    hinj hsob hf (ε := fun _ => 0) tendsto_const_nhds
    (fun n => by simp [hfeq n]) hdf2 hM₂ hM₄ hr htail
  exact ⟨φ, hφ, f', D, D₀, fun n => ⟨(h n).1, fun x => norm_eq_zero.1
    (((h n).2.1 x).trans (by simp [hfeq (φ n) x])), (h n).2.2⟩, hD₀⟩

end SeibergWitten.Cylinder

end
