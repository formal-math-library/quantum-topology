/-
The inequality of Gårding for quaternion valued functions and for one-forms on a framed manifold.
-/
import Canon.Lemmas.SeibergWitten.Compactness.DiracSquare
import Canon.Lemmas.SeibergWitten.Compactness.MeanConvergence

/-!
# The inequality of Gårding in a frame

On a closed three-manifold with a frame `e` the weak derivatives along the frame of a quaternion
valued function `f` of class `L²_1` are bounded in square mean by the Clifford contraction
`∑ εᵢ * e i f` and by `f`.  For the imaginary quaternion of a one-form the contraction has the
real part `-∑ e i (a i)` and the imaginary parts `e i (a j) - e j (a i)`, so the derivatives of
a one-form are bounded by its divergence, its skew derivatives and itself.

## Main results

* `SeibergWitten.exists_integral_norm_sq_deriv_le`: the inequality for quaternion valued
  functions.
* `SeibergWitten.exists_integral_sq_oneForm_deriv_le`: the inequality for one-forms.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

/-- The norm of the Clifford contraction of the derivatives of a one-form. -/
theorem norm_sq_sum_clifford_imQ (g : Fin 3 → Fin 3 → ℝ) :
    ‖∑ i, clifford (Pi.single i 1) (imQ (g i))‖ ^ 2 = (∑ i, g i i) ^ 2
      + ∑ k : Fin 3, (g (k + 1) (k + 2) - g (k + 2) (k + 1)) ^ 2 := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [clifford, Fin.sum_univ_three, zero_add, e11, e12, e21, e22]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The squared norm of an imaginary quaternion. -/
theorem norm_sq_imQ (v : Fin 3 → ℝ) : ‖imQ v‖ ^ 2 = ∑ j, v j ^ 2 := by
  rw [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The inequality of Gårding for smooth functions. -/
theorem exists_integral_norm_sq_frameDeriv_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ∫ x, ∑ i, ‖frameDeriv e i f x‖ ^ 2 ∂frameVolume e ≤
        2 * ∫ x, ‖∑ i, clifford (Pi.single i 1) (frameDeriv e i f x)‖ ^ 2 ∂frameVolume e
          + C * ∫ x, ‖f x‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  set R : Fin 3 → M → (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ] := fun k x =>
    squareRemainder (fun i j m => structureFunction he i j m x)
      (fun i => frameDivergence he i x) 0 (fun _ _ => 0) k with hR
  have hRc : ∀ k, Continuous (R k) := fun k => by
    have hc : ∀ i j m, Continuous (structureFunction he i j m) := fun i j m =>
      (contMDiff_structureFunction he i j m).continuous
    have hδ := fun i => continuous_frameDivergence he i
    simp only [hR, squareRemainder, leftCurvature, Pi.zero_apply]
    fun_prop
  have hb : ∀ k, ∃ K : ℝ, ∀ x, ‖R k x‖ ≤ K := fun k => by
    have hc : Continuous fun x => ‖R k x‖ :=
      (continuous_norm (E := (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ])).comp (f := R k) (hRc k :)
    obtain ⟨K, hK⟩ := (isCompact_range hc).bddAbove
    exact ⟨K, fun x => hK ⟨x, rfl⟩⟩
  choose K' hK' using hb
  set K := ∑ k, |K' k|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hK : ∀ k x, ‖R k x‖ ≤ K := fun k x => (hK' k x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (K' k)) (Finset.mem_univ k)))
  refine ⟨6 * K + 27 * K ^ 2, by positivity, fun f hf => ?_⟩
  have key := integral_norm_sq_dirac_eq (0 : Fin 3 → M → ℍ[ℝ]) 0 f he
    (fun i => contMDiff_const) (fun i => contMDiff_const) (fun i x => rfl) hf
  have hW : ∀ x, covariantField (0 : Fin 3 → M → ℍ[ℝ]) 0 f e x = fun i => frameDeriv e i f x :=
    fun x => funext fun i => by simp [covariantField, covariantJet]
  have hz : ∀ i (x : M), frameDeriv e i (0 : M → ℍ[ℝ]) x = 0 := fun i x =>
    frameDeriv_fun_const e i 0 x
  simp only [hW, Pi.zero_apply, hz, rightCurvature] at key
  simp only [smul_zero, sub_self, Finset.sum_const_zero, mul_zero, add_zero, map_zero]
    at key
  have hdc : ∀ i, Continuous (frameDeriv e i f) := fun i =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf).continuous
  have hfc := hf.continuous
  have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (frameVolume e) := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcR : Continuous fun x => ∑ k, ⟪f x, R k x (f x, fun i => frameDeriv e i f x)⟫ := by
    fun_prop
  have hcD : Continuous fun x => ‖∑ i, clifford (Pi.single i 1) (frameDeriv e i f x)‖ ^ 2 := by
    simp only [clifford]
    fun_prop
  have hcV : Continuous fun x => ∑ i, ‖frameDeriv e i f x‖ ^ 2 := by fun_prop
  change ∫ x, (‖∑ i, clifford (Pi.single i 1) (frameDeriv e i f x)‖ ^ 2
    - (∑ i, ‖frameDeriv e i f x‖ ^ 2)
    - ∑ k, ⟪f x, R k x (f x, fun i => frameDeriv e i f x)⟫) ∂frameVolume e = 0 at key
  have hpt : ∀ x, ∑ i, ‖frameDeriv e i f x‖ ^ 2 ≤
      2 * (‖∑ i, clifford (Pi.single i 1) (frameDeriv e i f x)‖ ^ 2)
        + (6 * K + 27 * K ^ 2) * ‖f x‖ ^ 2
        - 2 * (‖∑ i, clifford (Pi.single i 1) (frameDeriv e i f x)‖ ^ 2
          - (∑ i, ‖frameDeriv e i f x‖ ^ 2)
          - ∑ k, ⟪f x, R k x (f x, fun i => frameDeriv e i f x)⟫) := by
    intro x
    have hRb : ∀ k, -⟪f x, R k x (f x, fun i => frameDeriv e i f x)⟫ ≤
        K * ‖f x‖ * (‖f x‖ + ∑ i, ‖frameDeriv e i f x‖) := fun k => by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      rw [mul_comm K, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((R k x).le_opNorm _).trans
        (mul_le_mul (hK k x) ?_ (norm_nonneg _) hK0)) (norm_nonneg _)
      refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _),
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      exact (Finset.single_le_sum (fun i _ => norm_nonneg (frameDeriv e i f x))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))
    have hy : ∀ i, 6 * K * ‖f x‖ * ‖frameDeriv e i f x‖ ≤
        ‖frameDeriv e i f x‖ ^ 2 + 9 * K ^ 2 * ‖f x‖ ^ 2 := fun i => by
      nlinarith [sq_nonneg (‖frameDeriv e i f x‖ - 3 * K * ‖f x‖)]
    have h0 := hRb 0; have h1 := hRb 1; have h2 := hRb 2
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
    simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
    linarith
  have hle := integral_mono (hint hcV) (hint (((hcD.const_mul 2).add
    (by fun_prop : Continuous fun x => (6 * K + 27 * K ^ 2) * ‖f x‖ ^ 2)).sub
      (((hcD.sub hcV).sub hcR).const_mul 2))) hpt
  rw [integral_sub' (hint ((hcD.const_mul 2).add (by fun_prop)))
      (hint (((hcD.sub hcV).sub hcR).const_mul 2)),
    integral_add' (hint (hcD.const_mul 2)) (hint (by fun_prop))] at hle
  simp only [Pi.sub_apply, integral_const_mul, key, mul_zero, sub_zero] at hle
  exact hle

/-- **The inequality of Gårding.** -/
theorem exists_integral_norm_sq_deriv_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℍ[ℝ]) (g : Fin 3 → M → ℍ[ℝ]), MemLp f 2 (frameVolume e) →
      (∀ i, MemLp (g i) 2 (frameVolume e)) → (∀ i, IsWeakFrameDeriv he i f (g i)) →
      ∫ x, ∑ i, ‖g i x‖ ^ 2 ∂frameVolume e ≤
        2 * ∫ x, ‖∑ i, clifford (Pi.single i 1) (g i x)‖ ^ 2 ∂frameVolume e
          + C * ∫ x, ‖f x‖ ^ 2 ∂frameVolume e := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_norm_sq_frameDeriv_le he
  refine ⟨C, hC0, fun f g hf hg hfg => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨w, hw, hw2, hdw⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hf hg hfg
  have hmem : ∀ {g : M → ℍ[ℝ]}, Continuous g → MemLp g 2 (frameVolume e) := fun hg =>
    hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf' : ConvergesInMean 2 (frameVolume e) w f := ⟨fun n => hmem (hw n).continuous, hf, hw2⟩
  have hg' : ∀ i, ConvergesInMean 2 (frameVolume e) (fun n => frameDeriv e i (w n)) (g i) :=
    fun i => ⟨fun n => hmem (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) (hw n)).continuous, hg i, hdw i⟩
  set L := fun i => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))
  have hD : ConvergesInMean 2 (frameVolume e)
      (fun n x => ∑ i, clifford (Pi.single i 1) (frameDeriv e i (w n) x))
      fun x => ∑ i, clifford (Pi.single i 1) (g i x) := by
    refine ((((hg' 0).clm (L 0)).add ((hg' 1).clm (L 1))).add ((hg' 2).clm (L 2))).congr
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;>
      simp [L, clifford, Fin.sum_univ_three]
  have ht : ∀ {F : ℕ → M → ℍ[ℝ]} {h : M → ℍ[ℝ]}, ConvergesInMean 2 (frameVolume e) F h →
      Tendsto (fun n => ∫ x, ‖F n x‖ ^ 2 ∂frameVolume e) atTop
        (𝓝 (∫ x, ‖h x‖ ^ 2 ∂frameVolume e)) := fun hF => by
    simpa only [real_inner_self_eq_norm_sq] using (hF.tendsto_integral_inner hF).2.2
  have hsum : ∀ {h : Fin 3 → M → ℍ[ℝ]}, (∀ i, MemLp (h i) 2 (frameVolume e)) →
      ∫ x, ∑ i, ‖h i x‖ ^ 2 ∂frameVolume e = ∑ i, ∫ x, ‖h i x‖ ^ 2 ∂frameVolume e := fun hh =>
    integral_finsetSum _ fun i _ => (hh i).norm.integrable_sq
  rw [hsum hg]
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ fun i _ => ht (hg' i))
    (((ht hD).const_mul 2).add ((ht hf').const_mul C)) fun n => ?_
  rw [← hsum fun i => (hg' i).1 n]
  exact hC (w n) (hw n)

/-- **The inequality of Gårding for one-forms**, given by their components in the frame. -/
theorem exists_integral_sq_oneForm_deriv_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : M → Fin 3 → ℝ) (g : Fin 3 → M → Fin 3 → ℝ),
      MemLp a 2 (frameVolume e) → (∀ i, MemLp (g i) 2 (frameVolume e)) →
      (∀ i, IsWeakFrameDeriv he i a (g i)) →
      ∫ x, ∑ i, ∑ j, g i x j ^ 2 ∂frameVolume e ≤
        2 * ∫ x, ((∑ i, g i x i) ^ 2
            + ∑ k : Fin 3, (g (k + 1) x (k + 2) - g (k + 2) x (k + 1)) ^ 2) ∂frameVolume e
          + C * ∫ x, ∑ j, a x j ^ 2 ∂frameVolume e := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_norm_sq_deriv_le he
  refine ⟨C, hC0, fun a g ha hg hag => ?_⟩
  have h := hC (fun x => imQCLM (a x)) (fun i x => imQCLM (g i x)) (imQCLM.comp_memLp' ha)
    (fun i => imQCLM.comp_memLp' (hg i)) fun i => (hag i).clm_comp imQCLM
  simpa only [imQCLM_apply, norm_sq_imQ, norm_sq_sum_clifford_imQ (fun i => g i _)] using h

end SeibergWitten
