/-
The elliptic estimate of the transported linear part on co-closed one-forms.
-/
import Canon.Lemmas.SeibergWitten.Compactness.UniformBound
import Canon.Lemmas.SeibergWitten.FrameTransport.Operators
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces

/-!
# The elliptic estimate in the slice

For a frame `e'` read in the variables of `e`, a configuration whose one-form is co-closed in `e`
is bounded in `L²_1` by the transported linear part of the Seiberg-Witten map and by its value,
both in `L²`.  This is the inequality of Gårding of `e'` for the spinor and of `e` for the
one-form.

## Main results

* `SeibergWitten.exists_norm_le_transportLinear`: the estimate.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten

/-- The square of the norm of a combination of three vectors by bounded scalars. -/
theorem norm_sq_sum_smul_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Fin 3 → ℝ} {K : ℝ} (hK : ∀ j, |s j| ≤ K) (v : Fin 3 → V) :
    ‖∑ j, s j • v j‖ ^ 2 ≤ 3 * K ^ 2 * ∑ j, ‖v j‖ ^ 2 := by
  have h : ‖∑ j, s j • v j‖ ≤ K * (‖v 0‖ + ‖v 1‖ + ‖v 2‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun j => K * ‖v j‖) fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK j) (norm_nonneg _)).trans_eq ?_)
    simp only [Fin.sum_univ_three]
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, Fin.sum_univ_three, mul_comm 3 (K ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), sq_nonneg (‖v 1‖ - ‖v 2‖), sq_nonneg (‖v 2‖ - ‖v 0‖)]

/-- The square of a sum of two non-negative numbers bounded by constants times numbers. -/
theorem sq_le_of_le_add {z a b K : ℝ} (hz : 0 ≤ z) (h : z ≤ K * a + K * b) :
    z ^ 2 ≤ 2 * K ^ 2 * (a ^ 2 + b ^ 2) :=
  (pow_le_pow_left₀ hz h 2).trans (by nlinarith [sq_nonneg (K * a - K * b)])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ E] in
/-- The inverse of the ratio of the volumes of two frames of a closed manifold is bounded. -/
theorem exists_inv_frameRatio_le (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (frameRatio he e' x)⁻¹ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range ((contMDiff_frameRatio he he').continuous.inv₀
    fun x => (frameRatio_pos he he' x).ne')).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- One bound for the coefficients of the linear part. -/
theorem exists_bound_linearCoefficients (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u' : (x : M) → TangentSpace I x}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u')) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, (frameRatio he e' x)⁻¹ ≤ K ∧
      (∀ i j, |(frameMatrix he e' x)⁻¹ i j| ≤ K) ∧
      (∀ i, ‖spinCoeff he' i x‖ ≤ K ∧ ‖baseConnection he' u' i x‖ ≤ K) ∧
      (∀ i, |frameDivergence he i x| ≤ K) ∧ ∀ i j k, |structureFunction he i j k x| ≤ K := by
  have hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he e' p.2 i j := fun i j =>
    contMDiff_family_of_point (contMDiff_frameMatrix he he' i j)
  have hc : ∀ {W : Type} [SeminormedAddCommGroup W] {F : M → W}, Continuous F →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖F x‖ ≤ K := fun {W} _ {F} hF => by
    obtain ⟨K, hK0, hK⟩ := exists_norm_le_family (F := fun _ => F) (hF.comp continuous_snd)
      (isCompact_singleton (x := (0 : ℝ)))
    exact ⟨K, hK0, hK 0 rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_inv_frameRatio_le he he'
  have hfix : ∀ {W : Type} [TopologicalSpace W] {F : ℝ → M → W},
      Continuous (fun p : ℝ × M => F p.1 p.2) → Continuous (F 0) := fun hF =>
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K₁, hK₁0, hK₁⟩ := hc (F := fun x i j => (frameMatrix he e' x)⁻¹ i j)
    (continuous_pi fun i => continuous_pi fun j =>
      hfix (F := fun _ x => (frameMatrix he e' x)⁻¹ i j)
      (contMDiff_inv_frameMatrix_family he (e' := fun _ => e') (fun _ => he') hA i j).continuous)
  obtain ⟨K₂, hK₂0, hK₂⟩ := hc (F := fun x i => (spinCoeff he' i x, baseConnection he' u' i x))
    (continuous_pi fun i => hfix (F := fun _ x => (spinCoeff he' i x, baseConnection he' u' i x))
      ((contMDiff_spinCoeff_family he (e' := fun _ => e') (fun _ => he') hA i).continuous.prodMk
        (contMDiff_baseConnection_family he (e' := fun _ => e') (fun _ => he') hA
          (u := fun _ => u') (contMDiff_family_of_point hn) i).continuous))
  obtain ⟨K₃, hK₃0, hK₃⟩ := hc
    (F := fun x i => (frameDivergence he i x, fun j k => structureFunction he i j k x))
    (continuous_pi fun i => (continuous_frameDivergence he i).prodMk
      (continuous_pi fun j => continuous_pi fun k =>
        (contMDiff_structureFunction he i j k).continuous))
  refine ⟨C + K₁ + K₂ + K₃, by linarith, fun x => ?_⟩
  have b₁ := hK₁ x; have b₂ := hK₂ x; have b₃ := hK₃ x
  refine ⟨(hC x).trans (by linarith), fun i j => ?_, fun i => ⟨?_, ?_⟩, fun i => ?_,
    fun i j k => ?_⟩
  · exact (((norm_le_pi_norm (fun j => (frameMatrix he e' x)⁻¹ i j) j).trans
      (norm_le_pi_norm (fun i j => (frameMatrix he e' x)⁻¹ i j) i)).trans b₁).trans (by linarith)
  · exact (((norm_fst_le (spinCoeff he' i x, baseConnection he' u' i x)).trans (norm_le_pi_norm
      (fun i => (spinCoeff he' i x, baseConnection he' u' i x)) i)).trans b₂).trans (by linarith)
  · exact (((norm_snd_le (spinCoeff he' i x, baseConnection he' u' i x)).trans (norm_le_pi_norm
      (fun i => (spinCoeff he' i x, baseConnection he' u' i x)) i)).trans b₂).trans (by linarith)
  · exact (((norm_fst_le (frameDivergence he i x, fun j k => structureFunction he i j k x)).trans
      (norm_le_pi_norm (fun i => (frameDivergence he i x,
        fun j k => structureFunction he i j k x)) i)).trans b₃).trans (by linarith)
  · exact ((((norm_le_pi_norm (fun k => structureFunction he i j k x) k).trans
      ((norm_le_pi_norm (fun j k => structureFunction he i j k x) j).trans
        (norm_snd_le (frameDivergence he i x, fun j k => structureFunction he i j k x)))).trans
      (norm_le_pi_norm (fun i => (frameDivergence he i x,
        fun j k => structureFunction he i j k x)) i)).trans b₃).trans (by linarith)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The Clifford contraction of the derivatives is bounded by the weighted Dirac operator. -/
theorem norm_sum_clifford_le (he' : IsLocalFrameOn I E ∞ e' univ)
    {u' : (x : M) → TangentSpace I x} {x : M} {ρ K : ℝ} (hρ : 0 < ρ) (hρK : ρ⁻¹ ≤ K)
    (hS : ∀ i, ‖spinCoeff he' i x‖ ≤ K ∧ ‖baseConnection he' u' i x‖ ≤ K)
    (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    ‖∑ i, clifford (Pi.single i 1) (dψ i)‖ ≤
      K * ‖ρ • dirac he' u' x 0 ψ dψ‖ + K * (6 * ‖ψ‖) := by
  set D := dirac he' u' x 0 ψ dψ with hD
  have hw : ∀ i, spinorDeriv he' u' x 0 ψ dψ i =
      dψ i + ((1 / 2 : ℝ) • (spinCoeff he' i x * ψ) + ψ * baseConnection he' u' i x) := fun i => by
    simp only [spinorDeriv, baseConnection, mul_assoc, neg_smul, mul_neg, mul_smul_comm,
      Pi.zero_apply, zero_div, zero_smul, sub_zero]
    abel
  have hsum : ∑ i, clifford (Pi.single i 1) (dψ i) = D - ∑ i, clifford (Pi.single i 1)
      ((1 / 2 : ℝ) • (spinCoeff he' i x * ψ) + ψ * baseConnection he' u' i x) := by
    rw [hD, dirac, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw i, clifford_add, add_sub_cancel_right]
  have h1 : ‖D‖ ≤ K * ‖ρ • D‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    calc (1 : ℝ) = ρ⁻¹ * ρ := (inv_mul_cancel₀ hρ.ne').symm
      _ ≤ K * ρ := mul_le_mul_of_nonneg_right hρK hρ.le
  have h2 : ∀ i, ‖clifford (Pi.single i 1)
      ((1 / 2 : ℝ) • (spinCoeff he' i x * ψ) + ψ * baseConnection he' u' i x)‖ ≤
      2 * K * ‖ψ‖ := fun i => by
    have hu : ‖imQ (Pi.single i 1 : Fin 3 → ℝ)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_imQ]
      fin_cases i <;> simp [Fin.sum_univ_three]
    rw [clifford, norm_mul, hu, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e1 := mul_le_mul_of_nonneg_right (hS i).1 (norm_nonneg ψ)
    have e2 := mul_le_mul_of_nonneg_left (hS i).2 (norm_nonneg ψ)
    have e3 : 0 ≤ ‖spinCoeff he' i x‖ * ‖ψ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  rw [hsum]
  refine (norm_sub_le _ _).trans (add_le_add h1 ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
/-- The divergence and the skew derivatives are bounded by the form row and the value. -/
theorem sq_divergence_skew_le (he : IsLocalFrameOn I E ∞ e univ) {x : M} {K : ℝ} (hK0 : 0 ≤ K)
    (hδ : ∀ i, |frameDivergence he i x| ≤ K)
    (hc : ∀ i j k, |structureFunction he i j k x| ≤ K) {a y : Fin 3 → ℝ}
    {g : Fin 3 → Fin 3 → ℝ} (hdiv : ∑ i, (g i i + frameDivergence he i x * a i) = 0)
    (hy : ∀ l, y l = -(g (l + 1) (l + 2) - g (l + 2) (l + 1)
      - ∑ n, structureFunction he (l + 1) (l + 2) n x * a n)) :
    (∑ i, g i i) ^ 2 + ∑ k : Fin 3, (g (k + 1) (k + 2) - g (k + 2) (k + 1)) ^ 2 ≤
      (6 + 63 * K ^ 2) * (‖y‖ ^ 2 + ‖a‖ ^ 2) := by
  have hd : (∑ i, g i i) ^ 2 ≤ 9 * K ^ 2 * ‖a‖ ^ 2 := by
    rw [Finset.sum_add_distrib] at hdiv
    rw [eq_neg_of_add_eq_zero_left hdiv, neg_sq, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_mul_le hδ hK0) 2).trans_eq ?_
    ring
  have hk : ∀ l, (g (l + 1) (l + 2) - g (l + 2) (l + 1)) ^ 2 ≤
      2 * ‖y‖ ^ 2 + 18 * K ^ 2 * ‖a‖ ^ 2 := fun l => by
    have h1 : |y l| ≤ ‖y‖ := norm_le_pi_norm y l
    have h2 := abs_sum_mul_le (v := a) (hc (l + 1) (l + 2)) hK0
    have h3 : |g (l + 1) (l + 2) - g (l + 2) (l + 1)| ≤ ‖y‖ + 3 * K * ‖a‖ := by
      have h := hy l
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
    nlinarith [sq_nonneg (‖y‖ - 3 * K * ‖a‖)]
  have h0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  have h1 : 0 ≤ K ^ 2 * ‖y‖ ^ 2 := by positivity
  have h2 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  rw [Fin.sum_univ_three (f := fun k : Fin 3 => (g (k + 1) (k + 2) - g (k + 2) (k + 1)) ^ 2)]
  linarith [hk 0, hk 1, hk 2]

/-- A continuous linear image of a square integrable function has an integrable squared norm. -/
theorem integrable_norm_sq_comp {α V W : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure α} {F : α → V}
    (hF : MemLp F 2 μ) (P : V →L[ℝ] W) : Integrable (fun x => ‖P (F x)‖ ^ 2) μ :=
  (P.comp_memLp' hF).norm.integrable_sq

/-- The inequality of Gårding in the slice, for the spinor, moved to the volume of `e`. -/
theorem exists_spinor_deriv_le (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u' : (x : M) → TangentSpace I x}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Configuration he) (y : M → ℍ[ℝ]),
      (∀ᵐ x ∂frameVolume e, y x = frameRatio he e' x •
        dirac he' u' x 0 (f.1 x).1.1 (fun i => ∑ k, frameMatrix he e' x i k • ((f.1 x).2 k).1)) →
      MemLp y 2 (frameVolume e) →
      ∫ x, ∑ i, ‖((f.1 x).2 i).1‖ ^ 2 ∂frameVolume e ≤
        C * ∫ x, (‖y x‖ ^ 2 + ‖(f.1 x).1.1‖ ^ 2) ∂frameVolume e := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_linearCoefficients he he' hn
  obtain ⟨CG, hCG0, hCG⟩ := exists_integral_norm_sq_deriv_le he'
  obtain ⟨Ce, hCe0, hCe⟩ := exists_inv_frameRatio_le he he'
  obtain ⟨Ct, hCt0, hCt⟩ := exists_inv_frameRatio_le he' he
  refine ⟨9 * K ^ 2 * (Ce * (Ct * (2 * (2 * K ^ 2 * 36) + CG))), by positivity,
    fun f y hy hym => ?_⟩
  obtain ⟨T, hT⟩ := exists_configurationTransport he he'
  set c := T f
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  have hac' := frameVolume_absolutelyContinuous_of_frames he he'
  have hTe : ∀ᵐ x ∂frameVolume e, c.1 x = transportJet he e' x (f.1 x) := hac (hT f)
  set π := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set P₀ := π.comp (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ))
    (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))
  set P : Fin 3 → ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) →L[ℝ] ℍ[ℝ] :=
    fun i => π.comp ((ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ)) i).comp
      (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ)) (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))))
  have hm₀ : MemLp (fun x => (c.1 x).1.1) 2 (frameVolume e') := P₀.comp_memLp' (Lp.memLp c.1)
  have hmi : ∀ i, MemLp (fun x => ((c.1 x).2 i).1) 2 (frameVolume e') := fun i =>
    (P i).comp_memLp' (Lp.memLp c.1)
  have hG := hCG (fun x => (c.1 x).1.1) (fun i x => ((c.1 x).2 i).1) hm₀ hmi
    fun i => (c.2 i).clm_comp π
  -- integrability of the three quantities for both volumes
  have iy : Integrable (fun x => ‖y x‖ ^ 2 + ‖(f.1 x).1.1‖ ^ 2) (frameVolume e) :=
    hym.norm.integrable_sq.fun_add (integrable_norm_sq_comp (Lp.memLp f.1) P₀)
  obtain ⟨iy', hy'⟩ := integral_le_mul_integral_of_frames he' he hCt iy fun x =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have iV' : Integrable (fun x => ∑ i, ‖((c.1 x).2 i).1‖ ^ 2) (frameVolume e') :=
    integrable_finsetSum Finset.univ fun i _ => integrable_norm_sq_comp (Lp.memLp c.1) (P i)
  obtain ⟨iV, hV⟩ := integral_le_mul_integral_of_frames he he' hCe iV' fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the contraction
  have hpt : ∀ᵐ x ∂frameVolume e', ‖∑ i, clifford (Pi.single i 1) ((c.1 x).2 i).1‖ ^ 2 ≤
      2 * K ^ 2 * 36 * (‖y x‖ ^ 2 + ‖(f.1 x).1.1‖ ^ 2) := by
    filter_upwards [hac' hy, hT f] with x h1 h2
    have h3 : ∀ i, ((c.1 x).2 i).1 = ∑ k, frameMatrix he e' x i k • ((f.1 x).2 k).1 := fun i => by
      rw [show c.1 x = transportJet he e' x (f.1 x) from h2]
      rfl
    simp only [h3]
    have h := sq_le_of_le_add (norm_nonneg _) (norm_sum_clifford_le he' (u' := u')
      (frameRatio_pos he he' x) (hK x).1 (hK x).2.2.1 (f.1 x).1.1
      fun i => ∑ k, frameMatrix he e' x i k • ((f.1 x).2 k).1)
    rw [show y x = _ from h1]
    refine h.trans ?_
    rw [mul_assoc (2 * K ^ 2) 36, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg ‖frameRatio he e' x • dirac he' u' x 0 (f.1 x).1.1
      (fun i => ∑ k, frameMatrix he e' x i k • ((f.1 x).2 k).1)‖]
  have iD : Integrable (fun x => ‖∑ i, clifford (Pi.single i 1) ((c.1 x).2 i).1‖ ^ 2)
      (frameVolume e') :=
    (memLp_finsetSum Finset.univ fun i _ =>
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1))).comp_memLp'
        (hmi i))).norm.integrable_sq
  have h1 := integral_mono_ae iD (iy'.const_mul _) hpt
  have h2 : ∫ x, ‖(c.1 x).1.1‖ ^ 2 ∂frameVolume e' ≤
      ∫ x, (‖y x‖ ^ 2 + ‖(f.1 x).1.1‖ ^ 2) ∂frameVolume e' := by
    refine integral_mono_ae (integrable_norm_sq_comp (Lp.memLp c.1) P₀) iy' ?_
    filter_upwards [hT f] with x hx
    rw [show c.1 x = transportJet he e' x (f.1 x) from hx]
    exact le_add_of_nonneg_left (sq_nonneg ‖y x‖)
  rw [integral_const_mul] at h1
  set Y := ∫ x, (‖y x‖ ^ 2 + ‖(f.1 x).1.1‖ ^ 2) ∂frameVolume e'
  have h3 : ∫ x, ∑ i, ‖((c.1 x).2 i).1‖ ^ 2 ∂frameVolume e' ≤
      (2 * (2 * K ^ 2 * 36) + CG) * Y := by
    have := mul_le_mul_of_nonneg_left h2 hCG0
    linarith
  have h4 : ∀ᵐ x ∂frameVolume e, ∑ i, ‖((f.1 x).2 i).1‖ ^ 2 ≤
      9 * K ^ 2 * ∑ i, ‖((c.1 x).2 i).1‖ ^ 2 := by
    filter_upwards [hTe] with x hx
    have hd : ∀ i, ((f.1 x).2 i).1 = ∑ j, (frameMatrix he e' x)⁻¹ i j • ((c.1 x).2 j).1 :=
      fun i => by
        rw [hx]
        exact (sum_inv_smul_sum_smul (isUnit_det_frameMatrix he he' x)
          (fun k => ((f.1 x).2 k).1) i).symm
    refine (Finset.sum_le_sum
      (g := fun _ => 3 * K ^ 2 * ∑ i, ‖((c.1 x).2 i).1‖ ^ 2) fun i _ => by
      rw [hd i]
      exact norm_sq_sum_smul_le ((hK x).2.1 i) fun j => ((c.1 x).2 j).1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine (integral_mono_ae (integrable_finsetSum Finset.univ fun i _ =>
    integrable_norm_sq_comp (Lp.memLp f.1) (P i)) (iV.const_mul _) h4).trans ?_
  rw [integral_const_mul]
  calc 9 * K ^ 2 * ∫ x, ∑ i, ‖((c.1 x).2 i).1‖ ^ 2 ∂frameVolume e
      ≤ 9 * K ^ 2 * (Ce * ((2 * (2 * K ^ 2 * 36) + CG) * (Ct *
          ∫ x, (‖y x‖ ^ 2 + ‖(f.1 x).1.1‖ ^ 2) ∂frameVolume e))) := by
        refine mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hCe0))
          (by positivity)
        exact mul_le_mul_of_nonneg_left hy' (by positivity)
    _ = _ := by ring

/-- **The estimate.**  A configuration with one-form co-closed in `e` is bounded by the
transported linear part and by its value. -/
theorem exists_norm_le_transportLinear (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {u' : (x : M) → TangentSpace I x}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u')) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Configuration he)
      (y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
      (⇑y =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (f.1 x)) →
      (∀ᵐ x ∂frameVolume e,
        ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) →
      ‖f‖ ≤ C * (‖y‖ + ‖jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) f‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_linearCoefficients he he' hn
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_spinor_deriv_le he he' hn
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_integral_sq_oneForm_deriv_le he
  set C := 4 + C₁ + 2 * (6 + 63 * K ^ 2) + 3 * C₂
  refine ⟨√C, Real.sqrt_nonneg _, fun f y hy hdiv => ?_⟩
  set v := jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) f
  have hv : ⇑v =ᵐ[frameVolume e] fun x => (f.1 x).1 := coeFn_jetValue he f
  set J := fun x => f.1 x
  have hJ : MemLp J 2 (frameVolume e) := Lp.memLp f.1
  set P₁ := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set P₂ := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set Q := ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ)) (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))
  obtain ⟨hmem, hgmem, hweak⟩ := memLp_oneForm f
  have iN : Integrable (fun x => ‖y x‖ ^ 2 + ‖v x‖ ^ 2) (frameVolume e) :=
    (Lp.memLp y).norm.integrable_sq.fun_add (Lp.memLp v).norm.integrable_sq
  have hNv : ∀ᵐ x ∂frameVolume e, ‖(f.1 x).1.1‖ ^ 2 ≤ ‖v x‖ ^ 2 ∧
      ‖(f.1 x).1.2‖ ^ 2 ≤ ‖v x‖ ^ 2 := by
    filter_upwards [hv] with x hx
    rw [hx]
    exact ⟨pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2,
      pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2⟩
  set N := ∫ x, (‖y x‖ ^ 2 + ‖v x‖ ^ 2) ∂frameVolume e
  have hN : N = ‖y‖ ^ 2 + ‖v‖ ^ 2 := by
    have hsq : ∀ z : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
        ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 ∂frameVolume e := fun z => by
      have h2 : ((2 : ℕ) : ENNReal) = 2 := Nat.cast_ofNat
      have h := toReal_eLpNorm_pow (μ := frameVolume e) (f := ⇑z) (n := 2) two_ne_zero
        (h2.symm ▸ Lp.memLp z)
      rw [h2] at h
      rw [Lp.norm_def]
      exact h
    rw [hsq, hsq, ← integral_add (Lp.memLp y).norm.integrable_sq (Lp.memLp v).norm.integrable_sq]
  -- the spinor
  have hS : ∫ x, ∑ i, ‖((f.1 x).2 i).1‖ ^ 2 ∂frameVolume e ≤ C₁ * N := by
    refine (hC₁ f (fun x => (y x).1) ?_ (P₁.comp_memLp' (Lp.memLp y))).trans
      (mul_le_mul_of_nonneg_left (integral_mono_ae ?_ iN ?_) hC₁0)
    · filter_upwards [hy] with x hx
      rw [hx]
      rfl
    · exact (integrable_norm_sq_comp (Lp.memLp y) P₁).fun_add
        (integrable_norm_sq_comp hJ (P₁.comp Q))
    · filter_upwards [hNv] with x hx
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (y x)) 2) hx.1
  -- the one-form
  have ha : ∫ x, ∑ j, (f.1 x).1.2 j ^ 2 ∂frameVolume e ≤ 3 * N := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component hmem j).integrable_sq) (iN.const_mul 3) ?_
    filter_upwards [hNv] with x hx
    have h : ∀ j, (f.1 x).1.2 j ^ 2 ≤ ‖v x‖ ^ 2 := fun j => by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (f.1 x).1.2 j) 2).trans hx.2
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2, sq_nonneg ‖y x‖]
  have hg : ∫ x, ∑ i, ∑ j, ((f.1 x).2 i).2 j ^ 2 ∂frameVolume e ≤
      2 * ((6 + 63 * K ^ 2) * N) + C₂ * (3 * N) := by
    refine (hC₂ (fun x => (f.1 x).1.2) (fun i x => ((f.1 x).2 i).2) hmem hgmem hweak).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ two_pos.le) (mul_le_mul_of_nonneg_left ha hC₂0))
    rw [← integral_const_mul]
    have hc : ∀ i j, MemLp (fun x => ((f.1 x).2 i).2 j) 2 (frameVolume e) := fun i j =>
      memLp_component (hgmem i) j
    refine integral_mono_ae ((memLp_finsetSum Finset.univ fun i _ => hc i i).integrable_sq.fun_add
      (integrable_finsetSum Finset.univ fun k _ =>
        ((hc (k + 1) (k + 2)).sub (hc (k + 2) (k + 1))).integrable_sq)) (iN.const_mul _) ?_
    filter_upwards [hdiv, hy, hNv] with x h0 h1 h2
    refine (sq_divergence_skew_le he hK0 (hK x).2.2.2.1 (hK x).2.2.2.2
      (a := (f.1 x).1.2) (y := (y x).2) (g := fun i j => ((f.1 x).2 i).2 j) h0 fun l => ?_).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (y x)) 2) h2.2) (by positivity))
    rw [h1]
    rfl
  have hψ : ∫ x, ‖(f.1 x).1.1‖ ^ 2 ∂frameVolume e ≤ N := by
    refine integral_mono_ae (integrable_norm_sq_comp hJ (P₁.comp Q)) iN ?_
    filter_upwards [hNv] with x hx
    exact hx.1.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hsum : ‖f‖ ^ 2 ≤ C * N := by
    have i1 : Integrable (fun x => ‖(f.1 x).1.1‖ ^ 2) (frameVolume e) :=
      integrable_norm_sq_comp hJ (P₁.comp Q)
    have i2 : Integrable (fun x => ∑ j, (f.1 x).1.2 j ^ 2) (frameVolume e) :=
      integrable_finsetSum Finset.univ fun j _ => (memLp_component hmem j).integrable_sq
    have i3 : Integrable (fun x => ∑ i, ‖((f.1 x).2 i).1‖ ^ 2) (frameVolume e) :=
      integrable_finsetSum Finset.univ fun i _ => integrable_norm_sq_comp hJ
        (P₁.comp ((ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ)) i).comp
          (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ)) (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))))
    have i4 : Integrable (fun x => ∑ i, ∑ j, ((f.1 x).2 i).2 j ^ 2) (frameVolume e) :=
      integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun j _ =>
        (memLp_component (hgmem k) j).integrable_sq
    rw [configuration_norm_sq]
    refine (integral_mono (Lp.memLp f.1).norm.integrable_sq ((i1.fun_add i2).fun_add
      (i3.fun_add i4)) fun x => (norm_sq_le_sum_sq_jet (f.1 x)).trans_eq
        (by rw [Finset.sum_add_distrib])).trans ?_
    rw [integral_add (i1.fun_add i2) (i3.fun_add i4), integral_add i1 i2, integral_add i3 i4]
    linarith
  calc ‖f‖ ≤ √(C * N) := Real.le_sqrt_of_sq_le hsum
    _ ≤ √C * (‖y‖ + ‖v‖) := by
      rw [Real.sqrt_mul (by positivity), hN]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg y, norm_nonneg v]

end SeibergWitten
