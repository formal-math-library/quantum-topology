/-
The bound on the monopoles in a slice, uniform along a family of frames.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Embedding
import Canon.Lemmas.SeibergWitten.Compactness.APriori
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.Compactness.Garding
import Canon.Lemmas.SeibergWitten.ConfigurationNorm
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsRotation.Basic

/-!
# The bound on monopoles in a slice

Let `e' t` be a smooth family of frames of a closed three-manifold, `e` a fixed frame and `u' t`
fields whose directions in `e' t` are that of `u` in `e`.  A monopole of `(e' t, u' t, η)` is read
in the variables of `e` by `SeibergWitten.transportJet`.  If its one-form read in `e` is co-closed
and bounded in square mean and `η` is bounded in square mean, then the configuration is bounded
in `L²_1` of the frame `e`, uniformly for `t` in a compact set.

## Main results

* `SeibergWitten.exists_bound_configuration`: the uniform bound.
-/

open scoped Manifold ContDiff Matrix
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten

/-- A continuous family is bounded on a compact set of parameters. -/
theorem exists_norm_le_family {M W : Type*} [TopologicalSpace M] [CompactSpace M]
    [SeminormedAddCommGroup W] {F : ℝ → M → W} (hF : Continuous fun p : ℝ × M => F p.1 p.2)
    {S : Set ℝ} (hS : IsCompact S) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ S, ∀ x, ‖F t x‖ ≤ K := by
  obtain ⟨K, hK⟩ :=
    ((hS.prod (isCompact_univ (X := M))).image (continuous_norm.comp hF)).bddAbove
  exact ⟨max K 0, le_max_right _ _, fun t ht x =>
    (hK ⟨(t, x), ⟨ht, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)⟩

/-- The power of the mean norm is the integral of the power of the norm. -/
theorem toReal_eLpNorm_pow {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W]
    {μ : Measure α} {f : α → W} {n : ℕ} (hn : n ≠ 0) (hf : MemLp f n μ) :
    (eLpNorm f n μ).toReal ^ n = ∫ x, ‖f x‖ ^ n ∂μ := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (n : ℝ) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [hf.eLpNorm_eq_integral_rpow_norm (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n),
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h0, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_one]
  simp only [Real.rpow_natCast]

/-- The arithmetic of the bound on a transferred derivative of the spinor. -/
theorem sq_deriv_le_of_le {d p s K : ℝ} {V : Fin 3 → ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ K * ((∑ j, V j) + 6 * K * p + 9 * K * (s * p))) :
    d ^ 2 ≤ 3 * K ^ 2 * (3 + 36 * K ^ 2 + 81 * K ^ 2) *
      (1 + ((∑ j, V j ^ 2) + p ^ 4) + s ^ 4) := by
  set T := ∑ j, V j
  have hT : T ^ 2 ≤ 3 * ∑ j, V j ^ 2 := by
    simp only [T, Fin.sum_univ_three]
    nlinarith [sq_nonneg (V 0 - V 1), sq_nonneg (V 1 - V 2), sq_nonneg (V 2 - V 0)]
  have hW : 0 ≤ ∑ j, V j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  set W := ∑ j, V j ^ 2
  have hp : p ^ 2 ≤ 1 + p ^ 4 := by nlinarith [sq_nonneg (p ^ 2 - 1 / 2)]
  have hsp : (s * p) ^ 2 ≤ s ^ 4 + p ^ 4 := by nlinarith [sq_nonneg (s ^ 2 - p ^ 2)]
  have h3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have hp4 : 0 ≤ p ^ 4 := by positivity
  have e1 : T ^ 2 ≤ 3 * (1 + (W + p ^ 4) + s ^ 4) := by linarith
  have e2 : (6 * K * p) ^ 2 ≤ 36 * K ^ 2 * (1 + (W + p ^ 4) + s ^ 4) := by
    rw [mul_pow, mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e3 : (9 * K * (s * p)) ^ 2 ≤ 81 * K ^ 2 * (1 + (W + p ^ 4) + s ^ 4) := by
    rw [mul_pow, mul_pow, show (9 : ℝ) ^ 2 = 81 by norm_num]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc d ^ 2 ≤ (K * (T + 6 * K * p + 9 * K * (s * p))) ^ 2 :=
        pow_le_pow_left₀ hd0 hd 2
    _ = K ^ 2 * (T + 6 * K * p + 9 * K * (s * p)) ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * (3 * (T ^ 2 + (6 * K * p) ^ 2 + (9 * K * (s * p)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (h3 _ _ _) (by positivity)
    _ ≤ K ^ 2 * (3 * ((3 + 36 * K ^ 2 + 81 * K ^ 2) * (1 + (W + p ^ 4) + s ^ 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- The components of a `p`-integrable triple of functions are `p`-integrable. -/
theorem memLp_component {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}
    {b : α → Fin 3 → ℝ} (hb : MemLp b p μ) (j : Fin 3) : MemLp (fun x => b x j) p μ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).comp_memLp' hb

/-- The fourth power of the norm of the first component of a function of class `L⁴` is
integrable. -/
theorem integrable_norm_fst_pow_four {α V W : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure α} [IsFiniteMeasure μ]
    {b : α → V × W} (hb : MemLp b 4 μ) : Integrable (fun x => ‖(b x).1‖ ^ 4) μ :=
  ((ContinuousLinearMap.fst ℝ V W).comp_memLp' hb).integrable_norm_pow (by norm_num)

/-- The squared supremum norm of a triple is at most the sum of the squares. -/
theorem norm_sq_le_sum_sq (v : Fin 3 → ℝ) : ‖v‖ ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h0 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ j))

/-- A sum of three products is bounded by three times the bounds. -/
theorem abs_sum_mul_le {s v : Fin 3 → ℝ} {K : ℝ} (hK : ∀ m, |s m| ≤ K) (hK0 : 0 ≤ K) :
    |∑ m, s m * v m| ≤ 3 * K * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => K * ‖v‖) fun m _ => by
    rw [abs_mul]
    exact mul_le_mul (hK m) (norm_le_pi_norm v m) (abs_nonneg _) hK0).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The pointwise bound on the skew derivative of a one-form by its curvature. -/
theorem sq_sub_le_of_curl_eq {K d b s : ℝ} {a c : Fin 3 → ℝ} {A : Fin 3 → Fin 3 → ℝ}
    {B : Fin 3 → Fin 3 → ℝ} {F : Fin 3 → ℝ} {i j : Fin 3} (hK0 : 0 ≤ K)
    (hs : ∀ m, |c m| ≤ K) (hA : ∀ k l, |A k l| ≤ K) (hB : ∀ k l, |B k l| ≤ ∑ m, |F m|)
    (hb : |b| ≤ K) (hd : d - ∑ m, c m * a m - b = ∑ k, ∑ l, A i k * A j l * B k l)
    (hF : ∑ m, F m ^ 2 = s) :
    d ^ 2 ≤ 27 * K ^ 2 * (∑ j, a j ^ 2) + 729 * K ^ 4 * s + 3 * K ^ 2 := by
  set T := ∑ m, |F m| with hT
  have hm : |∑ m, c m * a m| ≤ 3 * K * ‖a‖ := abs_sum_mul_le hs hK0
  have h9 : |∑ k, ∑ l, A i k * A j l * B k l| ≤ 9 * K ^ 2 * T := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => ∑ _l : Fin 3, K * K * T) fun k _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hA i k) (hA j l) (abs_nonneg _) hK0) (hB k l)
          (abs_nonneg _) (mul_nonneg hK0 hK0))).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [← hd] at h9
  have habs : |d| ≤ 3 * K * ‖a‖ + 9 * K ^ 2 * T + K := by
    rw [abs_le] at h9 hm hb ⊢
    constructor <;> linarith
  have hT2 : T ^ 2 ≤ 3 * s := by
    rw [hT, ← hF]
    simp only [Fin.sum_univ_three, ← sq_abs (F _)]
    nlinarith [sq_nonneg (|F 0| - |F 1|), sq_nonneg (|F 1| - |F 2|), sq_nonneg (|F 2| - |F 0|)]
  calc d ^ 2 ≤ (3 * K * ‖a‖ + 9 * K ^ 2 * T + K) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ 3 * (9 * K ^ 2 * ‖a‖ ^ 2 + 81 * K ^ 4 * T ^ 2 + K ^ 2) := by
        nlinarith [sq_nonneg (3 * K * ‖a‖ - 9 * K ^ 2 * T),
          sq_nonneg (9 * K ^ 2 * T - K), sq_nonneg (K - 3 * K * ‖a‖)]
    _ ≤ 3 * (9 * K ^ 2 * (∑ j, a j ^ 2) + 81 * K ^ 4 * (3 * s) + K ^ 2) := by
        gcongr
        exact norm_sq_le_sum_sq a
    _ = _ := by ring

/-- A combination by a matrix is undone by the inverse matrix. -/
theorem sum_inv_smul_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) (v : Fin 3 → V) (i : Fin 3) :
    ∑ j, A⁻¹ i j • ∑ k, A j k • v k = v i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hA]
  simp [Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] [CompactSpace M] in
/-- The one-form of a configuration and its derivatives along the frame. -/
theorem memLp_oneForm {he : IsLocalFrameOn I E ∞ e univ} (f : Configuration he) :
    MemLp (fun x => (f.1 x).1.2) 2 (frameVolume e) ∧
      (∀ i, MemLp (fun x => ((f.1 x).2 i).2) 2 (frameVolume e)) ∧
      ∀ i, IsWeakFrameDeriv he i (fun x => (f.1 x).1.2) (fun x => ((f.1 x).2 i).2) :=
  ⟨((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (ContinuousLinearMap.fst ℝ _ (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))).comp_memLp' (Lp.memLp f.1),
    fun i => ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      ((ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ)) i).comp
        (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ))
          (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))))).comp_memLp' (Lp.memLp f.1),
    fun i => (f.2 i).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))⟩

omit [T2Space M] in
/-- A non-negative function is integrable for the volume of one frame if it is for that of
another, with the integrals compared by a bound on the ratio of the volumes. -/
theorem integral_le_mul_integral_of_frames {e' : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {C : ℝ}
    (hC : ∀ x, (frameRatio he e' x)⁻¹ ≤ C) {g : M → ℝ} (hg : Integrable g (frameVolume e'))
    (hg0 : ∀ x, 0 ≤ g x) :
    Integrable g (frameVolume e) ∧
      ∫ x, g x ∂frameVolume e ≤ C * ∫ x, g x ∂frameVolume e' := by
  have h1 := (integrable_frameVolume_iff_frameRatio_smul he he').1 hg
  have hle : ∀ x, g x ≤ C * (frameRatio he e' x • g x) := fun x => by
    have hr := frameRatio_pos he he' x
    calc g x = (frameRatio he e' x)⁻¹ * (frameRatio he e' x * g x) := by
          rw [inv_mul_cancel_left₀ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC x) (mul_nonneg hr.le (hg0 x))
  have hm : AEStronglyMeasurable g (frameVolume e) :=
    hg.aestronglyMeasurable.mono_ac (frameVolume_absolutelyContinuous_of_frames he' he)
  have hi : Integrable g (frameVolume e) :=
    (h1.const_mul C).mono' hm (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]
      exact hle x)
  refine ⟨hi, (integral_mono hi (h1.const_mul C) hle).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_frameVolume_eq_integral_frameRatio_smul he he']

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The derivatives of the spinor are bounded by the covariant derivative. -/
theorem norm_le_norm_spinorDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (hn : ‖imQ (direction he u x)‖ = 1)
    (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    ‖dψ i‖ ≤ ‖spinorDeriv he u x a ψ dψ i‖
      + (‖spinCoeff he i x‖ / 2 + ‖baseConnection he u i x‖) * ‖ψ‖ + |a i| / 2 * ‖ψ‖ := by
  have h : dψ i = spinorDeriv he u x a ψ dψ i - (1 / 2 : ℝ) • (spinCoeff he i x * ψ)
      - ψ * baseConnection he u i x + (a i / 2) • (ψ * imQ (direction he u x)) := by
    simp only [spinorDeriv, baseConnection, mul_assoc, neg_smul, mul_neg, mul_smul_comm]
    abel
  calc ‖dψ i‖ = _ := congrArg norm h
    _ ≤ ‖spinorDeriv he u x a ψ dψ i‖ + ‖(1 / 2 : ℝ) • (spinCoeff he i x * ψ)‖
        + ‖ψ * baseConnection he u i x‖ + ‖(a i / 2) • (ψ * imQ (direction he u x))‖ :=
      (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
        (add_le_add_left (norm_sub_le _ _) _)) _)
    _ = _ := by
      rw [norm_smul, norm_smul, norm_mul, norm_mul, norm_mul, hn, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_two]
      ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- All the components of the curvature are bounded by the three independent ones. -/
theorem abs_curvature_le_sum (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ)
    (k l : Fin 3) : |curvature he u x a da k l| ≤
      ∑ m : Fin 3, |curvature he u x a da (m + 1) (m + 2)| := by
  have h := curvature_swap he u x a da
  have h00 := h 0 0; have h11 := h 1 1; have h22 := h 2 2
  have hd : ∀ r, curvature he u x a da r r = -curvature he u x a da r r →
      curvature he u x a da r r = 0 := fun r hr => self_eq_neg.1 hr
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e1, e2, e3, e4]
  have i0 := abs_nonneg (curvature he u x a da 1 2)
  have i1 := abs_nonneg (curvature he u x a da 2 0)
  have i2 := abs_nonneg (curvature he u x a da 0 1)
  fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h 1 2, h 2 0, h 0 1, hd 0 h00, hd 1 h11,
      hd 2 h22, abs_neg, abs_zero] <;> linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The constants of the coefficients along a family of frames. -/
theorem exists_bound_coefficients {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    {u : (x : M) → TangentSpace I x} (hu : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {u' : ℝ → (x : M) → TangentSpace I x}
    (hdir : ∀ t, direction (he' t) (u' t) = direction he u) {S : Set ℝ} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ S, ∀ x,
      (∀ i j, |frameMatrix he (e' t) x i j| ≤ K) ∧
      (∀ i j, |(frameMatrix he (e' t) x)⁻¹ i j| ≤ K) ∧
      (∀ i, ‖spinCoeff (he' t) i x‖ ≤ K ∧ ‖baseConnection (he' t) (u' t) i x‖ ≤ K) ∧
      (∀ k l, |direction he u x ⬝ᵥ crossProduct
        (frameDeriv e k (direction he u) x) (frameDeriv e l (direction he u) x)| ≤ K) ∧
      (∀ i, |frameDivergence he i x| ≤ K) ∧ ∀ i j k, |structureFunction he i j k x| ≤ K := by
  have hn : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => direction (he' p.1) (u' p.1) p.2 := by
    simp only [hdir]
    exact contMDiff_family_of_point hu
  obtain ⟨K₃, hK₃0, hK₃⟩ := exists_norm_le_family
    (F := fun t x i j => (frameMatrix he (e' t) x i j, (frameMatrix he (e' t) x)⁻¹ i j))
    (continuous_pi fun i => continuous_pi fun j => (hA i j).continuous.prodMk
      (contMDiff_inv_frameMatrix_family he he' hA i j).continuous) hS
  obtain ⟨K₅, hK₅0, hK₅⟩ := exists_norm_le_family
    (F := fun t x i => (spinCoeff (he' t) i x, baseConnection (he' t) (u' t) i x))
    (continuous_pi fun i => (contMDiff_spinCoeff_family he he' hA i).continuous.prodMk
      (contMDiff_baseConnection_family he he' hA hn i).continuous) hS
  obtain ⟨K₆, hK₆0, hK₆⟩ := exists_norm_le_family
    (F := fun _ x k l => direction he u x ⬝ᵥ crossProduct
      (frameDeriv e k (direction he u) x) (frameDeriv e l (direction he u) x))
    (by
      have hd : ∀ i, Continuous fun p : ℝ × M => frameDeriv e i (direction he u) p.2 := fun i =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu).continuous.comp
          continuous_snd
      have hc := hu.continuous.comp (continuous_snd (X := ℝ) (Y := M))
      simp only [Function.comp_def] at hc
      simp only [dotProduct, cross_apply, Fin.sum_univ_three]
      fun_prop) hS
  obtain ⟨K₇, hK₇0, hK₇⟩ := exists_norm_le_family
    (F := fun _ x i => (frameDivergence he i x, fun j k => structureFunction he i j k x))
    (continuous_pi fun i => ((continuous_frameDivergence he i).comp continuous_snd).prodMk
      (continuous_pi fun j => continuous_pi fun k =>
        (contMDiff_structureFunction he i j k).continuous.comp continuous_snd)) hS
  refine ⟨K₃ + K₅ + K₆ + K₇, by linarith, fun t ht x => ?_⟩
  have b₃ := hK₃ t ht x; have b₅ := hK₅ t ht x
  have b₆ := hK₆ t ht x; have b₇ := hK₇ t ht x
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ⟨?_, ?_⟩, fun k l => ?_, fun i => ?_,
    fun i j k => ?_⟩
  · exact (((norm_fst_le (frameMatrix he (e' t) x i j, (frameMatrix he (e' t) x)⁻¹ i j)).trans
      ((norm_le_pi_norm (fun j => (frameMatrix he (e' t) x i j,
        (frameMatrix he (e' t) x)⁻¹ i j)) j).trans (norm_le_pi_norm (fun i j =>
        (frameMatrix he (e' t) x i j, (frameMatrix he (e' t) x)⁻¹ i j)) i))).trans b₃).trans
      (by linarith)
  · exact (((norm_snd_le (frameMatrix he (e' t) x i j, (frameMatrix he (e' t) x)⁻¹ i j)).trans
      ((norm_le_pi_norm (fun j => (frameMatrix he (e' t) x i j,
        (frameMatrix he (e' t) x)⁻¹ i j)) j).trans (norm_le_pi_norm (fun i j =>
        (frameMatrix he (e' t) x i j, (frameMatrix he (e' t) x)⁻¹ i j)) i))).trans b₃).trans
      (by linarith)
  · exact ((((norm_fst_le (spinCoeff (he' t) i x, baseConnection (he' t) (u' t) i x)).trans
      (norm_le_pi_norm (fun i => (spinCoeff (he' t) i x,
        baseConnection (he' t) (u' t) i x)) i))).trans b₅).trans (by linarith)
  · exact ((((norm_snd_le (spinCoeff (he' t) i x, baseConnection (he' t) (u' t) i x)).trans
      (norm_le_pi_norm (fun i => (spinCoeff (he' t) i x,
        baseConnection (he' t) (u' t) i x)) i))).trans b₅).trans (by linarith)
  · exact (((norm_le_pi_norm (fun l => direction he u x ⬝ᵥ crossProduct
      (frameDeriv e k (direction he u) x) (frameDeriv e l (direction he u) x)) l).trans
      (norm_le_pi_norm (fun k l => direction he u x ⬝ᵥ crossProduct
        (frameDeriv e k (direction he u) x)
        (frameDeriv e l (direction he u) x)) k)).trans b₆).trans (by linarith)
  · exact (((norm_fst_le (frameDivergence he i x, fun j k => structureFunction he i j k x)).trans
      (norm_le_pi_norm (fun i => (frameDivergence he i x,
        fun j k => structureFunction he i j k x)) i)).trans b₇).trans (by linarith)
  · exact ((((norm_le_pi_norm (fun k => structureFunction he i j k x) k).trans
      ((norm_le_pi_norm (fun j k => structureFunction he i j k x) j).trans
        (norm_snd_le (frameDivergence he i x, fun j k => structureFunction he i j k x)))).trans
      (norm_le_pi_norm (fun i => (frameDivergence he i x,
        fun j k => structureFunction he i j k x)) i)).trans b₇).trans (by linarith)

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The mean norm of a triple of functions is bounded by the integral of the sum of squares. -/
theorem toReal_eLpNorm_le_sqrt {b : M → Fin 3 → ℝ} {B : ℝ}
    (hb : MemLp b 2 (frameVolume e)) (hB : ∫ x, ∑ j, b x j ^ 2 ∂frameVolume e ≤ B) :
    (eLpNorm b 2 (frameVolume e)).toReal ≤ √B := by
  have h2 : ((2 : ℕ) : ENNReal) = 2 := Nat.cast_ofNat
  have h := toReal_eLpNorm_pow (μ := frameVolume e) (f := b) (n := 2) two_ne_zero
    (h2.symm ▸ hb)
  rw [h2] at h
  have hsq : Integrable (fun x => ∑ j, b x j ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun j _ =>
      (memLp_component hb j).integrable_sq
  exact Real.le_sqrt_of_sq_le (h.le.trans
    ((integral_mono hb.norm.integrable_sq hsq fun x => norm_sq_le_sum_sq (b x)).trans hB))

/-- The fourth power of a one-form is bounded by Sobolev's inequality. -/
theorem exists_integral_norm_pow_four_le (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : M → Fin 3 → ℝ) (g : Fin 3 → M → Fin 3 → ℝ) (R G : ℝ),
      MemLp a 2 (frameVolume e) → (∀ i, MemLp (g i) 2 (frameVolume e)) →
      (∀ i, IsWeakFrameDeriv he i a (g i)) → ∫ x, ∑ j, a x j ^ 2 ∂frameVolume e ≤ R →
      ∫ x, ∑ i, ∑ j, g i x j ^ 2 ∂frameVolume e ≤ G →
      MemLp a 4 (frameVolume e) ∧ ∫ x, ‖a x‖ ^ 4 ∂frameVolume e ≤ (C * (√R + 3 * √G)) ^ 4 := by
  obtain ⟨CS, hCS⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := Fin 3 → ℝ)
    (ι := Fin 3) hE he (p := 4) (by norm_num)
  refine ⟨CS, CS.2, fun a g R G ha hg hweak haR hgG => ?_⟩
  obtain ⟨ha4, hle4⟩ := hCS a g ha hg hweak
  refine ⟨ha4, ?_⟩
  have hsq : ∀ k, Integrable (fun x => ∑ j, g k x j ^ 2) (frameVolume e) := fun k =>
    integrable_finsetSum _ fun j _ =>
      (memLp_component (hg k) j).integrable_sq
  have hgi : ∀ i, ∫ x, ∑ j, g i x j ^ 2 ∂frameVolume e ≤ G := fun i => by
    refine (integral_mono (hsq i) (integrable_finsetSum _ fun k _ => hsq k) fun x => ?_).trans hgG
    exact Finset.single_le_sum (f := fun k => ∑ j, g k x j ^ 2)
      (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h4 : ((4 : ℕ) : ENNReal) = 4 := Nat.cast_ofNat
  have h := toReal_eLpNorm_pow (μ := frameVolume e) (f := a) (n := 4) (by norm_num)
    (h4.symm ▸ ha4)
  rw [h4] at h
  rw [← h]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 4
  have htop : eLpNorm a 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ha.eLpNorm_ne_top,
      ENNReal.sum_ne_top.2 fun i _ => (hg i).eLpNorm_ne_top⟩
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top htop) hle4).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add ha.eLpNorm_ne_top
    (ENNReal.sum_ne_top.2 fun i _ => (hg i).eLpNorm_ne_top),
    ENNReal.toReal_sum fun i _ => (hg i).eLpNorm_ne_top, Fin.sum_univ_three]
  refine mul_le_mul_of_nonneg_left ?_ CS.2
  have b0 := toReal_eLpNorm_le_sqrt ha haR
  have b1 := toReal_eLpNorm_le_sqrt (hg 0) (hgi 0)
  have b2 := toReal_eLpNorm_le_sqrt (hg 1) (hgi 1)
  have b3 := toReal_eLpNorm_le_sqrt (hg 2) (hgi 2)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The pointwise bound on a transferred derivative of the spinor. -/
theorem norm_sq_transferred_deriv_le (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) (hn : ‖imQ (direction he u x)‖ = 1)
    {K s : ℝ} (hK0 : 0 ≤ K) {a : Fin 3 → ℝ} (ha : ∀ j, |a j| ≤ 3 * K * s)
    (hS : ∀ i, ‖spinCoeff he i x‖ ≤ K ∧ ‖baseConnection he u i x‖ ≤ K)
    {ψ d : ℍ[ℝ]} {dψ : Fin 3 → ℍ[ℝ]} {A : Fin 3 → ℝ} (hA : ∀ j, |A j| ≤ K)
    (hd : d = ∑ j, A j • dψ j) :
    ‖d‖ ^ 2 ≤ 3 * K ^ 2 * (3 + 36 * K ^ 2 + 81 * K ^ 2) *
      (1 + ((∑ j, ‖spinorDeriv he u x a ψ dψ j‖ ^ 2) + ‖ψ‖ ^ 4) + s ^ 4) := by
  refine sq_deriv_le_of_le (norm_nonneg _) ?_
  have hj : ∀ j, ‖A j • dψ j‖ ≤
      K * (‖spinorDeriv he u x a ψ dψ j‖ + 2 * K * ‖ψ‖ + 3 * K * (s * ‖ψ‖)) := fun j => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hA j) ((norm_le_norm_spinorDeriv he u x hn a ψ dψ j).trans ?_)
      (norm_nonneg _) hK0
    have e1 : (‖spinCoeff he j x‖ / 2 + ‖baseConnection he u j x‖) * ‖ψ‖ ≤ 2 * K * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right (by linarith [(hS j).1, (hS j).2]) (norm_nonneg _)
    have e2 : |a j| / 2 * ‖ψ‖ ≤ 3 * K * s * ‖ψ‖ :=
      mul_le_mul_of_nonneg_right (by linarith [ha j, abs_nonneg (a j)]) (norm_nonneg _)
    linarith
  rw [hd]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans_eq ?_)
  simp only [Fin.sum_univ_three]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- A member of a smooth family is smooth. -/
theorem contMDiff_family_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ → M → W} (hF : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => F p.1 p.2)
    (t : ℝ) : ContMDiff I 𝓘(ℝ, W) ∞ (F t) :=
  hF.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)

section Main

variable {e' : ℝ → Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (he' : ∀ t, IsLocalFrameOn I E ∞ (e' t) univ)
  {u : (x : M) → TangentSpace I x} {u' : ℝ → (x : M) → TangentSpace I x}
  (hdir : ∀ t, direction (he' t) (u' t) = direction he u)

include he' hdir in
omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The curvature read in `e`, from that of the transported jet. -/
theorem curvature_eq_sum_transportJet (t : ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (k l : Fin 3) :
    curvature he u x J.1.2 (fun i => (J.2 i).2) k l =
      ∑ i, ∑ j, (frameMatrix he (e' t) x)⁻¹ k i * (frameMatrix he (e' t) x)⁻¹ l j *
        curvature (he' t) (u' t) x (transportJet he (e' t) x J).1.2
          (fun i => ((transportJet he (e' t) x J).2 i).2) i j := by
  set A := frameMatrix he (e' t) x
  set F : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k l => curvature he u x J.1.2 (fun i => (J.2 i).2) k l
  set G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    curvature (he' t) (u' t) x (transportJet he (e' t) x J).1.2
      (fun i => ((transportJet he (e' t) x J).2 i).2) i j
  have hG : G = A * F * Aᵀ := by
    ext i j
    refine (curvature_transportJet he (he' t) (hdir t) x J.1.2 (fun i => (J.2 i).2) i j).trans ?_
    simp only [A, F, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _
  have hu' := isUnit_det_frameMatrix he (he' t) x
  have hF : A⁻¹ * G * A⁻¹ᵀ = F := by
    rw [hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu',
      Matrix.transpose_one, Matrix.mul_one]
  have h := (congrFun (congrFun hF k) l).symm
  simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul] at h
  refine h.trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

include hdir in
omit [T2Space M] [CompactSpace M] in
/-- The squares of the divergence and of the skew derivatives of a co-closed one-form read in
`e` are bounded by the curvature. -/
theorem ae_sq_divergence_curl_le {t K : ℝ} (hK0 : 0 ≤ K)
    (hA : ∀ x i j, |(frameMatrix he (e' t) x)⁻¹ i j| ≤ K)
    (hB : ∀ x k l, |direction he u x ⬝ᵥ crossProduct
        (frameDeriv e k (direction he u) x) (frameDeriv e l (direction he u) x)| ≤ K)
    (hδ : ∀ x i, |frameDivergence he i x| ≤ K)
    (hc : ∀ x i j k, |structureFunction he i j k x| ≤ K)
    (c : Configuration (he' t)) (f : Configuration he)
    (hcf : ∀ᵐ x ∂frameVolume e, c.1 x = transportJet he (e' t) x (f.1 x))
    (hdiv : ∀ᵐ x ∂frameVolume e,
      ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) :
    ∀ᵐ x ∂frameVolume e, (∑ i, ((f.1 x).2 i).2 i) ^ 2 + ∑ k : Fin 3,
        (((f.1 x).2 (k + 1)).2 (k + 2) - ((f.1 x).2 (k + 2)).2 (k + 1)) ^ 2 ≤
      90 * K ^ 2 * (∑ j, (f.1 x).1.2 j ^ 2)
        + 3 * 729 * K ^ 4 * (∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2) + 9 * K ^ 2 := by
  filter_upwards [hdiv, hcf] with x h0 hx
  have hcurl : ∀ i j, (((f.1 x).2 i).2 j - ((f.1 x).2 j).2 i) ^ 2 ≤
      27 * K ^ 2 * (∑ j, (f.1 x).1.2 j ^ 2)
        + 729 * K ^ 4 * (∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2) + 3 * K ^ 2 := fun i j => by
    rw [hx]
    exact sq_sub_le_of_curl_eq hK0 (hc x i j) (hA x)
      (abs_curvature_le_sum (he' t) (u' t) x _ _) (hB x i j)
      (curvature_eq_sum_transportJet he he' hdir t x (f.1 x) i j) rfl
  have c0 := hcurl 1 2; have c1 := hcurl 2 0; have c2 := hcurl 0 1
  have hdd : (∑ i, ((f.1 x).2 i).2 i) ^ 2 ≤ 9 * K ^ 2 * (∑ j, (f.1 x).1.2 j ^ 2) := by
    rw [Finset.sum_add_distrib] at h0
    rw [eq_neg_of_add_eq_zero_left h0, neg_sq, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_mul_le (hδ x) hK0) 2).trans ?_
    rw [mul_pow, mul_pow, show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq _) (by positivity)
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e1, e2, e3, e4] at c0 c1 c2 hdd ⊢
  linarith

omit [T2Space M] [CompactSpace M] in
/-- The square of a jet read in `e` is bounded by the fields of the a priori bound. -/
theorem ae_norm_sq_jet_le {t K : ℝ} (hK0 : 0 ≤ K)
    (hn : ∀ x, ‖imQ (direction (he' t) (u' t) x)‖ = 1)
    (hA1 : ∀ x i j, |frameMatrix he (e' t) x i j| ≤ K)
    (hA2 : ∀ x i j, |(frameMatrix he (e' t) x)⁻¹ i j| ≤ K)
    (hS : ∀ x i, ‖spinCoeff (he' t) i x‖ ≤ K ∧ ‖baseConnection (he' t) (u' t) i x‖ ≤ K)
    (c : Configuration (he' t)) (f : Configuration he)
    (hcf : ∀ᵐ x ∂frameVolume e, c.1 x = transportJet he (e' t) x (f.1 x)) :
    ∀ᵐ x ∂frameVolume e, ‖f.1 x‖ ^ 2 ≤
      (1 + 3 * (3 * K ^ 2 * (3 + 36 * K ^ 2 + 81 * K ^ 2))) *
        (1 + ((∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
          (fun j => ((c.1 x).2 j).1) i‖ ^ 2) + ‖(c.1 x).1.1‖ ^ 4) + ‖(f.1 x).1.2‖ ^ 4)
        + (∑ j, (f.1 x).1.2 j ^ 2) + ∑ i, ∑ j, ((f.1 x).2 i).2 j ^ 2 := by
  filter_upwards [hcf] with x hx
  set A := frameMatrix he (e' t) x with hA
  have hcj : ∀ j, |(c.1 x).1.2 j| ≤ 3 * K * ‖(f.1 x).1.2‖ := fun j => by
    rw [hx]
    exact abs_sum_mul_le (hA1 x j) hK0
  set B := 1 + ((∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
    (fun j => ((c.1 x).2 j).1) i‖ ^ 2) + ‖(c.1 x).1.1‖ ^ 4) + ‖(f.1 x).1.2‖ ^ 4 with hB
  have hd : ∀ i, ((f.1 x).2 i).1 = ∑ j, A⁻¹ i j • ((c.1 x).2 j).1 := fun i => by
    rw [hx]
    exact (sum_inv_smul_sum_smul (isUnit_det_frameMatrix he (he' t) x)
      (fun k => ((f.1 x).2 k).1) i).symm
  have hb : ∀ i, ‖((f.1 x).2 i).1‖ ^ 2 ≤ 3 * K ^ 2 * (3 + 36 * K ^ 2 + 81 * K ^ 2) * B := fun i =>
    norm_sq_transferred_deriv_le (he' t) (u' t) x (hn x) hK0 hcj (hS x) (hA2 x i) (hd i)
  have hψ2 : ‖(f.1 x).1.1‖ ^ 2 ≤ B := by
    have h : (c.1 x).1.1 = (f.1 x).1.1 := by rw [hx]; rfl
    have hW : 0 ≤ ∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1) i‖ ^ 2 := by positivity
    have hq : 0 ≤ ‖(f.1 x).1.2‖ ^ 4 := by positivity
    rw [hB]
    rw [h] at hW ⊢
    nlinarith [sq_nonneg (‖(f.1 x).1.1‖ ^ 2 - 1 / 2)]
  refine (norm_sq_le_sum_sq_jet (f.1 x)).trans ?_
  simp only [Finset.sum_add_distrib, Fin.sum_univ_three (f := fun i => ‖((f.1 x).2 i).1‖ ^ 2)]
  linarith [hb 0, hb 1, hb 2]

/-- The fields of the a priori bound, integrated for the fixed volume, are bounded uniformly. -/
theorem exists_bound_fields (hE : finrank ℝ E = 3)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hn : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => direction (he' p.1) (u' p.1) p.2)
    (hn1 : ∀ t x, ∑ j, direction (he' t) (u' t) x j ^ 2 = 1)
    {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    ∃ B : ℝ, ∀ t ∈ S, ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k : Fin 3, MemLp (fun x => η x ![e' t (k + 1) x, e' t (k + 2) x]) 2
        (frameVolume (e' t))) →
      ∫ x, ∑ k : Fin 3, η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2 ∂frameVolume (e' t) ≤ R →
      ∀ c : Configuration (he' t), IsMonopole (he' t) (u' t) η c →
        (Integrable (fun x => (∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1) i‖ ^ 2) + ‖(c.1 x).1.1‖ ^ 4) (frameVolume e) ∧
          ∫ x, ((∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1) i‖ ^ 2) + ‖(c.1 x).1.1‖ ^ 4) ∂frameVolume e ≤ B) ∧
        Integrable (fun x => ∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2) (frameVolume e) ∧
          ∫ x, ∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e ≤ B := by
  obtain ⟨Kr, hKr0, hKr⟩ := exists_bound_spinorRemainder_family he he' hA hn hS
  obtain ⟨Cv, hCv1, hCv⟩ := exists_bound_frameVolume_family he he' hA hS
  set vol := (frameVolume e).real univ
  set Lr := 3 * Kr + 14 * Kr ^ 2
  refine ⟨Cv * (128 * (Lr ^ 2 * (Cv * vol)) + 32 * |R|), fun t ht η hη hηR c hc => ?_⟩
  have hnt : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he' t) (u' t)) :=
    contMDiff_family_apply (F := fun t => direction (he' t) (u' t)) hn t
  obtain ⟨hb1, hb2⟩ := hc.integral_le hE hnt
    (fun x => by simpa only [Fin.sum_univ_three] using hn1 t x) hKr0 (fun k x => hKr t ht k x)
  obtain ⟨h4, hVmem, hFmem, -⟩ := memLp_configuration_fields hE hnt c
  obtain ⟨hr, hvolt⟩ := hCv t ht
  have := isLocallyFiniteMeasure_frameVolume (he' t)
  have : IsFiniteMeasure (frameVolume (e' t)) := CompactSpace.isFiniteMeasure
  have hvol' : Lr ^ 2 * (frameVolume (e' t)).real univ ≤ Lr ^ 2 * (Cv * vol) :=
    mul_le_mul_of_nonneg_left hvolt (sq_nonneg _)
  have hR : R ≤ |R| := le_abs_self R
  have hpos : 0 ≤ Lr ^ 2 * (Cv * vol) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans hCv1) measureReal_nonneg)
  constructor
  · have iψ : Integrable (fun x => ‖(c.1 x).1.1‖ ^ 4) (frameVolume (e' t)) :=
      integrable_norm_fst_pow_four h4
    have iV : Integrable (fun x => ∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2) (frameVolume (e' t)) :=
      integrable_finsetSum Finset.univ fun i _ => (hVmem i).norm.integrable_sq
    obtain ⟨i1, i2⟩ := integral_le_mul_integral_of_frames he (he' t) (fun x => (hr x).2)
      (iV.fun_add iψ) fun x => add_nonneg
        (Finset.sum_nonneg fun i _ => sq_nonneg _) (pow_nonneg (norm_nonneg _) 4)
    refine ⟨i1, i2.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hCv1))⟩
    refine (integral_mono (iV.add iψ) ((iV.const_mul 8).add iψ) fun x => ?_).trans
      (hb1.trans (by linarith))
    have : 0 ≤ ∑ i, ‖spinorDeriv (he' t) (u' t) x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2 := by positivity
    simp only [Pi.add_apply]
    exact add_le_add (le_mul_of_one_le_left this (by norm_num)) le_rfl
  · have iF : Integrable (fun x => ∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
        (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2) (frameVolume (e' t)) :=
      integrable_finsetSum Finset.univ fun k _ => (hFmem (k + 1) (k + 2)).integrable_sq
    obtain ⟨i1, i2⟩ := integral_le_mul_integral_of_frames he (he' t) (fun x => (hr x).2) iF
      fun x => by positivity
    refine ⟨i1, i2.trans (mul_le_mul_of_nonneg_left (hb2.trans ?_) (zero_le_one.trans hCv1))⟩
    linarith [abs_nonneg R]

include hdir in
/-- The derivatives of a co-closed one-form read in `e` are bounded in square mean by the
one-form and the curvature. -/
theorem exists_bound_oneForm_deriv {K : ℝ} (hK0 : 0 ≤ K) (R B : ℝ) :
    ∃ G : ℝ, ∀ t : ℝ, (∀ x i j, |(frameMatrix he (e' t) x)⁻¹ i j| ≤ K) →
      (∀ x k l, |direction he u x ⬝ᵥ crossProduct
        (frameDeriv e k (direction he u) x) (frameDeriv e l (direction he u) x)| ≤ K) →
      (∀ x i, |frameDivergence he i x| ≤ K) → (∀ x i j k, |structureFunction he i j k x| ≤ K) →
      ∀ (c : Configuration (he' t)) (f : Configuration he),
        (∀ᵐ x ∂frameVolume e, c.1 x = transportJet he (e' t) x (f.1 x)) →
        (∀ᵐ x ∂frameVolume e,
          ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) →
        ∫ x, ∑ j, (f.1 x).1.2 j ^ 2 ∂frameVolume e ≤ R →
        Integrable (fun x => ∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2) (frameVolume e) →
        ∫ x, ∑ k : Fin 3, curvature (he' t) (u' t) x (c.1 x).1.2
            (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) ^ 2 ∂frameVolume e ≤ B →
        ∫ x, ∑ i, ∑ j, ((f.1 x).2 i).2 j ^ 2 ∂frameVolume e ≤ G := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨CG, hCG0, hCG⟩ := exists_integral_sq_oneForm_deriv_le he
  refine ⟨2 * (90 * K ^ 2 * R + 3 * 729 * K ^ 4 * B + 9 * K ^ 2 * (frameVolume e).real univ)
    + CG * R, fun t h1 h2 h3 h4 c f hcf hdiv haR iF hF => ?_⟩
  obtain ⟨hmem, hgmem, hweak⟩ := memLp_oneForm f
  refine (hCG (fun x => (f.1 x).1.2) (fun i x => ((f.1 x).2 i).2) hmem hgmem
    hweak).trans ?_
  have hc2 : ∀ i j, MemLp (fun x => ((f.1 x).2 i).2 j) 2 (frameVolume e) := fun i j =>
    memLp_component (hgmem i) j
  have ia : Integrable (fun x => ∑ j, (f.1 x).1.2 j ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component hmem j).integrable_sq
  have iD : Integrable (fun x => (∑ i, ((f.1 x).2 i).2 i) ^ 2 + ∑ k : Fin 3,
      (((f.1 x).2 (k + 1)).2 (k + 2) - ((f.1 x).2 (k + 2)).2 (k + 1)) ^ 2) (frameVolume e) :=
    (memLp_finsetSum Finset.univ fun i _ => hc2 i i).integrable_sq.add
      (integrable_finsetSum Finset.univ fun k _ =>
        ((hc2 (k + 1) (k + 2)).sub (hc2 (k + 2) (k + 1))).integrable_sq)
  have hle := integral_mono_ae iD
    (((ia.const_mul (90 * K ^ 2)).add (iF.const_mul (3 * 729 * K ^ 4))).add
      (integrable_const (9 * K ^ 2)))
    (ae_sq_divergence_curl_le he he' hdir hK0 h1 h2 h3 h4 c f hcf hdiv)
  rw [integral_add' ((ia.const_mul _).add (iF.const_mul _)) (integrable_const _),
    integral_add' (ia.const_mul _) (iF.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at hle
  have e1 := mul_le_mul_of_nonneg_left haR (by positivity : 0 ≤ 90 * K ^ 2)
  have e2 := mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 3 * 729 * K ^ 4)
  have e3 := mul_le_mul_of_nonneg_left haR hCG0
  linarith

include hdir in
/-- **The uniform bound.**  The monopoles of a smooth family of frames whose one-forms, read in
a fixed frame `e`, are co-closed and bounded in square mean are bounded in `L²_1` of `e`,
uniformly for the parameter in a compact set and the perturbation bounded in square mean. -/
theorem exists_bound_configuration (hE : finrank ℝ E = 3)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (e' p.1) p.2 i j)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) {S : Set ℝ} (hS : IsCompact S) (R : ℝ) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ k : Fin 3, MemLp (fun x => η x ![e' t (k + 1) x, e' t (k + 2) x]) 2
        (frameVolume (e' t))) →
      ∫ x, ∑ k : Fin 3, η x ![e' t (k + 1) x, e' t (k + 2) x] ^ 2 ∂frameVolume (e' t) ≤ R →
      ∀ c : Configuration (he' t), IsMonopole (he' t) (u' t) η c →
      ∀ f : Configuration he,
        (∀ᵐ x ∂frameVolume e, c.1 x = transportJet he (e' t) x (f.1 x)) →
        (∀ᵐ x ∂frameVolume e,
          ∑ i, (((f.1 x).2 i).2 i + frameDivergence he i x * (f.1 x).1.2 i) = 0) →
        ∫ x, ∑ j, (f.1 x).1.2 j ^ 2 ∂frameVolume e ≤ R →
        ‖f‖ ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hd := contMDiff_direction he u hu hu0
  obtain ⟨K, hK0, hK⟩ := exists_bound_coefficients he he' hA hd hdir hS
  have hn : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : ℝ × M => direction (he' p.1) (u' p.1) p.2 := by
    simp only [hdir]
    exact contMDiff_family_of_point hd
  have hn1 : ∀ t x, ∑ j, direction (he' t) (u' t) x j ^ 2 = 1 := fun t x => by
    rw [hdir t]
    exact sum_sq_direction he u (hu0 x)
  obtain ⟨B, hB⟩ := exists_bound_fields he he' hE hA hn hn1 hS R
  obtain ⟨G, hG⟩ := exists_bound_oneForm_deriv he he' hdir hK0 R B
  obtain ⟨CS, hCS0, hCS⟩ := exists_integral_norm_pow_four_le hE he
  set C2 := 1 + 3 * (3 * K ^ 2 * (3 + 36 * K ^ 2 + 81 * K ^ 2))
  refine ⟨√(C2 * ((frameVolume e).real univ + B + (CS * (√R + 3 * √G)) ^ 4) + R + G),
    fun t ht η hη hηR c hc f hcf hdiv haR => ?_⟩
  obtain ⟨⟨iP, hP⟩, iF, hF⟩ := hB t ht η hη hηR c hc
  have hgG := hG t (fun x => (hK t ht x).2.1) (fun x => (hK t ht x).2.2.2.1)
    (fun x => (hK t ht x).2.2.2.2.1) (fun x => (hK t ht x).2.2.2.2.2) c f hcf hdiv haR iF hF
  obtain ⟨hmem, hgmem, hweak⟩ := memLp_oneForm f
  obtain ⟨ha4, h4a⟩ := hCS (fun x => (f.1 x).1.2) (fun i x => ((f.1 x).2 i).2) R G hmem hgmem
    hweak haR hgG
  have hN : ∀ x, ‖imQ (direction (he' t) (u' t) x)‖ = 1 := fun x => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_imQ]
    exact hn1 t x
  have hpt := ae_norm_sq_jet_le he he' hK0 hN (fun x => (hK t ht x).1)
    (fun x => (hK t ht x).2.1) (fun x => (hK t ht x).2.2.1) c f hcf
  have ia : Integrable (fun x => ∑ j, (f.1 x).1.2 j ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun j _ => (memLp_component hmem j).integrable_sq
  have iG : Integrable (fun x => ∑ i, ∑ j, ((f.1 x).2 i).2 j ^ 2) (frameVolume e) :=
    integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component (hgmem k) j).integrable_sq
  have i4 : Integrable (fun x => ‖(f.1 x).1.2‖ ^ 4) (frameVolume e) :=
    ha4.integrable_norm_pow (by norm_num)
  have iB := ((integrable_const (1 : ℝ)).add iP).add i4
  refine Real.le_sqrt_of_sq_le ?_
  rw [configuration_norm_sq]
  refine (integral_mono_ae (Lp.memLp f.1).norm.integrable_sq
    (((iB.const_mul C2).add ia).add iG) hpt).trans ?_
  rw [integral_add' ((iB.const_mul _).add ia) iG, integral_add' (iB.const_mul _) ia,
    integral_const_mul, integral_add' ((integrable_const _).add iP) i4,
    integral_add' (integrable_const _) iP, integral_const, smul_eq_mul, mul_one]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hP) h4a) (by positivity)) haR) hgG

end Main

end SeibergWitten
