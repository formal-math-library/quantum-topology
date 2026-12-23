/-
The inequality of Poincaré for co-closed one-forms.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.Compactness.SliceEstimate

/-!
# The inequality of Poincaré for co-closed one-forms

If `‖x‖ ≤ C (‖T x‖ + ‖K x‖)` with `K` compact and a map `π` is injective on the kernel of `T`,
then `‖x‖ ≤ C' (‖T x‖ + ‖π x‖)`.  On a closed three-manifold with a frame this bounds a
co-closed one-form by its exterior derivative and by coordinates which separate the harmonic
forms.

## Main results

* `SeibergWitten.exists_norm_le_of_forall_eq_zero`: the abstract inequality.
* `SeibergWitten.exists_norm_le_curl`: the inequality of Gårding for co-closed one-forms.
* `SeibergWitten.exists_integral_sq_le_curl`: the inequality for one-forms.
-/

open scoped Manifold ContDiff Topology
open Set Quaternion Manifold MeasureTheory Module Filter Metric
open Manifold.SobolevEmbedding

noncomputable section

namespace SeibergWitten

/-- **The inequality of Poincaré, abstractly.** -/
theorem exists_norm_le_of_forall_eq_zero {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Submodule ℝ X}
    (hD : IsClosed (D : Set X)) {T : X →L[ℝ] Y} {K : X →L[ℝ] Z} (hK : IsCompactOperator K)
    {π : X →L[ℝ] W} {C : ℝ} (hC0 : 0 ≤ C) (hest : ∀ x ∈ D, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖))
    (hinj : ∀ x ∈ D, T x = 0 → π x = 0 → x = 0) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x ∈ D, ‖x‖ ≤ C' * (‖T x‖ + ‖π x‖) := by
  by_contra hne
  push Not at hne
  choose x hxD hx using fun n : ℕ => hne (n + 1) (by positivity)
  have hpos : ∀ n, 0 < ‖x n‖ := fun n =>
    lt_of_le_of_lt (by positivity) (hx n)
  set y : ℕ → X := fun n => ‖x n‖⁻¹ • x n with hy
  have hy1 : ∀ n, ‖y n‖ = 1 := fun n => by
    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos n).ne']
  have hsmall : ∀ n, ‖T (y n)‖ + ‖π (y n)‖ ≤ 1 / (n + 1 : ℝ) := fun n => by
    have h := (mul_le_mul_of_nonneg_left (hx n).le (inv_nonneg.2 (norm_nonneg (x n))))
    rw [inv_mul_cancel₀ (hpos n).ne'] at h
    rw [le_div_iff₀ (by positivity)]
    simp only [hy, map_smul, norm_smul, norm_inv, norm_norm]
    linarith
  have hTy : Tendsto (fun n => T (y n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (hsmall n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hπy : Tendsto (fun n => π (y n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (le_add_of_nonneg_left (norm_nonneg _)).trans (hsmall n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B, hB, hKB⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨k, -, φ, hφ, hk⟩ := hB.tendsto_subseq (x := fun n => K (y n)) fun n =>
    hKB ⟨y n, mem_closedBall_zero_iff.2 (hy1 n).le, rfl⟩
  have hyD : ∀ n, y n ∈ D := fun n => D.smul_mem _ (hxD n)
  have hcau : CauchySeq fun n => y (φ n) := by
    have h1 := (hTy.comp hφ.tendsto_atTop).cauchySeq
    have h2 := hk.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 h2 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := h1 (ε / (2 * C + 1)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := h2 (ε / (2 * C + 1)) (by positivity)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have e1 := hN₁ m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    have e2 := hN₂ m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn)
    have h := hest (y (φ m) - y (φ n)) (D.sub_mem (hyD _) (hyD _))
    rw [map_sub, map_sub] at h
    simp only [dist_eq_norm, Function.comp_apply] at e1 e2 ⊢
    calc ‖y (φ m) - y (φ n)‖ ≤ C * (ε / (2 * C + 1) + ε / (2 * C + 1)) :=
          h.trans (mul_le_mul_of_nonneg_left (add_le_add e1.le e2.le) hC0)
      _ < ε := by
          rw [← two_mul, ← mul_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcau
  have h0 : y₀ = 0 := hinj y₀ (hD.mem_of_tendsto hy₀ (Eventually.of_forall fun n => hyD _))
    (tendsto_nhds_unique ((T.continuous.tendsto y₀).comp hy₀) (hTy.comp hφ.tendsto_atTop))
    (tendsto_nhds_unique ((π.continuous.tendsto y₀).comp hy₀) (hπy.comp hφ.tendsto_atTop))
  have h1 : ‖y₀‖ = 1 := tendsto_nhds_unique hy₀.norm (by simp [hy1])
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

/-- The square of the norm in `L²` is the integral of the square of the norm. -/
theorem norm_sq_lp {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] {μ : Measure α}
    (z : Lp V 2 μ) : ‖z‖ ^ 2 = ∫ x, ‖z x‖ ^ 2 ∂μ := by
  have h2 : ((2 : ℕ) : ENNReal) = 2 := Nat.cast_ofNat
  have h := toReal_eLpNorm_pow (μ := μ) (f := ⇑z) (n := 2) two_ne_zero (h2.symm ▸ Lp.memLp z)
  rw [h2] at h
  rw [Lp.norm_def]
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] [CompactSpace M] in
/-- A linear condition on the jet, almost everywhere, cuts out a closed subspace of jets. -/
theorem exists_submodule_ae_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V]
    (he : IsLocalFrameOn I E ∞ e univ) (φ : M → (V × (Fin 3 → V)) →L[ℝ] ℝ) :
    ∃ D : Submodule ℝ ↥(frameSobolevJets V he), IsClosed (D : Set ↥(frameSobolevJets V he)) ∧
      ∀ J, J ∈ D ↔ ∀ᵐ x ∂frameVolume e, φ x (J.1 x) = 0 := by
  let D : Submodule ℝ ↥(frameSobolevJets V he) :=
    { carrier := {J | ∀ᵐ x ∂frameVolume e, φ x (J.1 x) = 0}
      zero_mem' := by
        filter_upwards [Lp.coeFn_zero (V × (Fin 3 → V)) 2 (frameVolume e)] with x hx
        rw [show (0 : ↥(frameSobolevJets V he)).1 x = 0 from hx, map_zero]
      add_mem' := fun {J K} hJ hK => by
        filter_upwards [hJ, hK, Lp.coeFn_add J.1 K.1] with x h1 h2 h3
        rw [show (J + K).1 x = J.1 x + K.1 x from h3, map_add, h1, h2, add_zero]
      smul_mem' := fun r J hJ => by
        filter_upwards [hJ, Lp.coeFn_smul r J.1] with x h1 h2
        rw [show (r • J).1 x = r • J.1 x from h2, map_smul, h1, smul_zero] }
  refine ⟨D, IsSeqClosed.isClosed fun J J₀ hJ hlim => ?_, fun J => Iff.rfl⟩
  obtain ⟨ψ, -, hψ⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtype_val.tendsto J₀).comp hlim)).exists_seq_tendsto_ae
  filter_upwards [hψ, ae_all_iff.2 hJ] with x hx h0
  exact tendsto_nhds_unique (((φ x).continuous.tendsto _).comp hx)
    (tendsto_const_nhds.congr fun n => (h0 (ψ n)).symm)

omit [T2Space M] [CompactSpace M] in
/-- The one-form of a jet and its derivatives are square integrable. -/
theorem memLp_oneFormJet {he : IsLocalFrameOn I E ∞ e univ}
    (J : ↥(frameSobolevJets (Fin 3 → ℝ) he)) :
    MemLp (fun x => (J.1 x).1) 2 (frameVolume e) ∧
      ∀ i, MemLp (fun x => (J.1 x).2 i) 2 (frameVolume e) :=
  ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).comp_memLp' (Lp.memLp J.1),
    fun i => ((ContinuousLinearMap.proj (φ := fun _ : Fin 3 => Fin 3 → ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ))).comp_memLp' (Lp.memLp J.1)⟩

/-- The square of the norm of a jet of a one-form is at most the sum of the squares. -/
theorem norm_sq_oneFormJet_le (J : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) :
    ‖J‖ ^ 2 ≤ (∑ j, J.1 j ^ 2) + ∑ i, ∑ j, J.2 i j ^ 2 := by
  have h1 := norm_sq_le_sum_sq J.1
  have h2 : ‖J.2‖ ^ 2 ≤ ∑ i, ∑ j, J.2 i j ^ 2 := by
    have h0 : 0 ≤ ∑ i, ∑ j, J.2 i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [← Real.le_sqrt (norm_nonneg _) h0]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    exact Real.le_sqrt_of_sq_le ((norm_sq_le_sum_sq _).trans (Finset.single_le_sum
      (f := fun i => ∑ j, J.2 i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.mem_univ i)))
  have h3 : 0 ≤ ∑ j, J.1 j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h4 : 0 ≤ ∑ i, ∑ j, J.2 i j ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [Prod.norm_def]
  rcases max_choice ‖J.1‖ ‖J.2‖ with h | h <;> rw [h] <;> linarith

omit [BoundarylessManifold I M] [T2Space M] in
/-- The exterior derivative of one-forms as an operator on jets. -/
theorem exists_curlLp (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ T : Lp ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) 2 (frameVolume e) →L[ℝ]
        Lp (Fin 3 → ℝ) 2 (frameVolume e),
      ∀ f, ⇑(T f) =ᵐ[frameVolume e] fun x k => (f x).2 (k + 1) (k + 2) - (f x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (f x).1 m := by
  set A : M → ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) →L[ℝ] (Fin 3 → ℝ) := fun x =>
    LinearMap.toContinuousLinearMap
      { toFun := fun J => fun k => J.2 (k + 1) (k + 2) - J.2 (k + 2) (k + 1)
          - ∑ m, structureFunction he (k + 1) (k + 2) m x * J.1 m
        map_add' := fun J K => funext fun k => by
          simp [mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun r J => funext fun k => by
          simp [mul_sub, Finset.mul_sum, mul_left_comm] } with hAdef
  have hA : Continuous A := continuous_toContinuousLinearMap fun J => by
    have hc : ∀ i j m, Continuous (structureFunction he i j m) := fun i j m =>
      (contMDiff_structureFunction he i j m).continuous
    simp only [hAdef, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    fun_prop
  obtain ⟨T, hT⟩ := exists_coefficientLp (ν := frameVolume e) hA
  exact ⟨T, fun f => hT f⟩

/-- A co-closed one-form is bounded in `L²_1` by its exterior derivative and itself. -/
theorem exists_norm_le_curl (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ↥(frameSobolevJets (Fin 3 → ℝ) he))
      (y : Lp (Fin 3 → ℝ) 2 (frameVolume e)),
      (⇑y =ᵐ[frameVolume e] fun x k => (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m) →
      (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
      ‖J‖ ≤ C * (‖y‖ + ‖jetValue he (Fin 3 → ℝ) J‖) := by
  obtain ⟨CG, hCG0, hCG⟩ := exists_integral_sq_oneForm_deriv_le he
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_family
    (F := fun _ x i => (frameDivergence he i x, fun j k => structureFunction he i j k x))
    (continuous_pi fun i => ((continuous_frameDivergence he i).comp continuous_snd).prodMk
      (continuous_pi fun j => continuous_pi fun k =>
        (contMDiff_structureFunction he i j k).continuous.comp continuous_snd))
    (isCompact_singleton (x := (0 : ℝ)))
  have hKδ : ∀ x i, |frameDivergence he i x| ≤ K := fun x i =>
    ((norm_fst_le (frameDivergence he i x, fun j k => structureFunction he i j k x)).trans
      (norm_le_pi_norm (fun i => (frameDivergence he i x,
        fun j k => structureFunction he i j k x)) i)).trans (hK 0 rfl x)
  have hKc : ∀ x i j k, |structureFunction he i j k x| ≤ K := fun x i j k =>
    (((norm_le_pi_norm (fun k => structureFunction he i j k x) k).trans
      ((norm_le_pi_norm (fun j k => structureFunction he i j k x) j).trans
        (norm_snd_le (frameDivergence he i x, fun j k => structureFunction he i j k x)))).trans
      (norm_le_pi_norm (fun i => (frameDivergence he i x,
        fun j k => structureFunction he i j k x)) i)).trans (hK 0 rfl x)
  set C := 3 + 2 * (6 + 63 * K ^ 2) + 3 * CG
  refine ⟨√C, Real.sqrt_nonneg _, fun J y hy hdiv => ?_⟩
  obtain ⟨hm, hmi⟩ := memLp_oneFormJet J
  set v := jetValue he (Fin 3 → ℝ) J
  have hv : ⇑v =ᵐ[frameVolume e] fun x => (J.1 x).1 := coeFn_jetValue he J
  have iN : Integrable (fun x => ‖y x‖ ^ 2 + ‖v x‖ ^ 2) (frameVolume e) :=
    (Lp.memLp y).norm.integrable_sq.fun_add (Lp.memLp v).norm.integrable_sq
  set N := ∫ x, (‖y x‖ ^ 2 + ‖v x‖ ^ 2) ∂frameVolume e with hN
  have ha : ∫ x, ∑ j, (J.1 x).1 j ^ 2 ∂frameVolume e ≤ 3 * N := by
    rw [hN, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component hm j).integrable_sq) (iN.const_mul 3) ?_
    filter_upwards [hv] with x hx
    have h : ∀ j, (J.1 x).1 j ^ 2 ≤ ‖v x‖ ^ 2 := fun j => by
      rw [← sq_abs, hx]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm (J.1 x).1 j) 2
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2, sq_nonneg ‖y x‖]
  have hc : ∀ i j, MemLp (fun x => (J.1 x).2 i j) 2 (frameVolume e) := fun i j =>
    memLp_component (hmi i) j
  have hg : ∫ x, ∑ i, ∑ j, (J.1 x).2 i j ^ 2 ∂frameVolume e ≤
      2 * ((6 + 63 * K ^ 2) * N) + CG * (3 * N) := by
    refine (hCG (fun x => (J.1 x).1) (fun i x => (J.1 x).2 i) hm hmi fun i => J.2 i).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ two_pos.le)
        (mul_le_mul_of_nonneg_left ha hCG0))
    rw [hN, ← integral_const_mul]
    refine integral_mono_ae ((memLp_finsetSum Finset.univ fun i _ => hc i i).integrable_sq.fun_add
      (integrable_finsetSum Finset.univ fun k _ =>
        ((hc (k + 1) (k + 2)).sub (hc (k + 2) (k + 1))).integrable_sq)) (iN.const_mul _) ?_
    filter_upwards [hdiv, hy, hv] with x h0 h1 h2
    refine (sq_divergence_skew_le he hK0 (hKδ x) (hKc x)
      (a := (J.1 x).1) (y := -(y x)) (g := fun i j => (J.1 x).2 i j) h0 fun l => ?_).trans ?_
    · rw [h1]
      rfl
    · rw [norm_neg, h2]
  have hsum : ‖J‖ ^ 2 ≤ C * N := by
    have hJn : ‖J‖ ^ 2 = ∫ x, ‖J.1 x‖ ^ 2 ∂frameVolume e := norm_sq_lp J.1
    have i1 : Integrable (fun x => ∑ j, (J.1 x).1 j ^ 2) (frameVolume e) :=
      integrable_finsetSum Finset.univ fun j _ => (memLp_component hm j).integrable_sq
    have i2 : Integrable (fun x => ∑ i, ∑ j, (J.1 x).2 i j ^ 2) (frameVolume e) :=
      integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
        (hc i j).integrable_sq
    rw [hJn]
    refine (integral_mono (Lp.memLp J.1).norm.integrable_sq (i1.fun_add i2)
      fun x => norm_sq_oneFormJet_le (J.1 x)).trans ?_
    rw [integral_add i1 i2]
    linarith
  calc ‖J‖ ≤ √(C * N) := Real.le_sqrt_of_sq_le hsum
    _ ≤ _ := by
      rw [Real.sqrt_mul (by positivity), hN, integral_add (Lp.memLp y).norm.integrable_sq
        (Lp.memLp v).norm.integrable_sq, ← norm_sq_lp, ← norm_sq_lp]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
        (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg y, norm_nonneg v]

/-- **The inequality of Poincaré for co-closed one-forms.**  If the linear coordinates `π` vanish
on no closed and co-closed one-form of class `L²_1` but `0`, then a co-closed one-form is bounded
in square mean by its exterior derivative and by `π`. -/
theorem exists_integral_sq_le_curl {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (he : IsLocalFrameOn I E ∞ e univ) {π : ↥(frameSobolevJets (Fin 3 → ℝ) he) →L[ℝ] W}
    (hπ : ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
      (∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m = 0) →
      π J = 0 → J = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      (∀ᵐ x ∂frameVolume e, ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0) →
      ∫ x, ∑ j, (J.1 x).1 j ^ 2 ∂frameVolume e ≤
        C * (∫ x, ∑ k : Fin 3, ((J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
          - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m) ^ 2 ∂frameVolume e
          + ‖π J‖ ^ 2) := by
  have := isFiniteMeasure_frameVolume he
  have := completeSpace_frameSobolevJets (V := Fin 3 → ℝ) he
  -- the co-closed forms
  obtain ⟨D, hD, hDmem⟩ := exists_submodule_ae_eq_zero he (V := Fin 3 → ℝ) fun x =>
    LinearMap.toContinuousLinearMap
      { toFun := fun J : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
          ∑ i, (J.2 i i + frameDivergence he i x * J.1 i)
        map_add' := fun J K => by simp [mul_add, add_add_add_comm, Finset.sum_add_distrib]
        map_smul' := fun r J => by simp [Finset.mul_sum, mul_add, mul_left_comm] }
  obtain ⟨T₀, hT₀⟩ := exists_curlLp he
  set T := T₀.comp (frameSobolevJets (Fin 3 → ℝ) he).subtypeL
  have hT : ∀ J : ↥(frameSobolevJets (Fin 3 → ℝ) he), ⇑(T J) =ᵐ[frameVolume e] fun x k =>
      (J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
        - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m := fun J => hT₀ J.1
  have hcoclosed : ∀ J, J ∈ D ↔ ∀ᵐ x ∂frameVolume e,
      ∑ i, ((J.1 x).2 i i + frameDivergence he i x * (J.1 x).1 i) = 0 := hDmem
  obtain ⟨C, hC0, hest⟩ := exists_norm_le_curl he
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_le_of_forall_eq_zero hD (T := T)
    (isCompactOperator_jetValue he) hC0
    (fun J hJ => hest J (T J) (hT J) ((hcoclosed J).1 hJ)) (π := π) fun J hJ h0 hπ0 => by
      refine hπ J ((hcoclosed J).1 hJ) ?_ hπ0
      filter_upwards [hT J, (Lp.eq_zero_iff_ae_eq_zero.1 h0)] with x h1 h2 k
      exact congrFun (h1.symm.trans h2) k
  refine ⟨6 * C' ^ 2, by positivity, fun J hJ => ?_⟩
  have hJD : J ∈ D := (hcoclosed J).2 hJ
  obtain ⟨hm, -⟩ := memLp_oneFormJet J
  have h1 : ∫ x, ∑ j, (J.1 x).1 j ^ 2 ∂frameVolume e ≤ 3 * ‖J‖ ^ 2 := by
    rw [show ‖J‖ ^ 2 = ∫ x, ‖J.1 x‖ ^ 2 ∂frameVolume e from norm_sq_lp J.1, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum Finset.univ fun j _ =>
      (memLp_component hm j).integrable_sq) ((Lp.memLp J.1).norm.integrable_sq.const_mul 3)
      fun x => ?_
    have h : ∀ j, (J.1 x).1 j ^ 2 ≤ ‖J.1 x‖ ^ 2 := fun j => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((norm_le_pi_norm (J.1 x).1 j).trans (norm_fst_le (J.1 x))) 2
    rw [Fin.sum_univ_three]
    linarith [h 0, h 1, h 2]
  have h2 : ‖T J‖ ^ 2 ≤ ∫ x, ∑ k : Fin 3, ((J.1 x).2 (k + 1) (k + 2) - (J.1 x).2 (k + 2) (k + 1)
      - ∑ m, structureFunction he (k + 1) (k + 2) m x * (J.1 x).1 m) ^ 2 ∂frameVolume e := by
    rw [norm_sq_lp]
    refine le_of_le_of_eq (integral_mono (Lp.memLp (T J)).norm.integrable_sq
      (integrable_finsetSum Finset.univ fun j _ =>
        (memLp_component (Lp.memLp (T J)) j).integrable_sq) fun x => norm_sq_le_sum_sq _)
      (integral_congr_ae ?_)
    filter_upwards [hT J] with x hx
    rw [hx]
  have h3 := pow_le_pow_left₀ (norm_nonneg J) (hC' J hJD) 2
  refine h1.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg C'), sq_nonneg (C' * (‖T J‖ - ‖π J‖))]

end SeibergWitten
