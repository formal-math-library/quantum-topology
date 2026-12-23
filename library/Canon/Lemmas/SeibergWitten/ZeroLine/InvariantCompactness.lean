/-
Compactness for systems of Dirac type on a vector space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalRellich
import Canon.Lemmas.SeibergWitten.ZeroLine.BoundedSolution
import Canon.Lemmas.SeibergWitten.ZeroLine.InvariantSystem

/-!
# Compactness for quadratic systems of Dirac type

On a space of dimension three consider fields `W n` with
`D (W n) = -χ n (F + S (V n) + q (V n, V n))`, where `D` is an operator of Dirac type, `S` is linear
without derivatives, the functions `χ n` tend to one and `V n - W n` tends to zero. If the fields
are bounded on compact sets, a subsequence of them converges to a solution `U` of
`D U + F + S U + q (U, U) = 0`. For the regularity of the limit we take it as a field on the product
of the space with a line, where the dimension is four.

## Main result

* `SeibergWitten.ZeroLine.IsInvariantSystem.exists_limit`.
-/

open Filter Manifold MeasureTheory Module FurtherProofs
open PropertyP (ConvergesLocally IsDiracSymbol IsLocalJet IsWeakSolution)
open scoped ContDiff NNReal RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.ZeroLine

/-- The norm in square mean, from the integral of the square. -/
private theorem eLpNorm_two_le {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] {f : X → V} (hf : MemLp f 2 ν) {B : ℝ} (h : ∫ x, ‖f x‖ ^ 2 ∂ν ≤ B) :
    eLpNorm f 2 ν ≤ (√B).toNNReal := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [Real.sqrt_eq_rpow, one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) h (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P] {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E}
  {σ : ι → P →L[ℝ] P} {Z : E → P →L[ℝ] P} {R : E →L[ℝ] E} {T : P →L[ℝ] P}

/-- The derivatives are bounded in square mean on compact sets by bounds for the fields and their
images under the operator. -/
private theorem IsInvariantSystem.exists_eLpNorm_fderiv_le (h : IsInvariantSystem b σ Z R T)
    {V : ℕ → E → P} (hV : ∀ n, ContDiff ℝ ∞ (V n))
    (hB : ∀ K : Set E, IsCompact K →
      ∃ B : ℝ, ∀ n, ∀ x ∈ K, ‖V n x‖ ≤ B ∧ ‖systemOperator b σ Z (V n) x‖ ≤ B) {K : Set E}
    (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ n i,
      eLpNorm (frameDeriv (basisFrame b) i (V n)) 2 ((frameVolume (basisFrame b)).restrict K) ≤
        C := by
  set he := isLocalFrameOn_basisFrame b
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff (I := 𝓘(ℝ, E)) (basisFrame b) hK
  set ν := frameVolume (basisFrame b)
  set u : ℕ → E → P := fun n x => θ x • V n x
  have hu (n : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, P) ∞ (u n) := hθ.smul (hV n).contMDiff
  have huc (n : ℕ) : HasCompactSupport (u n) := hθc.smul_right
  have hd (n : ℕ) (i : ι) (x : E) : frameDeriv (basisFrame b) i (u n) x =
      θ x • frameDeriv (basisFrame b) i (V n) x + frameDeriv (basisFrame b) i θ x • V n x :=
    frameDeriv_fun_smul _ i (hθ.mdifferentiableAt (by simp))
      ((hV n).contMDiff.mdifferentiableAt (by simp))
  -- the bounds on the support of the cut-off
  obtain ⟨B, hB⟩ := hB _ hθc.isCompact
  set Φ : E × P × P → P := fun a => θ a.1 • (a.2.2 - Z a.1 a.2.1) +
    ∑ i, frameDeriv (basisFrame b) i θ a.1 • σ i a.2.1
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun a : E × P × P => Z a.1 a.2.1 :=
      (h.contDiff.continuous.comp continuous_fst).clm_apply (continuous_fst.comp continuous_snd)
    refine ((hθ.continuous.comp continuous_fst).smul
      ((continuous_snd.comp continuous_snd).sub h1)).add (continuous_finsetSum _ fun i _ => ?_)
    exact ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
      hθ).continuous.comp continuous_fst).smul ((σ i).continuous.comp
        (continuous_fst.comp continuous_snd))
  obtain ⟨C₁, hC₁⟩ := (hθc.isCompact.prod ((isCompact_closedBall (0 : P) B).prod
    (isCompact_closedBall (0 : P) B))).exists_bound_of_continuousOn hΦ.continuousOn
  obtain ⟨C₂, hC₂⟩ := (hθc.isCompact.prod
    (isCompact_closedBall (0 : P) B)).exists_bound_of_continuousOn
      ((hθ.continuous.comp continuous_fst).smul continuous_snd).continuousOn
  obtain ⟨N, hN⟩ := hθc.isCompact.exists_bound_of_continuousOn (f := fun x (a : ι × ι × ι) =>
    structureFunction he a.1 a.2.1 a.2.2 x) (continuous_pi fun a =>
      (contMDiff_structureFunction he _ _ _).continuous).continuousOn
  have hS (n : ℕ) (x : E) : ∑ i, σ i (frameDeriv (basisFrame b) i (u n) x) =
      Φ (x, V n x, systemOperator b σ Z (V n) x) := by
    simp only [Φ, hd, systemOperator, add_sub_cancel_right, map_add, map_smul,
      Finset.sum_add_distrib, Finset.smul_sum, frameDeriv_basisFrame]
  have hsub (n : ℕ) : tsupport (u n) ⊆ tsupport θ := tsupport_smul_subset_left θ (V n)
  -- integrals of functions which are bounded on the support
  have hint {f : E → P} {C : ℝ} (h0 : ∀ x ∉ tsupport θ, f x = 0)
      (hC : ∀ x ∈ tsupport θ, ‖f x‖ ≤ C) :
      ∫ x, ‖f x‖ ^ 2 ∂ν ≤ C ^ 2 * ν.real (tsupport θ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport θ) fun x hx => by
      simp [h0 x hx]]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      hθc.isCompact.measure_lt_top fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx) 2
  have key (n : ℕ) : ∫ x, ∑ i, ‖frameDeriv (basisFrame b) i (u n) x‖ ^ 2 ∂ν ≤
      2 * (C₁ ^ 2 * ν.real (tsupport θ)) + FrameDiracType.gardingConstant σ N *
        (C₂ ^ 2 * ν.real (tsupport θ)) := by
    refine (FrameDiracType.integral_sq_frameDeriv_le_of_bound he h.inner_symbol h.clifford (hu n)
      (huc n) fun x hx i j k => (norm_le_pi_norm _ (i, j, k)).trans (hN x (hsub n hx))).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hint (fun x hx => ?_) fun x hx => ?_) zero_le_two)
          (mul_le_mul_of_nonneg_left (hint (fun x hx => ?_) fun x hx => ?_)
            (FrameDiracType.gardingConstant_nonneg σ N)))
    · simp [frameDeriv_eq_zero_of_notMem_tsupport _ _ fun hx' => hx (hsub n hx')]
    · rw [hS]
      exact hC₁ _ ⟨hx, mem_closedBall_zero_iff.2 (hB n x hx).1,
        mem_closedBall_zero_iff.2 (hB n x hx).2⟩
    · simp [u, image_eq_zero_of_notMem_tsupport hx]
    · exact hC₂ (x, V n x) ⟨hx, mem_closedBall_zero_iff.2 (hB n x hx).1⟩
  have hdc (n : ℕ) (i : ι) : Continuous (frameDeriv (basisFrame b) i (u n)) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hu n)).continuous
  have hds (n : ℕ) (i : ι) : HasCompactSupport (frameDeriv (basisFrame b) i (u n)) :=
    hasCompactSupport_frameDeriv _ i (huc n)
  have hKd (n : ℕ) (i : ι) (x : E) (hx : x ∈ K) :
      frameDeriv (basisFrame b) i (u n) x = frameDeriv (basisFrame b) i (V n) x := by
    rw [hd, (hθ1 x hx).1, (hθ1 x hx).2, one_smul, zero_smul, add_zero]
  have hint' (n : ℕ) (i : ι) : Integrable (fun x => ‖frameDeriv (basisFrame b) i (u n) x‖ ^ 2) ν :=
    ((hdc n i).norm.pow 2).integrable_of_hasCompactSupport ((hds n i).mono fun x hx hx' =>
      hx (by simp [hx']))
  refine ⟨_, fun n i => eLpNorm_two_le ?_ (le_trans ?_ (key n))⟩
  · refine (((hdc n i).memLp_of_hasCompactSupport (hds n i)).restrict K).ae_eq ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx using hKd n i x hx
  · rw [← setIntegral_congr_fun hK.measurableSet fun x hx =>
      congrArg (‖·‖ ^ 2) (hKd n i x hx)]
    refine (setIntegral_le_integral (hint' n i) (ae_of_all _ fun x => sq_nonneg _)).trans
      (integral_mono (hint' n i) (integrable_finsetSum _ fun j _ => hint' n j) fun x =>
        Finset.single_le_sum (f := fun j => ‖frameDeriv (basisFrame b) j (u n) x‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- Continuous functions are square integrable on compact sets. -/
private theorem memLp_restrict {X V : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {ν : Measure X}
    [IsFiniteMeasureOnCompacts ν] [NormedAddCommGroup V] {f : X → V} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) : MemLp f 2 (ν.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem hK.measurableSet).mono hC)

/-- **Compactness.** Fields which are bounded on compact sets together with their images under the
operator have a subsequence that converges almost everywhere. -/
private theorem IsInvariantSystem.exists_subseq (h : IsInvariantSystem b σ Z R T) {V : ℕ → E → P}
    (hV : ∀ n, ContDiff ℝ ∞ (V n)) (hB : ∀ K : Set E, IsCompact K →
      ∃ B : ℝ, ∀ n, ∀ x ∈ K, ‖V n x‖ ≤ B ∧ ‖systemOperator b σ Z (V n) x‖ ≤ B)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (φ : ℕ → ℕ) (U : E → P), StrictMono φ ∧ AEStronglyMeasurable U μ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => V (φ n) x) atTop (𝓝 (U x)) := by
  set he := isLocalFrameOn_basisFrame b
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨c, hc0, hct, hc⟩ := exists_frameVolume_basisFrame b μ
  obtain ⟨φ, U, hφ, -, hU⟩ := PropertyP.exists_subseq_convergesLocally (he := he) (u := V)
    (g := fun n i => frameDeriv (basisFrame b) i (V n)) (fun n => ⟨fun K hK =>
      memLp_restrict (hV n).continuous hK, fun i K hK => memLp_restrict (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he i) (hV n).contMDiff).continuous hK,
      fun i => isWeakFrameDeriv_frameDeriv he i ((hV n).contMDiff.of_le (by simp))⟩) fun K hK => by
    obtain ⟨C, hC⟩ := h.exists_eLpNorm_fderiv_le hV hB hK
    obtain ⟨B, hB⟩ := hB K hK
    refine ⟨max C (√(B ^ 2 * (frameVolume (basisFrame b)).real K)).toNNReal, fun n => ⟨?_, fun i =>
      (hC n i).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))⟩⟩
    refine (eLpNorm_two_le (memLp_restrict (hV n).continuous hK) ?_).trans
      (ENNReal.coe_le_coe.2 (le_max_right _ _))
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
      fun x hx => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB n x hx).1 2
  rw [hc, Measure.ae_ennreal_smul_measure_eq hc0] at hU
  exact ⟨φ, U, hφ, aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hV (φ n)).continuous.aestronglyMeasurable) hU, hU⟩

/-- Dominated convergence on compact sets. -/
private theorem convergesLocally_one {X V : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsFiniteMeasureOnCompacts ν]
    [NormedAddCommGroup V] {a : ℕ → X → V} {f : X → V} (ha : ∀ n, AEStronglyMeasurable (a n) ν)
    (hB : ∀ K : Set X, IsCompact K → ∃ B : ℝ, ∀ n, ∀ x ∈ K, ‖a n x‖ ≤ B)
    (h : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    ConvergesLocally 1 ν a f := fun K hK => by
  obtain ⟨B, hB⟩ := hB K hK
  have : IsFiniteMeasure (ν.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have h1 (n : ℕ) : ∀ᵐ x ∂ν.restrict K, ‖a n x‖ ≤ B :=
    (ae_restrict_mem hK.measurableSet).mono (hB n)
  have h2 : ∀ᵐ x ∂ν.restrict K, Tendsto (fun n => a n x) atTop (𝓝 (f x)) := ae_restrict_of_ae h
  refine ⟨fun n => MemLp.of_bound (ha n).restrict B (h1 n), MemLp.of_bound
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (ha n).restrict) h2) B ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 h1, h2] with x hx hx' using le_of_tendsto hx'.norm (.of_forall hx)
  · have h3 := tendsto_lintegral_norm_of_dominated_convergence (fun n => (ha n).restrict)
      (bound := fun _ => B) (integrable_const B).2 h1 h2
    simpa only [eLpNorm_one_eq_lintegral_enorm, ofReal_norm, Pi.sub_apply] using h3

section Three

variable {b : Basis (Fin 3) ℝ E} {σ : Fin 3 → P →L[ℝ] P}

/-- The basis of the product with a line. -/
private def lineBasis (b : Basis (Fin 3) ℝ E) : Basis (Fin 4) ℝ (ℝ × E) :=
  ((Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv

/-- The symbol on the product with a line. -/
private def lineSymbol (σ : Fin 3 → P →L[ℝ] P) (k : Fin 4) : P →L[ℝ] P :=
  Sum.elim (fun _ : Fin 1 => ContinuousLinearMap.id ℝ P) σ (finSumFinEquiv.symm k)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ P] in
/-- The operator of first order on the product with a line, at a field which does not depend on the
line. -/
private theorem sum_lineSymbol {V : E → P} (hV : ContDiff ℝ ∞ V) (p : ℝ × E) :
    ∑ k, lineSymbol σ k (frameDeriv (basisFrame (lineBasis b)) k (fun p : ℝ × E => V p.2) p) =
      systemOperator b σ Z V p.2 - Z p.2 (V p.2) := by
  have h1 (w : ℝ × E) : fderiv ℝ (fun p : ℝ × E => V p.2) p w = fderiv ℝ V p.2 w.2 :=
    congrFun (congrArg DFunLike.coe (((hV.differentiable (by simp) p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E))).fderiv)) w
  simp only [frameDeriv_basisFrame, h1]
  refine ((finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).sum_comp _).symm.trans ?_
  rw [Fintype.sum_sum_type]
  simp [lineSymbol, lineBasis, systemOperator]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ P] in
/-- The symbol on the product with a line is of Dirac type. -/
private theorem IsInvariantSystem.isDiracSymbol (h : IsInvariantSystem b σ Z R T) :
    IsDiracSymbol (lineSymbol σ) where
  inner_add_inner k l p q := by
    obtain ⟨k, rfl⟩ := (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).surjective k
    obtain ⟨l, rfl⟩ := (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).surjective l
    simp only [lineSymbol, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases k with k | i <;> rcases l with l | j
    · simp [Subsingleton.elim k l, two_mul]
    · simp [h.inner_symbol]
    · simp [h.inner_symbol]
    · have h1 := congrArg (⟪p, ·⟫) (h.clifford i j q)
      simp only [inner_add_right, real_inner_smul_right] at h1
      simp only [Sum.elim_inr, h.inner_symbol, Sum.inr.injEq]
      split_ifs at h1 ⊢ <;> linarith
  surjective k p := by
    obtain ⟨k, rfl⟩ := (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).surjective k
    simp only [lineSymbol, Equiv.symm_apply_apply]
    rcases k with k | i
    · exact ⟨p, rfl⟩
    · refine ⟨-σ i p, ?_⟩
      refine smul_right_injective P (two_ne_zero' ℝ) ?_
      simp only [Sum.elim_inr, map_neg, smul_neg]
      rw [two_smul ℝ (σ i (σ i p)), h.clifford i i p, if_pos rfl, neg_smul, neg_neg]


omit [FiniteDimensional ℝ P] in
/-- Statements that hold almost everywhere hold almost everywhere on the product with a line. -/
private theorem ae_lineBasis (b : Basis (Fin 3) ℝ E) {μ : Measure E} [μ.IsAddHaarMeasure]
    {p : ℝ × E → Prop} : (∀ᵐ a ∂frameVolume (basisFrame (lineBasis b)), p a) ↔
      ∀ᵐ a ∂(volume.prod μ : Measure (ℝ × E)), p a := by
  have : (volume.prod μ : Measure (ℝ × E)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c, hc0, -, hc⟩ := exists_frameVolume_basisFrame (lineBasis b) (volume.prod μ)
  rw [hc, Measure.ae_ennreal_smul_measure_iff hc0]

/-- Limits of fields are weak solutions on the product with a line. -/
private theorem isWeakSolution_of_tendsto {μ : Measure E} [μ.IsAddHaarMeasure] {W G : ℕ → E → P}
    (hW : ∀ n, ContDiff ℝ ∞ (W n)) (hG : ∀ n, Continuous (G n))
    (hWG : ∀ n x, systemOperator b σ Z (W n) x - Z x (W n x) = G n x)
    (hB : ∀ K : Set E, IsCompact K → ∃ B : ℝ, ∀ n, ∀ x ∈ K, ‖W n x‖ ≤ B ∧ ‖G n x‖ ≤ B)
    {U G' : E → P} (hU : ∀ᵐ x ∂μ, Tendsto (fun n => W n x) atTop (𝓝 (U x)))
    (hG' : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (G' x))) :
    IsWeakSolution (isLocalFrameOn_basisFrame (lineBasis b)) (lineSymbol σ) (fun p => U p.2)
      fun p => G' p.2 := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_basisFrame (lineBasis b))
  refine PropertyP.isWeakSolution_of_convergesLocally (F := fun n p => W n p.2)
    (K := fun n p => G n p.2) (fun n => ?_)
    (convergesLocally_one (fun n => ((hW n).continuous.comp continuous_snd).aestronglyMeasurable)
      (fun K hK => ?_) ((ae_lineBasis b).2 (Measure.quasiMeasurePreserving_snd.ae hU)))
    (convergesLocally_one (fun n => ((hG n).comp continuous_snd).aestronglyMeasurable)
      (fun K hK => ?_) ((ae_lineBasis b).2 (Measure.quasiMeasurePreserving_snd.ae hG')))
  · refine (PropertyP.isWeakSolution_of_contMDiff _ (lineSymbol σ)
      ((hW n).comp contDiff_snd).contMDiff).congr (ae_eq_refl _) (ae_of_all _ fun p => ?_)
    exact (sum_lineSymbol (Z := Z) (hW n) p).trans (hWG n p.2)
  · obtain ⟨B, hB⟩ := hB _ (hK.image continuous_snd)
    exact ⟨B, fun n p hp => (hB n p.2 ⟨p, hp, rfl⟩).1⟩
  · obtain ⟨B, hB⟩ := hB _ (hK.image continuous_snd)
    exact ⟨B, fun n p hp => (hB n p.2 ⟨p, hp, rfl⟩).2⟩

/-- Smooth weak solutions are solutions. -/
private theorem eq_of_isWeakSolution (hZ : ContDiff ℝ ∞ Z) {w G : E → P} (hw : ContDiff ℝ ∞ w)
    (hG : Continuous G) (h : IsWeakSolution (isLocalFrameOn_basisFrame (lineBasis b)) (lineSymbol σ)
      (fun p => w p.2) fun p => G p.2) (x : E) :
    systemOperator b σ Z w x - Z x (w x) = G x := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_basisFrame (lineBasis b))
  have := isOpenPosMeasure_frameVolume (isLocalFrameOn_basisFrame (lineBasis b))
  have h1 : Continuous fun p : ℝ × E => systemOperator b σ Z w p.2 - Z p.2 (w p.2) :=
    ((contDiff_systemOperator hZ hw).sub (hZ.clm_apply hw)).continuous.comp continuous_snd
  have h2 : Continuous fun p : ℝ × E => G p.2 := hG.comp continuous_snd
  have h3 := (PropertyP.isWeakSolution_of_contMDiff (isLocalFrameOn_basisFrame (lineBasis b))
    (lineSymbol σ) (hw.comp contDiff_snd).contMDiff).congr (ae_eq_refl _)
      (ae_of_all _ (sum_lineSymbol (Z := Z) hw))
  exact congrFun ((Continuous.ae_eq_iff_eq _ h1 h2).1
    (h3.ae_eq h h1.locallyIntegrable h2.locallyIntegrable)) (0, x)

/-- Locally bounded weak solutions are smooth solutions. -/
private theorem IsInvariantSystem.exists_contDiff (h : IsInvariantSystem b σ Z R T)
    {S : E → P →L[ℝ] P} (hS : ContDiff ℝ ∞ S) (q : P →L[ℝ] P →L[ℝ] P) {F : E → P}
    (hF : ContDiff ℝ ∞ F) {μ : Measure E} [μ.IsAddHaarMeasure] {U : E → P}
    (hU : AEStronglyMeasurable U μ)
    (hB : ∀ K : Set E, IsCompact K → ∃ B : ℝ, ∀ᵐ x ∂μ, x ∈ K → ‖U x‖ ≤ B)
    (hUw : IsWeakSolution (isLocalFrameOn_basisFrame (lineBasis b)) (lineSymbol σ)
      (fun p => U p.2) fun p => -F p.2 - ((Z p.2 + S p.2) (U p.2) + q (U p.2) (U p.2))) :
    ∃ w : E → P, ContDiff ℝ ∞ w ∧ U =ᵐ[μ] w ∧
      ∀ x, systemOperator b σ Z w x + (F x + S x (w x) + q (w x) (w x)) = 0 := by
  have hE : finrank ℝ (ℝ × E) = 4 := by
    rw [finrank_prod, finrank_self, finrank_eq_card_basis b, Fintype.card_fin]
  set he := isLocalFrameOn_basisFrame (lineBasis b)
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hsnd {p : E → Prop} (hp : ∀ᵐ x ∂μ, p x) :
      ∀ᵐ a ∂frameVolume (basisFrame (lineBasis b)), p a.2 :=
    (ae_lineBasis b).2 (Measure.quasiMeasurePreserving_snd.ae hp)
  have hU' : AEStronglyMeasurable (fun p : ℝ × E => U p.2)
      (frameVolume (basisFrame (lineBasis b))) := by
    have h1 := hU.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)))
    exact ⟨h1.mk _, h1.stronglyMeasurable_mk, (ae_lineBasis b).2 h1.ae_eq_mk⟩
  have hB' (K : Set (ℝ × E)) (hK : IsCompact K) :
      ∃ B : ℝ, ∀ᵐ p ∂frameVolume (basisFrame (lineBasis b)), p ∈ K → ‖U p.2‖ ≤ B := by
    obtain ⟨B, hB⟩ := hB _ (hK.image continuous_snd)
    exact ⟨B, (hsnd hB).mono fun p hp hpK => hp ⟨p, hpK, rfl⟩⟩
  have hZS : ContDiff ℝ ∞ fun x => Z x + S x := h.contDiff.add hS
  obtain ⟨w, hw, hUw'⟩ := exists_contMDiff_of_isWeakSolution hE h.isDiracSymbol
    (hZS.comp contDiff_snd).contMDiff q (κ := fun p => -F p.2)
    (hF.comp contDiff_snd).neg.contMDiff hU' hB' hUw
  obtain ⟨t, ht⟩ := (Measure.ae_ae_of_ae_prod ((ae_lineBasis b (μ := μ)).1 hUw')).exists
  have hwt : ContDiff ℝ ∞ fun x => w (t, x) := hw.contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun x => w (t, x), hwt, ht, fun x => ?_⟩
  have h1 := eq_of_isWeakSolution (b := b) (σ := σ) (Z := Z) h.contDiff hwt (G := fun x => -F x -
    ((Z x + S x) (w (t, x)) + q (w (t, x)) (w (t, x)))) (hF.continuous.neg.sub
      ((hZS.continuous.clm_apply hwt.continuous).add ((q.continuous.comp
        hwt.continuous).clm_apply hwt.continuous))) (hUw.congr (hsnd (p := fun x => U x = w (t, x))
          ht) ((hsnd (p := fun x => U x = w (t, x)) ht).mono fun p hp => by simp only [hp])) x
  rw [sub_eq_iff_eq_add, _root_.add_apply] at h1
  rw [h1]
  abel

/-- **Limits of approximate solutions** of a quadratic system are solutions. -/
theorem IsInvariantSystem.exists_limit (h : IsInvariantSystem b σ Z R T) {S : E → P →L[ℝ] P}
    (hS : ContDiff ℝ ∞ S) (q : P →L[ℝ] P →L[ℝ] P) {F : E → P} (hF : ContDiff ℝ ∞ F)
    {χ : ℕ → E → ℝ} (hχ : ∀ n, Continuous (χ n)) (hχ1 : ∀ n x, |χ n x| ≤ 1)
    (hχ' : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    {V W : ℕ → E → P} (hV : ∀ n, Continuous (V n)) (hW : ∀ n, ContDiff ℝ ∞ (W n)) {L : E → ℝ}
    (hL : Continuous L) (hVL : ∀ n x, ‖V n x‖ ≤ L x) (hWL : ∀ n x, ‖W n x‖ ≤ L x)
    (hVW : ∀ x, Tendsto (fun n => V n x - W n x) atTop (𝓝 0))
    (hD : ∀ n x, systemOperator b σ Z (W n) x =
      -(χ n x • (F x + S x (V n x) + q (V n x) (V n x))))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (φ : ℕ → ℕ) (U : E → P), StrictMono φ ∧ ContDiff ℝ ∞ U ∧
      (∀ x, systemOperator b σ Z U x + (F x + S x (U x) + q (U x) (U x)) = 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => W (φ n) x) atTop (𝓝 (U x)) := by
  -- the right sides are continuous functions of the fields
  set Φ : E × ℝ × P × P → P := fun a =>
    -(a.2.1 • (F a.1 + S a.1 a.2.2.1 + q a.2.2.1 a.2.2.1)) - Z a.1 a.2.2.2
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun a : E × ℝ × P × P => Z a.1 a.2.2.2 :=
      (h.contDiff.continuous.comp continuous_fst).clm_apply
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have h2 : Continuous fun a : E × ℝ × P × P => a.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    exact (((continuous_fst.comp continuous_snd).smul (((hF.continuous.comp continuous_fst).add
      ((hS.continuous.comp continuous_fst).clm_apply h2)).add
        ((q.continuous.comp h2).clm_apply h2))).neg).sub h1
  have hB (K : Set E) (hK : IsCompact K) : ∃ B : ℝ, ∀ n, ∀ x ∈ K, ‖W n x‖ ≤ B ∧
      ‖Φ (x, χ n x, V n x, 0)‖ ≤ B ∧ ‖Φ (x, χ n x, V n x, W n x)‖ ≤ B := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
    have hB' (x : E) (hx : x ∈ K) : L x ≤ B := (le_abs_self _).trans (hB x hx)
    obtain ⟨C, hC⟩ := (hK.prod ((isCompact_closedBall (0 : ℝ) 1).prod
      ((isCompact_closedBall (0 : P) B).prod (isCompact_closedBall (0 : P)
        B)))).exists_bound_of_continuousOn hΦ.continuousOn
    refine ⟨max B C, fun n x hx => ⟨((hWL n x).trans (hB' x hx)).trans (le_max_left _ _),
      (hC _ ⟨hx, mem_closedBall_zero_iff.2 (hχ1 n x), mem_closedBall_zero_iff.2 ((hVL n x).trans
        (hB' x hx)), mem_closedBall_zero_iff.2 ?_⟩).trans (le_max_right _ _),
      (hC _ ⟨hx, mem_closedBall_zero_iff.2 (hχ1 n x), mem_closedBall_zero_iff.2 ((hVL n x).trans
        (hB' x hx)), mem_closedBall_zero_iff.2 ((hWL n x).trans (hB' x hx))⟩).trans
          (le_max_right _ _)⟩⟩
    rw [norm_zero]
    exact (norm_nonneg _).trans ((hVL n x).trans (hB' x hx))
  have hD' (n : ℕ) (x : E) : systemOperator b σ Z (W n) x = Φ (x, χ n x, V n x, 0) := by
    rw [hD]
    simp [Φ]
  obtain ⟨φ, U, hφ, hU, hWU⟩ := h.exists_subseq hW (fun K hK => by
    obtain ⟨B, hB⟩ := hB K hK
    exact ⟨B, fun n x hx => ⟨(hB n x hx).1, hD' n x ▸ (hB n x hx).2.1⟩⟩) μ
  -- the limit is a solution
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Φ (x, χ (φ n) x, V (φ n) x, W (φ n) x)) atTop
      (𝓝 (Φ (x, 1, U x, U x))) := by
    filter_upwards [hWU] with x hx
    have h2 := ((hVW x).comp hφ.tendsto_atTop).add hx
    simp only [Function.comp_apply, sub_add_cancel, zero_add] at h2
    exact (hΦ.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (((hχ' x).comp hφ.tendsto_atTop).prodMk_nhds (h2.prodMk_nhds hx)))
  have h1 := isWeakSolution_of_tendsto (b := b) (σ := σ) (Z := Z) (fun n => hW (φ n))
    (G := fun n x => Φ (x, χ (φ n) x, V (φ n) x, W (φ n) x)) (fun n => hΦ.comp
      (continuous_id.prodMk ((hχ _).prodMk ((hV _).prodMk (hW _).continuous))))
    (fun n x => by rw [hD']; simp [Φ]) (fun K hK => by
      obtain ⟨B, hB⟩ := hB K hK
      exact ⟨B, fun n x hx => ⟨(hB (φ n) x hx).1, (hB (φ n) x hx).2.2⟩⟩) hWU hlim
  obtain ⟨w, hw, hUw, hwD⟩ := h.exists_contDiff hS q hF hU (fun K hK => by
    obtain ⟨B, hB⟩ := hB K hK
    exact ⟨B, hWU.mono fun x hx hxK => le_of_tendsto hx.norm (.of_forall fun n =>
      (hB (φ n) x hxK).1)⟩) (h1.congr (ae_eq_refl _) (ae_of_all _ fun p => by simp [Φ]; abel))
  exact ⟨φ, w, hφ, hw, hwD, by filter_upwards [hWU, hUw] with x hx hx' using hx' ▸ hx⟩

end Three

end SeibergWitten.ZeroLine
