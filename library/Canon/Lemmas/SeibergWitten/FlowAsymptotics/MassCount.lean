/-
The number of small eigenvalues of an operator with a mass on a closed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameHodge.SmallDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.GappedFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.LargeTerm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Few small eigenvalues of an operator with a mass

A **mass** of a self-adjoint operator of Dirac type on a closed three-manifold is a term which
anticommutes with the Clifford operators. If the mass is large and varies slowly, the operator has
no small eigenvalues. Here the mass is there only in the mean: the operator differs from one with a
mass by a term which is small where a density is small. The number of small eigenvalues is then
bounded by the integral of the density, on the scale of the mass: on each cell of a cover on which
the density is small in the mean, the inequality of Poincaré bounds the term, and each other cell
gives finitely many conditions.

## Main results

* `exists_norm_jet_le`: the elliptic estimate, with a uniform constant.
* `exists_eigenCount_le_integral`: few small eigenvalues.
-/

open Set MeasureTheory Manifold Module
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent
open FurtherProofs.PropertyP (coeFn_diracOperator_zero diracConstant diracConstant_pos
  diracOperator norm_le_diracConstant_mul)

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {σ : Fin 3 → F →L[ℝ] F}

omit [FiniteDimensional ℝ F] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- The term of order zero is bounded by the structure functions. -/
theorem norm_halfDivergence_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {K : ℝ} {y : Y}
    (hK : ∀ i j k, |structureFunction he i j k y| ≤ K) :
    ‖halfDivergence he σ (fun _ => 1) y‖ ≤ 2 * K * ∑ k, ‖σ k‖ := by
  have h1 (b : Fin 3) : |frameDivergence he b y| ≤ 3 * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ K fun j _ => hK j b j).trans_eq ?_)
    simp
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 0 0)
  have h2 : halfDivergence he σ (fun _ => 1) y =
      ∑ b, (1 / 2 * frameDivergence he b y) • σ b := by
    simp [halfDivergence, Matrix.one_apply, Finset.smul_sum, smul_smul, frameDeriv_fun_const]
  rw [h2, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun b _ => ?_
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [h1 b]

/-- **The elliptic estimate**, with a constant which depends only on the Clifford operators and on a
bound of the structure functions. -/
theorem exists_norm_jet_le (hσ : IsCliffordSystem σ) (K : ℝ) :
    ∃ C, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ y i j k, |structureFunction he i j k y| ≤ K) → ∀ a : frameSobolevJets F he,
        ‖a‖ ≤ C * (‖diracL he σ _ isFrameChange_one a‖ + ‖jetValue he F a‖) := by
  have hγ := FurtherProofs.InstantonKnot.isDiracSymbol_of_skew hσ.skew hσ.clifford
  set d := 2 * |K| * ∑ k, ‖σ k‖
  refine ⟨diracConstant σ K * (1 + d), fun {e} he hK a => ?_⟩
  have h1 := norm_le_diracConstant_mul (τ := fun _ => 0)
    ⟨contMDiff_const, fun R => isClosed_const.isCompact, 0, by simp [frameDeriv_fun_const]⟩ hγ hK a
  have h2 : ‖diracL he σ _ isFrameChange_one a - diracOperator he σ 0 a‖ ≤
      d * ‖jetValue he F a‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (diracL he σ _ isFrameChange_one a) (diracOperator he σ 0 a),
      coeFn_diracL (σ := σ) he isFrameChange_one a, coeFn_jetValue he a,
      coeFn_diracOperator_zero (γ := σ) a] with y h2 h3 h4 h5
    have h6 : diracAt he σ (fun _ => 1) y (a.1 y) - ∑ i, σ i ((a.1 y).2 i) =
        halfDivergence he σ (fun _ => 1) y (a.1 y).1 := by
      rw [← Prod.mk.eta (p := a.1 y), diracAt_apply]
      simp [Matrix.one_apply]
    rw [h2, Pi.sub_apply, h3, h4, h5, h6]
    refine ContinuousLinearMap.le_of_opNorm_le _ ((norm_halfDivergence_le he (hK y)).trans ?_) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K) zero_le_two)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have h3 := norm_sub_norm_le (diracOperator he σ 0 a) (diracL he σ _ isFrameChange_one a)
  rw [norm_sub_rev] at h3
  have h4 : 0 ≤ d * ‖diracL he σ _ isFrameChange_one a‖ := by positivity
  rw [mul_assoc]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (diracConstant_pos σ K).le)
  linarith

private theorem integral_norm_sq_eq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {ν : Measure X} {f : X → V} (hf : MemLp f 2 ν) :
    ∫ y, ‖f y‖ ^ 2 ∂ν = (eLpNorm f 2 ν).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp

private theorem norm_sq_eq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {ν : Measure X}
    (f : Lp V 2 ν) : ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  rw [integral_norm_sq_eq (Lp.memLp f), Lp.norm_def]

private theorem integral_sq_le_of_eLpNorm_le {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedAddCommGroup W] {ν : Measure X} {f : X → V} {g : X → W}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) {c : ℝ≥0} (h : eLpNorm f 2 ν ≤ c * eLpNorm g 2 ν) :
    ∫ y, ‖f y‖ ^ 2 ∂ν ≤ (c : ℝ) ^ 2 * ∫ y, ‖g y‖ ^ 2 ∂ν := by
  rw [integral_norm_sq_eq hf, integral_norm_sq_eq hg, ← mul_pow]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ((ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hg.2.ne) h).trans_eq ?_) 2
  simp

/-- **The inequality of Poincaré on the cells** of a cover, for functions of class `L²_1`. -/
private theorem exists_setIntegral_sub_sq_le (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {n s}, IsCellCover he C n s →
        ∀ a : frameSobolevJets F he, ∀ A ∈ s,
          ∫ y in A, ‖jetValue he F a y - ⨍ x in A, jetValue he F a x ∂frameVolume e‖ ^ 2
            ∂frameVolume e ≤ (C' / n) ^ 2 * ∫ y in A, ‖a.1 y‖ ^ 2 ∂frameVolume e := by
  obtain ⟨C', hC'⟩ := exists_eLpNorm_sub_average_le (I := 𝓡 3) (M := Y) (ι := Fin 3) F C
  refine ⟨C', fun {e he n s} hs a A hA => ?_⟩
  have := isFiniteMeasure_frameVolume he
  exact_mod_cast integral_sq_le_of_eLpNorm_le
    (((Lp.memLp (jetValue he F a)).restrict A).sub (memLp_const _)) ((Lp.memLp a.1).restrict A)
      ((hC' hs (Lp.memLp (jetValue he F a))
        (fun i => ((ContinuousLinearMap.proj i : (Fin 3 → F) →L[ℝ] F).comp
          (ContinuousLinearMap.snd ℝ F (Fin 3 → F))).comp_memLp' (Lp.memLp a.1))
        (fun i => (a.2 i).congr (coeFn_jetValue he a).symm .rfl) A hA).trans
          (mul_le_mul' le_rfl (eLpNorm_mono fun y => norm_snd_le (a.1 y))))

/-- **A mass** makes the operator large: the square of the norm is at least the sum of the squares
of the norms of the operator without the mass and of the mass, up to a factor. -/
private theorem norm_sq_add_le (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {μ : Y → ℝ}
    (hμ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ) (hμ1 : ∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6)
    {T : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    (hT : ∀ v, T v =ᵐ[frameVolume e] fun y => μ y • B (v y)) (a : frameSobolevJets F he) :
    ‖diracL he σ _ isFrameChange_one a‖ ^ 2 + ‖T (jetValue he F a)‖ ^ 2 / 2 ≤
      ‖diracL he σ _ isFrameChange_one a + T (jetValue he F a)‖ ^ 2 := by
  have hσ1 := (FurtherProofs.InstantonKnot.isDiracSymbol_of_skew hσ.skew hσ.clifford).norm_map
  obtain ⟨S, hS0, hS⟩ := SpinorFlow.exists_forall_two_mul_inner_eq he hσ (B := fun y => μ y • B)
    (hμ.smul contMDiff_const)
    (fun y v w => by simp only [_root_.smul_apply, real_inner_smul_left, real_inner_smul_right, hB])
    (fun y k v => by simp only [_root_.smul_apply, hB', map_smul, smul_neg]) hT
  set v := jetValue he F a
  have h1 : -(‖T v‖ ^ 2 / 2) ≤ ⟪S v, v⟫ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_div, ← integral_neg]
    refine integral_mono_ae ((L2.integrable_inner (T v) (T v)).div_const 2).neg
      (L2.integrable_inner (S v) v) ?_
    filter_upwards [hS0 v, hT v] with y h2 h3
    have h4 (k : Fin 3) : frameDeriv e k (fun y => μ y • B) y = frameDeriv e k μ y • B :=
      frameDeriv_clm_apply e k (ContinuousLinearMap.toSpanSingleton ℝ B)
        (hμ.mdifferentiableAt (by simp))
    have h5 : ‖∑ k, frameDeriv e k μ y • σ k (B (v y))‖ ≤ μ y ^ 2 / 2 * ‖v y‖ := by
      refine (norm_sum_le_of_le _ fun k _ => (norm_smul _ _).trans_le
        (mul_le_mul_of_nonneg_right (hμ1 k y) (norm_nonneg _))).trans_eq ?_
      simp only [hσ1, hB1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h2, h3, real_inner_self_eq_norm_sq, neg_le, ← inner_neg_left]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg, norm_smul, hB1, mul_pow, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_right ((congrArg norm ?_).trans_le h5) (norm_nonneg _)).trans_eq
      (by ring)
    simp [h4]
  have h2 := norm_add_sq_real (diracL he σ _ isFrameChange_one a) (T v)
  rw [hS a] at h2
  linarith

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
/-- A term that is small in the mean is small on functions which are close to a constant. -/
private theorem integral_sq_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {v w z : X → F} (hv : MemLp v 2 ν) (hw : MemLp w 2 ν) (hz : MemLp z 2 ν) {g : X → ℝ}
    (hg : Integrable g ν) (hg0 : ∀ y, 0 ≤ g y) {b c δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (h₁ : ∀ᵐ y ∂ν, ‖w y‖ ≤ c * ‖v y‖)
    (h₂ : ∀ᵐ y ∂ν, ‖w y‖ ^ 2 ≤ 4 * b ^ 2 * g y * ‖v y‖ ^ 2)
    (h₃ : ∀ᵐ y ∂ν, b * ‖v y‖ ≤ 2 * ‖z y‖) (h₄ : ∫ y, g y ∂ν ≤ δ * ν.real univ) (p : F) :
    ∫ y, ‖w y‖ ^ 2 ∂ν ≤ 64 * δ * ∫ y, ‖z y‖ ^ 2 ∂ν +
      (16 * δ * b ^ 2 + 2 * c ^ 2) * ∫ y, ‖v y - p‖ ^ 2 ∂ν := by
  have hd : Integrable (fun y => ‖v y - p‖ ^ 2) ν := (hv.sub (memLp_const p)).norm.integrable_sq
  have h5 (y : X) : ‖v y‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖v y - p‖ ^ 2 := by
    have h := norm_add_le p (v y - p)
    rw [add_sub_cancel] at h
    nlinarith [norm_nonneg (v y), sq_nonneg (‖p‖ - ‖v y - p‖)]
  have h5' (y : X) : ‖p‖ ^ 2 ≤ 2 * ‖v y‖ ^ 2 + 2 * ‖v y - p‖ ^ 2 := by
    have h := norm_sub_le (v y) (v y - p)
    rw [sub_sub_cancel] at h
    nlinarith [norm_nonneg p, sq_nonneg (‖v y‖ - ‖v y - p‖)]
  have h6 : ∫ y, ‖w y‖ ^ 2 ∂ν ≤
      8 * b ^ 2 * ‖p‖ ^ 2 * ∫ y, g y ∂ν + 2 * c ^ 2 * ∫ y, ‖v y - p‖ ^ 2 ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg.const_mul _) (hd.const_mul _)]
    refine integral_mono_ae hw.norm.integrable_sq ((hg.const_mul _).add (hd.const_mul _)) ?_
    filter_upwards [h₁, h₂] with y h1 h2
    have h3 : ‖w y‖ ^ 2 ≤ c ^ 2 * ‖v y‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h4 : 0 ≤ 4 * b ^ 2 * g y := mul_nonneg (by positivity) (hg0 y)
    obtain h8 | h8 := le_total (4 * b ^ 2 * g y) (c ^ 2)
    · have h9 := mul_le_mul_of_nonneg_left (h5 y) h4
      have h10 := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖v y - p‖)
      linarith
    · have h9 := mul_le_mul_of_nonneg_left (h5 y) (sq_nonneg c)
      have h10 := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖p‖)
      linarith
  have h7 : ν.real univ * (b ^ 2 * ‖p‖ ^ 2) ≤
      8 * ∫ y, ‖z y‖ ^ 2 ∂ν + 2 * b ^ 2 * ∫ y, ‖v y - p‖ ^ 2 ∂ν := by
    rw [← smul_eq_mul, ← integral_const, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hz.norm.integrable_sq.const_mul _) (hd.const_mul _)]
    refine integral_mono_ae (integrable_const _)
      ((hz.norm.integrable_sq.const_mul _).add (hd.const_mul _)) ?_
    filter_upwards [h₃] with y h3
    have h8 := pow_le_pow_left₀ (by positivity) h3 2
    nlinarith [h5' y, sq_nonneg b]
  have h8 := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 8 * b ^ 2 * ‖p‖ ^ 2)
  have h9 := mul_le_mul_of_nonneg_left h7 hδ
  linarith

section Cover

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {C : ℝ≥0} {n : ℕ}
  {s t : Finset (Set Y)} (hs : IsCellCover he C n s)
include hs

omit [T2Space Y] [CompactSpace Y] in
private theorem integral_le_sum {f : Y → ℝ} (hf : Integrable f (frameVolume e))
    (hf0 : ∀ y, 0 ≤ f y) :
    ∫ y, f y ∂frameVolume e ≤ ∑ A ∈ s, ∫ y in A, f y ∂frameVolume e := by
  have hA {A} (hA : A ∈ s) : Integrable (A.indicator f) (frameVolume e) :=
    hf.indicator (hs.measurableSet hA)
  calc ∫ y, f y ∂frameVolume e ≤ ∫ y, ∑ A ∈ s, A.indicator f y ∂frameVolume e := by
        refine integral_mono hf (integrable_finsetSum _ fun A => hA) fun y => ?_
        obtain ⟨A, hA, hy⟩ := hs.exists_mem y
        exact (indicator_of_mem hy f).symm.trans_le (Finset.single_le_sum (f := fun A : Set Y =>
          A.indicator f y) (fun A _ => indicator_nonneg (fun y _ => hf0 y) y) hA)
    _ = ∑ A ∈ s, ∫ y, A.indicator f y ∂frameVolume e := integral_finsetSum _ fun A => hA
    _ = _ := Finset.sum_congr rfl fun A hA => integral_indicator (hs.measurableSet hA)

omit [T2Space Y] [CompactSpace Y] in
private theorem sum_integral_le {f : Y → ℝ} (hf : Integrable f (frameVolume e))
    (hf0 : ∀ y, 0 ≤ f y) :
    ∑ A ∈ s, ∫ y in A, f y ∂frameVolume e ≤ C * ∫ y, f y ∂frameVolume e := by
  have h1 := hs.sum_lintegral_le fun y => ENNReal.ofReal (f y)
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf0), Finset.sum_congr rfl fun A _ =>
    (ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_of_all _ hf0)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun A _ => integral_nonneg hf0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (integral_nonneg hf0))).1 h1

omit [T2Space Y] in
/-- **Few cells** of a cover lie where densities are not small. -/
private theorem card_le (hts : t ⊆ s) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (h : ∀ A ∈ t, (∀ y ∈ A, 1 / 2 ≤ f y) ∨
      δ * (frameVolume e).real A ≤ ∫ y in A, g y ∂frameVolume e) :
    (t.card : ℝ) ≤ C ^ 2 * n ^ 3 / δ * ∫ y, (f y + g y) ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hi {g : Y → ℝ} (hg : Continuous g) : Integrable g (frameVolume e) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 {A} (hA : A ∈ t) : 1 ≤ C * n ^ 3 / δ * ∫ y in A, (f y + g y) ∂frameVolume e := by
    have h2 : δ * (frameVolume e).real A ≤ ∫ y in A, (f y + g y) ∂frameVolume e := by
      rw [integral_add (hi hf).restrict (hi hg).restrict]
      obtain h3 | h3 := h A hA
      · exact ((mul_le_mul_of_nonneg_right hδ1 measureReal_nonneg).trans_eq (mul_comm _ _)).trans
          ((setIntegral_ge_of_const_le (hs.measurableSet (hts hA)) (measure_ne_top _ _) h3
            (hi hf).integrableOn).trans (le_add_of_nonneg_right (integral_nonneg hg0)))
      · exact h3.trans (le_add_of_nonneg_left (integral_nonneg hf0))
    have h3 : 1 ≤ C * n ^ 3 * (frameVolume e).real A := by
      have h4 := hs.one_le (hts hA)
      rw [finrank_euclideanSpace_fin] at h4
      simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) h4
    refine h3.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by positivity)))
    field_simp
  calc (t.card : ℝ) = ∑ A ∈ t, 1 := by simp
    _ ≤ ∑ A ∈ t, C * n ^ 3 / δ * ∫ y in A, (f y + g y) ∂frameVolume e :=
        Finset.sum_le_sum fun A => h1
    _ ≤ C * n ^ 3 / δ * ∑ A ∈ s, ∫ y in A, (f y + g y) ∂frameVolume e := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hts fun A _ _ =>
          integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y)) (by positivity)
    _ ≤ C * n ^ 3 / δ * (C * ∫ y, (f y + g y) ∂frameVolume e) :=
        mul_le_mul_of_nonneg_left (sum_integral_le hs (hi (hf.add hg)) fun y =>
          add_nonneg (hf0 y) (hg0 y)) (by positivity)
    _ = _ := by ring

omit hs

omit [T2Space Y] [CompactSpace Y] in
/-- The mass varies by a factor of at most two on a cell. -/
private theorem le_two_mul (hs : IsCellCover he C n s) (hn : n ≠ 0) {μ : Y → ℝ}
    (hμ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ) (hμ0 : ∀ y, 0 < μ y)
    (hμ1 : ∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) {r : ℝ} (hr : ∀ y, μ y ≤ r)
    (hn' : C * r ≤ 3 * n) {A : Set Y} (hA : A ∈ s) {x y : Y} (hx : x ∈ A) (hy : y ∈ A) :
    μ y ≤ 2 * μ x := by
  have h1 (k : Fin 3) (y : Y) : |frameDeriv e k (fun y => (μ y)⁻¹) y| ≤ 1 / 6 := by
    have h2 : frameDeriv e k (fun y => (μ y)⁻¹) y = -(frameDeriv e k μ y / μ y ^ 2) := by
      rw [FrameHodge.frameDeriv_comp_fderiv (hμ.mdifferentiableAt (by simp))
        (differentiableAt_inv (hμ0 y).ne'), fderiv_inv]
      simp [div_eq_mul_inv]
    rw [h2, abs_neg, abs_div, abs_of_pos (pow_pos (hμ0 y) 2), div_le_iff₀ (pow_pos (hμ0 y) 2)]
    exact (hμ1 k y).trans_eq (by ring)
  have h2 := (abs_le.1 (hs.abs_sub_le (hμ.inv₀ fun y => (hμ0 y).ne') (by norm_num) h1 hA hx hy)).2
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h3 : C * (1 / 6) / n ≤ (μ x)⁻¹ / 2 := by
    rw [div_le_div_iff₀ hn0 two_pos, ← div_eq_inv_mul, le_div_iff₀ (hμ0 x)]
    have h4 := mul_le_mul_of_nonneg_left (hr x) C.coe_nonneg
    linarith
  have h4 : (2 * μ x)⁻¹ ≤ (μ y)⁻¹ := by
    rw [mul_inv]
    linarith
  exact (inv_le_inv₀ (mul_pos two_pos (hμ0 x)) (hμ0 y)).1 h4

omit [T2Space Y] [FiniteDimensional ℝ F] in
/-- A term on a cell on which it is small in the mean, or on which the function has mean zero. -/
private theorem setIntegral_sq_le (hs : IsCellCover he C n s) {A : Set Y} (hA : A ∈ s)
    {v w z : Lp F 2 (frameVolume e)} {μ f g : Y → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    {r c δ : ℝ} (hδ : 0 ≤ δ) (hμ : ∀ y, 0 < μ y ∧ μ y ≤ r)
    (hμA : ∀ x ∈ A, ∀ y ∈ A, μ y ≤ 2 * μ x) (hz : ∀ᵐ y ∂frameVolume e, ‖z y‖ = μ y * ‖v y‖)
    (hw : ∀ᵐ y ∂frameVolume e, ‖w y‖ ≤ c * ‖v y‖ ∧
      (f y < 1 → ‖w y‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2))
    (h : ((∀ y ∈ A, f y < 1) ∧ ∫ y in A, g y ∂frameVolume e ≤ δ * (frameVolume e).real A) ∨
      ∫ y in A, v y ∂frameVolume e = 0) :
    ∫ y in A, ‖w y‖ ^ 2 ∂frameVolume e ≤ 64 * δ * ∫ y in A, ‖z y‖ ^ 2 ∂frameVolume e +
      (16 * δ * r ^ 2 + 2 * c ^ 2) *
        ∫ y in A, ‖v y - ⨍ x in A, v x ∂frameVolume e‖ ^ 2 ∂frameVolume e := by
  have := isFiniteMeasure_frameVolume he
  have hi (v : Lp F 2 (frameVolume e)) : MemLp v 2 ((frameVolume e).restrict A) :=
    (Lp.memLp v).restrict A
  have hz0 : 0 ≤ ∫ y in A, ‖z y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => sq_nonneg _
  have hd0 : 0 ≤ ∫ y in A, ‖v y - ⨍ x in A, v x ∂frameVolume e‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun y => sq_nonneg _
  obtain ⟨hf, hgA⟩ | h0 := h
  · obtain rfl | ⟨x, hx⟩ := A.eq_empty_or_nonempty
    · simp
    have hAe := ae_restrict_mem (μ := frameVolume e) (hs.measurableSet hA)
    refine (integral_sq_le (hi v) (hi w) (hi z) (hg.integrable_of_hasCompactSupport
      (.of_compactSpace _)).restrict hg0 (hμ x).1.le hδ (ae_restrict_of_ae (hw.mono fun y h => h.1))
      ?_ ?_ (by simpa using hgA) (⨍ x in A, v x ∂frameVolume e)).trans ?_
    · filter_upwards [ae_restrict_of_ae hw, hAe] with y h1 h2
      refine (h1.2 (hf y h2)).trans ?_
      have h3 := pow_le_pow_left₀ (hμ y).1.le (hμA x hx y h2) 2
      have h4 := hg0 y
      rw [mul_pow] at h3
      gcongr
      linarith
    · filter_upwards [ae_restrict_of_ae hz, hAe] with y h1 h2
      rw [h1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hμA y h2 x hx) (norm_nonneg _)
    · have h1 := pow_le_pow_left₀ (hμ x).1.le (hμ x).2 2
      gcongr
  · rw [setAverage_eq, h0, smul_zero] at hd0 ⊢
    simp only [sub_zero] at hd0 ⊢
    have h1 : ∫ y in A, ‖w y‖ ^ 2 ∂frameVolume e ≤
        c ^ 2 * ∫ y in A, ‖v y‖ ^ 2 ∂frameVolume e := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hi w).norm.integrable_sq ((hi v).norm.integrable_sq.const_mul _) ?_
      filter_upwards [ae_restrict_of_ae hw] with y h1
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1.1 2
    have h2 : 0 ≤ 64 * δ * ∫ y in A, ‖z y‖ ^ 2 ∂frameVolume e := by positivity
    have h3 : 0 ≤ 16 * δ * r ^ 2 * ∫ y in A, ‖v y‖ ^ 2 ∂frameVolume e := by positivity
    have h4 : 0 ≤ c ^ 2 * ∫ y in A, ‖v y‖ ^ 2 ∂frameVolume e := by positivity
    linarith

omit [T2Space Y] in
/-- A term is small if it is small in the mean off some cells, on functions with mean zero on these
cells. -/
private theorem norm_sq_le_of_isCellCover (hs : IsCellCover he C n s) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) {a : frameSobolevJets F he}
    (ha : ∀ A ∈ s, ∫ y in A, ‖jetValue he F a y - ⨍ x in A, jetValue he F a x ∂frameVolume e‖ ^ 2
      ∂frameVolume e ≤ C₁ * ∫ y in A, ‖a.1 y‖ ^ 2 ∂frameVolume e) {w z : Lp F 2 (frameVolume e)}
    {μ f g : Y → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) {r c δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : ∀ y, 0 < μ y ∧ μ y ≤ r) (hμA : ∀ A ∈ s, ∀ x ∈ A, ∀ y ∈ A, μ y ≤ 2 * μ x)
    (hz : ∀ᵐ y ∂frameVolume e, ‖z y‖ = μ y * ‖jetValue he F a y‖)
    (hw : ∀ᵐ y ∂frameVolume e, ‖w y‖ ≤ c * ‖jetValue he F a y‖ ∧
      (f y < 1 → ‖w y‖ ^ 2 ≤ μ y ^ 2 * g y * ‖jetValue he F a y‖ ^ 2))
    (h : ∀ A ∈ s, ((∀ y ∈ A, f y < 1) ∧ ∫ y in A, g y ∂frameVolume e ≤
      δ * (frameVolume e).real A) ∨ ∫ y in A, jetValue he F a y ∂frameVolume e = 0) :
    ‖w‖ ^ 2 ≤ C * (64 * δ * ‖z‖ ^ 2 + (16 * δ * r ^ 2 + 2 * c ^ 2) * C₁ * ‖a‖ ^ 2) := by
  set q := 16 * δ * r ^ 2 + 2 * c ^ 2
  have hq : 0 ≤ q := by positivity
  calc ‖w‖ ^ 2 ≤ ∑ A ∈ s, ∫ y in A, ‖w y‖ ^ 2 ∂frameVolume e := (norm_sq_eq w).trans_le
        (integral_le_sum hs (Lp.memLp w).norm.integrable_sq fun y => sq_nonneg _)
    _ ≤ ∑ A ∈ s, (64 * δ * ∫ y in A, ‖z y‖ ^ 2 ∂frameVolume e +
          q * (C₁ * ∫ y in A, ‖a.1 y‖ ^ 2 ∂frameVolume e)) := Finset.sum_le_sum fun A hA =>
        (setIntegral_sq_le hs hA hg hg0 hδ hμ (hμA A hA) hz hw (h A hA)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (ha A hA) hq) _)
    _ = 64 * δ * ∑ A ∈ s, ∫ y in A, ‖z y‖ ^ 2 ∂frameVolume e +
          q * C₁ * ∑ A ∈ s, ∫ y in A, ‖a.1 y‖ ^ 2 ∂frameVolume e := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        simp only [mul_assoc]
    _ ≤ 64 * δ * (C * ‖z‖ ^ 2) + q * C₁ * (C * ‖a‖ ^ 2) := by
        rw [Submodule.coe_norm, norm_sq_eq z, norm_sq_eq a.1]
        exact add_le_add (mul_le_mul_of_nonneg_left (sum_integral_le hs
          (Lp.memLp z).norm.integrable_sq fun y => sq_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_integral_le hs
            (Lp.memLp a.1).norm.integrable_sq fun y => sq_nonneg _) (mul_nonneg hq hC₁))
    _ = _ := by ring

end Cover

private theorem eq_zero_of_le {a d v w x z b c m p q : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hm : 1 ≤ m) (h₁ : a ≤ b * (d + v)) (h₂ : m * v ≤ z)
    (h₃ : d ^ 2 + z ^ 2 / 2 ≤ x ^ 2) (h₄ : w ^ 2 ≤ c * (p * z ^ 2 + q * a ^ 2))
    (h₅ : x ≤ m / 4 * v + w) (h₆ : c * p ≤ 1 / 64) (h₇ : c * q * (4 * b ^ 2) ≤ 1 / 32) : v = 0 := by
  have hmv : 0 ≤ m * v := by positivity
  have h2 : (m * v) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hmv h₂ 2
  have h6 : a ^ 2 ≤ 4 * b ^ 2 * x ^ 2 := by
    have h1 := pow_le_pow_left₀ ha h₁ 2
    have h3 : v ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hv ((le_mul_of_one_le_left hv hm).trans h₂) 2
    have h4 : (d + v) ^ 2 ≤ 4 * x ^ 2 := by linarith [sq_nonneg (d - v), sq_nonneg d]
    rw [mul_pow] at h1
    linarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg b)]
  have h7 : w ^ 2 ≤ (x / 4) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h₆ (sq_nonneg z)
    have h3 := mul_le_mul_of_nonneg_left h6 (mul_nonneg hc hq)
    have h4 := mul_le_mul_of_nonneg_right h₇ (sq_nonneg x)
    linarith [sq_nonneg d]
  have h8 : w ≤ x / 4 := le_of_sq_le_sq h7 (by positivity)
  have h9 : x ^ 2 ≤ (m * v / 3) ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
  have h10 : (m * v) ^ 2 ≤ 0 := by linarith [sq_nonneg d]
  have h11 := pow_eq_zero_iff two_ne_zero |>.1 (h10.antisymm (sq_nonneg _))
  exact (mul_eq_zero.1 h11).resolve_left (by linarith)

omit [T2Space Y] in
/-- A function of class `L²_1` on which the operator is small vanishes if its means vanish on the
cells on which the mass is not there. -/
private theorem jetValue_eq_zero {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {C : ℝ≥0} {n : ℕ}
    {s : Finset (Set Y)} (hs : IsCellCover he C n s) (hn : n ≠ 0) {b C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {a : frameSobolevJets F he} {d z w : Lp F 2 (frameVolume e)}
    (hb : ‖a‖ ≤ b * (‖d‖ + ‖jetValue he F a‖))
    (hP : ∀ A ∈ s, ∫ y in A, ‖jetValue he F a y -
      ⨍ x in A, jetValue he F a x ∂frameVolume e‖ ^ 2 ∂frameVolume e ≤
        C₁ * ∫ y in A, ‖a.1 y‖ ^ 2 ∂frameVolume e) {m r c δ : ℝ} (hm : 1 ≤ m) {μ f g : Y → ℝ}
    (hμ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ) (hμ1 : ∀ y, m ≤ μ y ∧ μ y ≤ r)
    (hμ2 : ∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    (hz : ∀ᵐ y ∂frameVolume e, ‖z y‖ = μ y * ‖jetValue he F a y‖)
    (hw : ∀ᵐ y ∂frameVolume e, ‖w y‖ ≤ c * ‖jetValue he F a y‖ ∧
      (f y < 1 → ‖w y‖ ^ 2 ≤ μ y ^ 2 * g y * ‖jetValue he F a y‖ ^ 2)) (hδ : 0 ≤ δ)
    (h : ∀ A ∈ s, ((∀ y ∈ A, f y < 1) ∧ ∫ y in A, g y ∂frameVolume e ≤
      δ * (frameVolume e).real A) ∨ ∫ y in A, jetValue he F a y ∂frameVolume e = 0)
    (hn' : C * r ≤ 3 * n) (h₁ : C * (64 * δ) ≤ 1 / 64)
    (h₂ : C * ((16 * δ * r ^ 2 + 2 * c ^ 2) * C₁) * (4 * b ^ 2) ≤ 1 / 32)
    (h₃ : ‖d‖ ^ 2 + ‖z‖ ^ 2 / 2 ≤ ‖d + z‖ ^ 2) (h₄ : ‖d + (z + w)‖ ≤ m / 4 * ‖jetValue he F a‖) :
    jetValue he F a = 0 := by
  have hμ0 (y : Y) : 0 < μ y := one_pos.trans_le (hm.trans (hμ1 y).1)
  have h5 := norm_sq_le_of_isCellCover hs hC₁ hP hg hg0 hδ (fun y => ⟨hμ0 y, (hμ1 y).2⟩)
    (fun A hA x hx y hy => le_two_mul hs hn hμ hμ0 hμ2 (fun y => (hμ1 y).2) hn' hA hx hy) hz hw h
  have h6 : m * ‖jetValue he F a‖ ≤ ‖z‖ := by
    have h7 : ‖jetValue he F a‖ ≤ m⁻¹ * ‖z‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul (hz.mono fun y h7 => ?_)
      rw [h7, ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [← div_eq_inv_mul, one_le_div (zero_lt_one.trans_le hm)]
      exact (hμ1 y).1
    rwa [← div_eq_inv_mul, le_div_iff₀' (zero_lt_one.trans_le hm)] at h7
  have h7 : ‖d + z‖ ≤ m / 4 * ‖jetValue he F a‖ + ‖w‖ := by
    have h8 := norm_sub_le (d + (z + w)) w
    rw [← add_assoc, add_sub_cancel_right, add_assoc] at h8
    linarith
  have h8 : 0 ≤ (16 * δ * r ^ 2 + 2 * c ^ 2) * C₁ := by positivity
  exact norm_eq_zero.1 (eq_zero_of_le (norm_nonneg a) (norm_nonneg _) (norm_nonneg (d + z))
    C.coe_nonneg h8 hm hb h6 h₃ h5 h7 h₁ h₂)

/-- **The number of small eigenvalues** of an operator with a mass is at most the number of the
conditions on the cells on which the mass is not there. -/
private theorem eigenCount_le (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {C : ℝ≥0} {n : ℕ}
    {s t : Finset (Set Y)} (hs : IsCellCover he C n s) (hn : n ≠ 0) {b C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hb : ∀ a : frameSobolevJets F he,
      ‖a‖ ≤ b * (‖diracL he σ _ isFrameChange_one a‖ + ‖jetValue he F a‖))
    (hP : ∀ a : frameSobolevJets F he, ∀ A ∈ s, ∫ y in A, ‖jetValue he F a y -
      ⨍ x in A, jetValue he F a x ∂frameVolume e‖ ^ 2 ∂frameVolume e ≤
        C₁ * ∫ y in A, ‖a.1 y‖ ^ 2 ∂frameVolume e) {m r c δ : ℝ} (hm : 1 ≤ m) {μ f g : Y → ℝ}
    (hμ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ) (hμ1 : ∀ y, m ≤ μ y ∧ μ y ≤ r)
    (hμ2 : ∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y)
    {S : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} (hS : S ∈ symmOps _)
    (hSw : ∀ v, ∀ᵐ y ∂frameVolume e, ‖(S v : Y → F) y - μ y • B (v y)‖ ≤ c * ‖v y‖ ∧
      (f y < 1 → ‖(S v : Y → F) y - μ y • B (v y)‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2))
    (hδ : 0 ≤ δ) (ht : ∀ A ∈ s, A ∉ t → (∀ y ∈ A, f y < 1) ∧
      ∫ y in A, g y ∂frameVolume e ≤ δ * (frameVolume e).real A) (hn' : C * r ≤ 3 * n)
    (h₁ : C * (64 * δ) ≤ 1 / 64)
    (h₂ : C * ((16 * δ * r ^ 2 + 2 * c ^ 2) * C₁) * (4 * b ^ 2) ≤ 1 / 32) :
    eigenCount (toPMap (jetValue he F) (perturbed (jetValue he F)
      (diracL he σ _ isFrameChange_one) S)) (Icc (-(m / 4)) (m / 4)) ≤ t.card * finrank ℝ F := by
  have := secondCountableTopology_of_compact he
  have := isFiniteMeasure_frameVolume he
  have := completeSpace_frameSobolevJets (V := F) he
  have hT := coeFn_fieldOp (frameVolume e) ⟨fun y => μ y • B, hμ.continuous.smul continuous_const⟩
  generalize fieldOp (frameVolume e) ⟨fun y => μ y • B, _⟩ = T at hT
  refine (eigenCount_le_finrank (compactResolvent_perturbed
    (compactResolvent_diracL hσ he isFrameChange_one) hS)
        (div_nonneg (zero_le_one.trans hm) (by norm_num)) (setIntegrals he F t)
      fun a h1 h2 => ?_).trans_eq (by rw [finrank_pi_fintype]; simp)
  refine jetValue_eq_zero hs hn hC₁ (hb a) (hP a) (z := T (jetValue he F a))
    (w := S (jetValue he F a) - T (jetValue he F a)) (f := f) hm hμ hμ1 hμ2 hg hg0 ?_ ?_ hδ
      (fun A hA => ?_) hn' h₁ h₂ (norm_sq_add_le hσ hB hB' hB1 he hμ hμ2 hT a)
        (by rwa [add_sub_cancel])
  · filter_upwards [hT (jetValue he F a)] with y h3
    simp only [h3, ContinuousMap.coe_mk, _root_.smul_apply, norm_smul, hB1, Real.norm_eq_abs]
    rw [abs_of_nonneg ((zero_le_one.trans hm).trans (hμ1 y).1)]
  · filter_upwards [hSw (jetValue he F a), hT (jetValue he F a), Lp.coeFn_sub (S (jetValue he F a))
      (T (jetValue he F a))] with y h4 h5 h6
    rw [h6, Pi.sub_apply, h5]
    exact h4
  · by_cases hAt : A ∈ t
    · exact .inr (congrFun h1 ⟨A, hAt⟩)
    · exact .inl (ht A hA hAt)

private theorem exists_constants (C C₂ : ℝ≥0) (K b : ℝ) :
    ∃ δ N : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ C * (64 * δ) ≤ 1 / 64 ∧ 1 ≤ N ∧ C ≤ N ∧ 2 * (C * K) ≤ N ∧
      ∀ r > 0, ∀ n, N * r ≤ n →
        C * ((16 * δ * r ^ 2 + 2 * (K * r) ^ 2) * (C₂ / n) ^ 2) * (4 * b ^ 2) ≤ 1 / 32 := by
  set δ : ℝ := (4096 * (C + 1))⁻¹
  have hC := C.coe_nonneg
  have hδ : δ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set q := C * (16 * 1 + 2 * K ^ 2) * C₂ ^ 2 * (4 * b ^ 2)
  have hq : 0 ≤ q := by positivity
  set N := 1 + C + |2 * (C * K)| + 32 * q
  have hN := abs_nonneg (2 * (C * K))
  refine ⟨δ, N, by positivity, hδ, ?_, by linarith, by linarith,
    by linarith [le_abs_self (2 * (C * K))], fun r hr n hn => ?_⟩
  · rw [← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    linarith
  have hN0 : 1 ≤ N := by linarith
  have hn0 : 0 < n := (by positivity : 0 < N * r).trans_le hn
  have hx0 : 0 ≤ r / n := by positivity
  have hx : N * (r / n) ≤ 1 := by rwa [← mul_div_assoc, div_le_one hn0]
  calc C * ((16 * δ * r ^ 2 + 2 * (K * r) ^ 2) * (C₂ / n) ^ 2) * (4 * b ^ 2) =
        C * (16 * δ + 2 * K ^ 2) * C₂ ^ 2 * (4 * b ^ 2) * (r / n) ^ 2 := by ring
    _ ≤ C * (16 * 1 + 2 * K ^ 2) * C₂ ^ 2 * (4 * b ^ 2) * (r / n) ^ 2 := by gcongr; linarith
    _ ≤ 1 / 32 := by nlinarith

/-- **Few small eigenvalues** of an operator which has a mass off small sets. -/
theorem exists_eigenCount_le_integral (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) (C : ℝ≥0) (K : ℝ) :
    ∃ C' : ℝ, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ n ≠ 0, ∃ s, IsCellCover he C n s) → (∀ y i j k, |structureFunction he i j k y| ≤ K) →
      ∀ m ≥ C', ∀ r, ∀ μ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ → (∀ y, m ≤ μ y ∧ μ y ≤ r) →
        (∀ k y, |frameDeriv e k μ y| ≤ μ y ^ 2 / 6) → ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
          (∀ y, 0 ≤ f y) → (∀ k y, |frameDeriv e k f y| ≤ K * r) → ∀ g : Y → ℝ, Continuous g →
            (∀ y, 0 ≤ g y) → ∀ S ∈ symmOps (Lp F 2 (frameVolume e)),
              (∀ v, ∀ᵐ y ∂frameVolume e, ‖(S v : Y → F) y - μ y • B (v y)‖ ≤ K * r * ‖v y‖ ∧
                (f y < 1 →
                  ‖(S v : Y → F) y - μ y • B (v y)‖ ^ 2 ≤ μ y ^ 2 * g y * ‖v y‖ ^ 2)) →
              (eigenCount (toPMap (SeibergWitten.jetValue he F) (perturbed
                (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) S))
                  (Icc (-(m / 4)) (m / 4)) : ℝ) ≤
                    C' * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e) := by
  by_contra hG
  obtain ⟨b, hb⟩ := exists_norm_jet_le (Y := Y) hσ K
  obtain ⟨C₂, hC₂⟩ := exists_setIntegral_sub_sq_le (Y := Y) F C
  obtain ⟨δ, N, hδ, hδ1, h₁, hN, hNC, hNK, h₂⟩ := exists_constants C C₂ K b
  refine hG ?_
  refine ⟨max 1 (C ^ 2 * (2 * N) ^ 3 / δ * finrank ℝ F), fun {e} he hc hK m hm r μ hμ hμ1 hμ2 f hf
    hf0 hf1 g hg hg0 S hS hSw => ?_⟩
  obtain h0 | ⟨⟨x⟩⟩ := isEmpty_or_nonempty Y
  · have : Subsingleton (Lp F 2 (frameVolume e)) :=
      ⟨fun v w => Lp.ext (ae_of_all _ fun y => isEmptyElim y)⟩
    simp [eigenCount, finrank_zero_of_subsingleton, Measure.eq_zero_of_isEmpty]
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have hr : 1 ≤ r := hm1.trans ((hμ1 x).1.trans (hμ1 x).2)
  have hNr : 1 ≤ N * r := one_le_mul_of_one_le_of_one_le hN hr
  have hn : N * r ≤ ⌈N * r⌉₊ := Nat.le_ceil _
  have hn1 : (⌈N * r⌉₊ : ℝ) ≤ 2 * N * r := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hNr)]
  generalize ⌈N * r⌉₊ = n at hn hn1
  have hn0 : (0 : ℝ) < n := (zero_lt_one.trans_le hNr).trans_le hn
  obtain ⟨s, hs⟩ := hc n (Nat.cast_ne_zero.1 hn0.ne')
  classical
  set t := {A ∈ s | ¬((∀ y ∈ A, f y < 1) ∧
    ∫ y in A, g y ∂frameVolume e ≤ δ * (frameVolume e).real A)}
  have h1 := eigenCount_le hσ hB hB' hB1 hs (Nat.cast_ne_zero.1 hn0.ne') (sq_nonneg _) (hb he hK)
    (hC₂ hs) hm1 hμ hμ1 hμ2 hg hg0 hS hSw hδ.le (t := t)
      (fun A hA hAt => not_not.1 fun h => hAt (Finset.mem_filter.2 ⟨hA, h⟩))
        (by nlinarith [C.coe_nonneg]) h₁ (h₂ r (zero_lt_one.trans_le hr) n hn)
  have h2 := card_le hs (t := t) (Finset.filter_subset _ s) hf.continuous hg hf0 hg0 hδ hδ1
    fun A hA => ?_
  · have hI : 0 ≤ ∫ y, (f y + g y) ∂frameVolume e :=
      integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y)
    calc (eigenCount (toPMap (jetValue he F) (perturbed (jetValue he F)
          (diracL he σ _ isFrameChange_one) S)) (Icc (-(m / 4)) (m / 4)) : ℝ) ≤
          t.card * finrank ℝ F := mod_cast h1
      _ ≤ C ^ 2 * (2 * N * r) ^ 3 / δ * (∫ y, (f y + g y) ∂frameVolume e) * finrank ℝ F :=
          mul_le_mul_of_nonneg_right (h2.trans (by gcongr)) (Nat.cast_nonneg _)
      _ = C ^ 2 * (2 * N) ^ 3 / δ * finrank ℝ F * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨hA, h3⟩ := Finset.mem_filter.1 hA
    by_cases h4 : ∀ y ∈ A, f y < 1
    · exact .inr (not_le.1 fun h => h3 ⟨h4, h⟩).le
    · push Not at h4
      obtain ⟨y, hy, h5⟩ := h4
      refine .inl fun z hz => ?_
      have h6 := (abs_le.1 (hs.abs_sub_le hf ((abs_nonneg _).trans (hf1 0 x)) hf1 hA hy hz)).2
      have h7 : C * (K * r) / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hn0]
        nlinarith
      linarith

end SeibergWitten.FlowAsymptotics
