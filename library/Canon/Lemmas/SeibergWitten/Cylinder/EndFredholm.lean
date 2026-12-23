/-
The linearised monopole operator on a manifold with a cylindrical end is semi-Fredholm.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndEstimate
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich

/-!
# The operator on a manifold with a cylindrical end is semi-Fredholm

Let the continuous configuration `c` tend along a cylindrical end to a constant spinor `s ≠ 0`
with zero gauge field.  Then far out the linearised operator is bounded below in `L²_1`, on the
rest it satisfies the elliptic estimate, and cut-offs commute with it up to a term which only
sees a compact piece, where the value depends compactly on the jet by Rellich.  So the kernel in
`L²_1` is finite dimensional and the range in `L²` is closed.

## Main results

* `SeibergWitten.Cylinder.memLp_top_linearizationField`: the part of order zero is bounded.
* `SeibergWitten.Cylinder.exists_norm_le_end`: the operator is bounded below far out.
* `SeibergWitten.Cylinder.isCompactOperator_tripleIncl_jetSmul`: Rellich on a compact piece.
* `SeibergWitten.Cylinder.exists_norm_le_boundedLinearization`: the global estimate.
* `SeibergWitten.Cylinder.semiFredholm_boundedLinearization`: finite kernel and closed range.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {τ : M → ℝ} {c : M → C₇} {s : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- Far out the part of order zero is close to that of the constant solution. -/
theorem exists_norm_linearizationField_sub_le
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ τ x → ‖linearizationField he u c x -
      linearizationField he u (fun _ => ((s : ℍ[ℝ]), 0)) x‖ ≤ ε := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_potentialAt_le
  have hev : ∀ᶠ x in comap τ atTop, ‖c x - ((s : ℍ[ℝ]), 0)‖ < ε / (K + 1) := by
    have ht : Tendsto (fun x => ‖c x - ((s : ℍ[ℝ]), 0)‖) (comap τ atTop) (𝓝 0) := by
      simpa using (hlim.sub_const ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ))).norm
    exact ht.eventually (gt_mem_nhds (by positivity))
  rw [eventually_comap, eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  have h1 := (hR (τ x) ((le_max_left R 1).trans hx) x rfl).le
  rw [le_div_iff₀ (by positivity)] at h1
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  simp only [linearizationField, add_sub_add_left_eq_sub, ← map_sub]
  exact (hK _ (norm_direction_le_one he u x) _ v).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [norm_nonneg (c x - ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)))]) (norm_nonneg v))

/-- The part of order zero of an asymptotically constant configuration is essentially bounded. -/
theorem memLp_top_linearizationField (h : IsCylindricalEnd he u τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hc : Continuous c) (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    MemLp (linearizationField he u c) ∞ (frameVolume e) := by
  have hF := continuous_linearizationField (he := he) hu hc
  obtain ⟨R, hR0, hR⟩ := exists_norm_linearizationField_sub_le (he := he) (u := u) hlim zero_lt_one
  obtain ⟨N, hN⟩ := h.exists_bound_structureFunction
  obtain ⟨B, hB⟩ := ((h.isCompact_le R).image
    ((continuous_norm (E := V₈ →L[ℝ] TripleSpace)).comp hF)).bddAbove
  have hm : AEStronglyMeasurable (linearizationField he u c) (frameVolume e) :=
    hF.aestronglyMeasurable
  refine memLp_top_of_bound (f := linearizationField he u c) hm (max B (parallelBound s N + 1))
    (ae_of_all _ fun x => ?_)
  rcases le_or_gt (τ x) R with hx | hx
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · exact ((norm_le_norm_add_norm_sub' _
      (linearizationField he u (fun _ => ((s : ℍ[ℝ]), 0)) x)).trans (add_le_add
        (norm_linearizationField_le_of_parallel
          (h.isRotatedFlatRegion.isParallelRegion.isParallelAt x (hR0.trans hx)) s
          (hN x (hR0.trans hx))) (hR x hx.le))).trans (le_max_right _ _)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The part of order zero at a constant spinor is continuous on a region of parallel
direction. -/
theorem continuousOn_linearizationField_parallel {U : Set M} (hU : IsParallelRegion he u U)
    (s : ℝ) : ContinuousOn (linearizationField he u fun _ => ((s : ℍ[ℝ]), 0)) U := by
  have hW : Continuous fun x i => spinVector he i x := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hL : ∀ a b d, Continuous fun x => frameLeviCivitaCoeff he a b d x := fun a b d => by
      simp only [frameLeviCivitaCoeff]
      have hs : ∀ a b d, Continuous (structureFunction he a b d) := fun a b d =>
        (contMDiff_structureFunction he a b d).continuous
      fun_prop
    fin_cases j <;> exact hL _ _ _
  refine continuousOn_clm_apply.2 fun v => ?_
  refine ((continuous_parallelSymbol s).comp_continuousOn
    ((hU.contMDiffOn_direction.continuousOn.prodMk hW.continuousOn).prodMk
      (continuousOn_const (c := v)))).congr fun x hx => ?_
  exact linearizationField_parallel (hU.isParallelAt x hx) s v

/-- Multiplication by a function, on Euclidean triples. -/
def scalarField (θ : M → ℝ) (x : M) : TripleSpace →L[ℝ] TripleSpace :=
  ContinuousLinearMap.lsmul ℝ ℝ (θ x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BorelSpace M] [BoundarylessManifold I M] in
/-- A bounded function gives a bounded field. -/
theorem memLp_scalarField [OpensMeasurableSpace M] {μ : Measure M} {θ : M → ℝ}
    (hθ : IsBoundedCutoff e θ) : MemLp (scalarField θ) ∞ μ := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  refine memLp_top_of_bound ((ContinuousLinearMap.lsmul ℝ ℝ (E := TripleSpace)).continuous.comp
    hθ.contMDiff.continuous).aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans (hC x).1) fun v => ?_
  show ‖θ x • v‖ ≤ C * ‖v‖
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x).1 (norm_nonneg _)

variable [T2Space M]

/-- **Cut-offs commute up to a compact piece**: if `θ'` is one where the differential of `θ` does
not vanish, the commutator with `θ` is bounded by the value of the jet cut off by `θ'`. -/
private theorem exists_bound_commutator (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ) (hθ' : IsBoundedCutoff e θ')
    (h : ∀ x i, frameDeriv e i θ x ≠ 0 → θ' x = 1) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ J, ‖boundedLinearization he u c hc (jetSmul he hθ J) -
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (boundedLinearization he u c hc J)‖ ≤ b * ‖tripleIncl he (jetSmul he hθ' J)‖ := by
  obtain ⟨C, hC⟩ := hθ.exists_bound
  set Q : Fin 3 → TripleSpace →L[ℝ] TripleSpace := fun i =>
    principalCLM ∘L ContinuousLinearMap.inr ℝ V₈ (Fin 3 → V₈) ∘L
      ContinuousLinearMap.single ℝ (fun _ => V₈) i ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  refine ⟨|C| * ∑ i, ‖Q i‖, by positivity, fun J => ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (boundedLinearization he u c hc (jetSmul he hθ J))
      (fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (boundedLinearization he u c hc J)),
    coeFn_boundedLinearization_jetSmul hc hθ J,
    coeFn_fieldMulL (memLp_scalarField (μ := frameVolume e) hθ) (boundedLinearization he u c hc J),
    coeFn_tripleIncl he (jetSmul he hθ' J), coeFn_jetSmul he hθ' J] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5]
  have hsc : scalarField θ x (boundedLinearization he u c hc J x) =
      θ x • boundedLinearization he u c hc J x := rfl
  rw [hsc, add_sub_cancel_left]
  set v := (J.1 x).1
  have hsum : principalCLM ((0 : V₈), fun i => frameDeriv e i θ x • v) =
      ∑ i, frameDeriv e i θ x • Q i (tripleEquiv v) := by
    have h0 : ((0 : V₈), fun i => frameDeriv e i θ x • v) =
        ∑ i, frameDeriv e i θ x • ((0 : V₈), Pi.single i v) := by
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [h0, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    simp [Q]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  by_cases h0 : frameDeriv e i θ x = 0
  · rw [h0, abs_zero, zero_mul]
    positivity
  · simp only [h x i h0, one_smul]
    rw [mul_assoc]
    exact mul_le_mul (((hC x).2 i).trans (le_abs_self C)) ((Q i).le_opNorm _) (norm_nonneg _)
      (abs_nonneg C)

variable [SigmaCompactSpace M]

/-- A bounded sequence of jets has, cut off by a function with compact support, a subsequence
with convergent values. -/
private theorem exists_subseq_tendsto_jetValue {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) {J : ℕ → ↥(frameSobolevJets V₈ he)} (hJ1 : ∀ n, ‖J n‖ < 1) :
    ∃ (φ : ℕ → ℕ) (G : Lp V₈ 2 (frameVolume e)), StrictMono φ ∧
      Tendsto (fun n => jetValue he V₈ (jetSmul he hθ (J (φ n)))) atTop (𝓝 G) := by
  set S := jetSmul (V := V₈) he hθ
  set A : ℝ≥0 := ‖S‖₊
  set f : ℕ → M → V₈ := fun n => (tsupport θ).indicator fun x => ((S (J n)).1 x).1
  set g : ℕ → Fin 3 → M → V₈ := fun n i x => ((S (J n)).1 x).2 i
  have hfeq : ∀ n, f n =ᵐ[frameVolume e] fun x => ((S (J n)).1 x).1 := fun n => by
    filter_upwards [coeFn_jetSmul he hθ (J n)] with x hx
    by_cases h : x ∈ tsupport θ
    · simp only [f, indicator_of_mem h]
    · simp [f, indicator_of_notMem h, S, hx, image_eq_zero_of_notMem_tsupport h]
  have hle : ∀ {q : M → V₈} (n : ℕ),
      (∀ᵐ x ∂frameVolume e, ‖q x‖ ≤ ‖((S (J n)).1 : M → V₈ × (Fin 3 → V₈)) x‖) →
      eLpNorm q 2 (frameVolume e) ≤ A := fun {q} n h => by
    refine (eLpNorm_mono_ae h).trans ?_
    rw [← Lp.enorm_def, ← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    show ‖S (J n)‖ ≤ _
    exact ((S.le_opNorm _).trans (mul_le_of_le_one_right (by positivity) (hJ1 n).le)).trans_eq rfl
  have hm : ∀ n, MemLp (fun x => ((S (J n)).1 x).1) 2 (frameVolume e) := fun n =>
    (ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp _)
  obtain ⟨φ, F, hφ, hF, hlim⟩ :=
    SobolevEmbedding.exists_subseq_tendsto_eLpNorm_of_compact he hθc.isCompact (f := f) (g := g)
      (fun n => (hm n).ae_eq (hfeq n).symm)
      (fun n i => ((ContinuousLinearMap.proj i : (Fin 3 → V₈) →L[ℝ] V₈).comp
        (ContinuousLinearMap.snd ℝ V₈ (Fin 3 → V₈))).comp_memLp' (Lp.memLp _))
      (fun n i => ((S (J n)).2 i).congr (hfeq n).symm (ae_eq_refl _))
      (fun n x hx => indicator_of_notMem hx _) (A := A + 3 * A) fun n => by
        rw [ENNReal.coe_add, ENNReal.coe_mul]
        refine add_le_add (hle n ?_) ((Finset.sum_le_sum fun i _ => hle n ?_).trans (le_of_eq ?_))
        · filter_upwards [hfeq n] with x hx
          rw [hx]
          exact norm_fst_le _
        · exact ae_of_all _ fun x => (norm_le_pi_norm _ i).trans (norm_snd_le _)
        · simp
  refine ⟨φ, hF.toLp F, hφ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [coeFn_jetValue he (S (J (φ n))), hF.coeFn_toLp, hfeq (φ n)] with x hx hx' hx''
  rw [Pi.sub_apply, Pi.sub_apply, hx, hx', hx'']

/-- **Rellich on a compact piece**: the value of a jet cut off by a function with compact support
depends compactly on the jet. -/
theorem isCompactOperator_tripleIncl_jetSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) :
    IsCompactOperator (tripleIncl he ∘L jetSmul he hθ) := by
  suffices h : IsCompactOperator (jetValue he V₈ ∘L jetSmul he hθ) by
    exact h.clm_comp ((tripleEquiv : V₈ →L[ℝ] TripleSpace).compLpL 2 (frameVolume e))
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (jetValue he V₈ ∘L jetSmul he hθ).toLinearMap (zero_lt_one (α := ℝ))).2
    (isCompact_iff_isSeqCompact.2 ?_)
  intro y hy
  have hnear : ∀ n : ℕ, ∃ J, ‖J‖ < 1 ∧
      dist (y n) (jetValue he V₈ (jetSmul he hθ J)) < 1 / (n + 1) := fun n => by
    obtain ⟨w, ⟨J, hJ, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
    exact ⟨J, mem_ball_zero_iff.1 hJ, hw⟩
  choose J hJ1 hJy using hnear
  obtain ⟨φ, G, hφ, hconv⟩ := exists_subseq_tendsto_jetValue hθ hθc hJ1
  refine ⟨G, mem_closure_of_tendsto hconv (Eventually.of_forall fun n => ?_), φ, hφ, ?_⟩
  · exact mem_image_of_mem _ (mem_ball_zero_iff.2 (hJ1 (φ n)))
  · refine (tendsto_iff_of_dist ?_).2 hconv
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hJy (φ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

omit [T2Space M] [SigmaCompactSpace M] in
set_option maxSynthPendingDepth 3 in
/-- A configuration which is the constant spinor on the end and `c` elsewhere has bounded part
of order zero if `c` has. -/
private theorem memLp_linearizationField_piecewise (h : IsCylindricalEnd he u τ)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e)) (s : ℝ) :
    MemLp (linearizationField he u fun x => if 0 < τ x then ((s : ℍ[ℝ]), 0) else c x) ∞
      (frameVolume e) := by
  classical
  obtain ⟨N, hN⟩ := h.exists_bound_structureFunction
  have hU := h.isRotatedFlatRegion.isParallelRegion
  set F₀ := linearizationField he u fun _ => ((s : ℍ[ℝ]), 0)
  have heq : (linearizationField he u fun x => if 0 < τ x then ((s : ℍ[ℝ]), 0) else c x) =
      ({x | 0 < τ x} : Set M).piecewise F₀ (linearizationField he u c) := funext fun x => by
    by_cases hx : 0 < τ x <;> simp [linearizationField, F₀, hx]
  rw [heq]
  have hm : AEStronglyMeasurable F₀ ((frameVolume e).restrict {x | 0 < τ x}) :=
    (continuousOn_linearizationField_parallel hU s).aestronglyMeasurable hU.isOpen.measurableSet
  refine MemLp.piecewise (f := F₀) (g := linearizationField he u c) hU.isOpen.measurableSet ?_
    (hc.restrict _)
  refine memLp_top_of_bound (f := F₀) hm (parallelBound s N) ?_
  filter_upwards [ae_restrict_mem hU.isOpen.measurableSet] with x hx
  exact norm_linearizationField_le_of_parallel (hU.isParallelAt x hx) s (hN x hx)

/-- **Far out the operator is bounded below in `L²_1`.** -/
theorem exists_norm_le_end (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ J ∈ supportedJets he {x | R ≤ τ x},
      ‖J‖ ≤ C * ‖boundedLinearization he u c hc J‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_constant h hs
  set ε : ℝ := 1 / (2 * (C + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨R, hR0, hR⟩ := exists_norm_linearizationField_sub_le (he := he) (u := u) hlim hε
  refine ⟨R, 2 * C, hR0, by positivity, fun J hJ => ?_⟩
  have hc₁ := memLp_linearizationField_piecewise h hc s
  set c₁ : M → C₇ := fun x => if 0 < τ x then ((s : ℍ[ℝ]), 0) else c x
  set T := boundedLinearization he u c hc
  set T₁ := boundedLinearization he u c₁ hc₁
  have h1 : ‖T₁ J - T J‖ ≤ ε * ‖J‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (T₁ J) (T J), coeFn_boundedLinearization_eq hc J,
      coeFn_boundedLinearization_eq hc₁ J,
      show ∀ᵐ x ∂frameVolume e, x ∉ {x | R ≤ τ x} → J.1 x = 0 from hJ] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases hx : R ≤ τ x
    · have he₁ : linearizationField he u c₁ x =
          linearizationField he u (fun _ => ((s : ℍ[ℝ]), 0)) x := by
        simp [linearizationField, c₁, hR0.trans_le hx]
      rw [add_sub_add_left_eq_sub, ← norm_sub_rev, he₁]
      exact ((linearizationField he u c x -
          linearizationField he u (fun _ => ((s : ℍ[ℝ]), 0)) x).le_opNorm _).trans
        (mul_le_mul (hR x hx) (norm_fst_le _) (norm_nonneg _) hε.le)
    · simp [h4 hx]
  have h2 := hC c₁ hc₁ (fun x hx => if_pos hx) R hR0 J hJ
  have h3 : C * ε ≤ 1 / 2 := by
    simp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h4 : ‖T₁ J‖ ≤ ‖T J‖ + ε * ‖J‖ := by linarith [norm_le_norm_add_norm_sub' (T₁ J) (T J)]
  nlinarith [mul_le_mul_of_nonneg_left h4 hC0, mul_le_mul_of_nonneg_right h3 (norm_nonneg J)]

omit [SigmaCompactSpace M] in
/-- Complementary cut-offs of a jet add up to it. -/
private theorem jetSmul_add_jetSmul {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθ' : IsBoundedCutoff e θ') (h : ∀ x, θ x + θ' x = 1) (J : ↥(frameSobolevJets V₈ he)) :
    jetSmul he hθ J + jetSmul he hθ' J = J := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add]
  filter_upwards [coeFn_jetSmul he hθ J, coeFn_jetSmul he hθ' J,
    Lp.coeFn_add (jetSmul he hθ J).1 (jetSmul he hθ' J).1] with x h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]
  have hd : ∀ i, frameDeriv e i θ x + frameDeriv e i θ' x = 0 := fun i => by
    rw [← frameDeriv_fun_add e i (hθ.contMDiff.mdifferentiableAt (by simp))
      (hθ'.contMDiff.mdifferentiableAt (by simp)), funext h]
    exact frameDeriv_fun_const e i (1 : ℝ) x
  refine Prod.ext ?_ (funext fun i => ?_)
  · show θ x • (J.1 x).1 + θ' x • (J.1 x).1 = _
    rw [← add_smul, h, one_smul]
  · show θ x • (J.1 x).2 i + frameDeriv e i θ x • (J.1 x).1 +
      (θ' x • (J.1 x).2 i + frameDeriv e i θ' x • (J.1 x).1) = _
    rw [add_add_add_comm, ← add_smul, ← add_smul, h, hd, one_smul, zero_smul, add_zero]

omit [SigmaCompactSpace M] in
/-- A jet cut off by a function vanishing near the complement of a set vanishes outside it. -/
private theorem jetSmul_mem_supportedJets {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) {S : Set M}
    (h : ∀ x ∉ S, θ =ᶠ[𝓝 x] fun _ => 0) (J : ↥(frameSobolevJets V₈ he)) :
    jetSmul he hθ J ∈ supportedJets he S := by
  filter_upwards [coeFn_jetSmul he hθ J] with x hx hxS
  have hd : ∀ i, frameDeriv e i θ x = 0 := fun i => by
    unfold frameDeriv
    rw [(h x hxS).mfderiv_eq, mfderiv_const]
    rfl
  rw [hx]
  simp [(h x hxS).self_of_nhds, hd]
  rfl

omit [SigmaCompactSpace M] in
/-- Nested cut-offs compare the values. -/
private theorem norm_tripleIncl_jetSmul_le {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθ' : IsBoundedCutoff e θ') (h : ∀ x, |θ x| ≤ |θ' x|) (J : ↥(frameSobolevJets V₈ he)) :
    ‖tripleIncl he (jetSmul he hθ J)‖ ≤ ‖tripleIncl he (jetSmul he hθ' J)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_tripleIncl he (jetSmul he hθ J), coeFn_jetSmul he hθ J,
    coeFn_tripleIncl he (jetSmul he hθ' J), coeFn_jetSmul he hθ' J] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp only [map_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

omit [SigmaCompactSpace M] in
/-- The estimate of the compact piece, by the operator and the value on a larger one. -/
private theorem norm_jetSmul_le {hc : MemLp (linearizationField he u c) ∞ (frameVolume e)}
    {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ) (hθ' : IsBoundedCutoff e θ')
    (habs : ∀ x, |θ x| ≤ |θ' x|) {b C₁ : ℝ}
    (hcomm : ∀ J, ‖boundedLinearization he u c hc (jetSmul he hθ J) -
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (boundedLinearization he u c hc J)‖ ≤ b * ‖tripleIncl he (jetSmul he hθ' J)‖)
    (hb : 0 ≤ b) (hC₁ : 0 ≤ C₁)
    (hpiece : ∀ J : ↥(frameSobolevJets V₈ he), ‖jetSmul he hθ J‖ ≤ C₁ *
      (‖boundedLinearization he u c hc (jetSmul he hθ J)‖ + ‖tripleIncl he (jetSmul he hθ J)‖))
    (J : ↥(frameSobolevJets V₈ he)) :
    ‖jetSmul he hθ J‖ ≤ C₁ * (‖fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)‖ +
      b + 1) * (‖boundedLinearization he u c hc J‖ + ‖(tripleIncl he ∘L jetSmul he hθ') J‖) := by
  set T := boundedLinearization he u c hc
  set Z := fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
  have h1 : ‖T (jetSmul he hθ J)‖ ≤ ‖Z‖ * ‖T J‖ + b * ‖tripleIncl he (jetSmul he hθ' J)‖ :=
    (norm_le_norm_add_norm_sub' _ (Z (T J))).trans (add_le_add (Z.le_opNorm _) (hcomm J))
  refine (hpiece J).trans ?_
  rw [mul_assoc C₁, ContinuousLinearMap.comp_apply]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  have hZ : 0 ≤ ‖Z‖ := by positivity
  nlinarith [norm_tripleIncl_jetSmul_le hθ hθ' habs J, norm_nonneg (T J),
    norm_nonneg (tripleIncl he (jetSmul he hθ' J)),
    mul_nonneg hZ (norm_nonneg (tripleIncl he (jetSmul he hθ' J))),
    mul_nonneg hb (norm_nonneg (T J))]

omit [SigmaCompactSpace M] in
/-- The estimate of the end, by the operator and the value on a compact piece. -/
private theorem norm_jetSmul_le_end {hc : MemLp (linearizationField he u c) ∞ (frameVolume e)}
    {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ) (hθ' : IsBoundedCutoff e θ') {b C : ℝ} (hC : 0 ≤ C)
    (hcomm : ∀ J, ‖boundedLinearization he u c hc (jetSmul he hθ J) -
      fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
        (boundedLinearization he u c hc J)‖ ≤ b * ‖tripleIncl he (jetSmul he hθ' J)‖)
    (hend : ∀ J : ↥(frameSobolevJets V₈ he),
      ‖jetSmul he hθ J‖ ≤ C * ‖boundedLinearization he u c hc (jetSmul he hθ J)‖)
    (J : ↥(frameSobolevJets V₈ he)) :
    ‖jetSmul he hθ J‖ ≤ C * (‖fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)‖ *
      ‖boundedLinearization he u c hc J‖ + b * ‖(tripleIncl he ∘L jetSmul he hθ') J‖) := by
  set T := boundedLinearization he u c hc
  set Z := fieldMulL (frameVolume e) (scalarField θ) (memLp_scalarField hθ)
  exact (hend J).trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_add_norm_sub' _ (Z (T J))).trans (add_le_add (Z.le_opNorm _) (hcomm J))) hC)

omit [SigmaCompactSpace M] in
/-- The two estimates add up. -/
private theorem norm_le_of_cutoffs {θ θ₁ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθ₁ : IsBoundedCutoff e θ₁) (h : ∀ x, θ x + θ₁ x = 1)
    {T K : ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e)} {A C a b : ℝ}
    (h1 : ∀ J, ‖jetSmul he hθ J‖ ≤ A * (‖T J‖ + ‖K J‖))
    (h2 : ∀ J, ‖jetSmul he hθ₁ J‖ ≤ C * (a * ‖T J‖ + b * ‖K J‖))
    (J : ↥(frameSobolevJets V₈ he)) :
    ‖J‖ ≤ (A + |C * a| + |C * b|) * (‖T J‖ + ‖K J‖) :=
  calc ‖J‖ = ‖jetSmul he hθ J + jetSmul he hθ₁ J‖ := by rw [jetSmul_add_jetSmul hθ hθ₁ h J]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h1 J) (h2 J))
    _ ≤ _ := by
      nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self (C * a))) (norm_nonneg (T J)),
        mul_nonneg (sub_nonneg.2 (le_abs_self (C * b))) (norm_nonneg (K J)),
        mul_nonneg (abs_nonneg (C * a)) (norm_nonneg (K J)),
        mul_nonneg (abs_nonneg (C * b)) (norm_nonneg (T J))]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
/-- The cut-offs of the compact piece and of the end: `θ` with compact support in `τ ≤ R + 1`,
its complement `1 - θ`, which vanishes before `R`, and a larger one, one on `τ ≤ R + 1`. -/
private theorem exists_cutoffs (h : IsCylindricalEnd he u τ) (R : ℝ) :
    ∃ θ θ' : M → ℝ, IsBoundedCutoff e θ ∧ IsBoundedCutoff e (fun x => 1 - θ x) ∧
      IsBoundedCutoff e θ' ∧ HasCompactSupport θ' ∧ (∀ x, |θ x| ≤ |θ' x|) ∧
      (∀ x ∉ {x | τ x ≤ R + 1}, θ =ᶠ[𝓝 x] fun _ => 0) ∧
      (∀ x ∉ {x | R ≤ τ x}, (fun y => 1 - θ y) =ᶠ[𝓝 x] fun _ => 0) ∧
      ∀ x, τ x ≤ R + 1 → θ' x = 1 := by
  obtain ⟨B, hB⟩ := h.exists_bound_frameDeriv
  set ψ : ℝ → ℝ → ℝ := fun r t => Real.smoothTransition (r + 1 - t)
  have hψ : ∀ r, ContDiff ℝ ∞ (ψ r) := fun r =>
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hψ1 : ∀ r t, t ≤ r → ψ r t = 1 := fun r t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hψ0 : ∀ r t, r + 1 ≤ t → ψ r t = 0 := fun r t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hbd : ∀ r, ∃ D, ∀ t, |ψ r t| ≤ D ∧ |1 - ψ r t| ≤ D ∧ |deriv (ψ r) t| ≤ D := fun r => by
    have hd0 : ∀ t ∉ Icc r (r + 1), deriv (ψ r) t = 0 := fun t ht => by
      rcases lt_or_ge t r with h1 | h1
      · exact (show ψ r =ᶠ[𝓝 t] fun _ => (1 : ℝ) by
          filter_upwards [Iio_mem_nhds h1] with s hs using hψ1 r s hs.le).deriv_eq.trans
            (deriv_const _ _)
      · have h2 : r + 1 < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
        exact (show ψ r =ᶠ[𝓝 t] fun _ => (0 : ℝ) by
          filter_upwards [Ioi_mem_nhds h2] with s hs using hψ0 r s hs.le).deriv_eq.trans
            (deriv_const _ _)
    obtain ⟨D, hD⟩ := ((hψ r).continuous_deriv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.intro isCompact_Icc hd0)
    refine ⟨max D 1, fun t => ⟨?_, ?_, ((Real.norm_eq_abs _).symm.trans_le (hD t)).trans
      (le_max_left _ _)⟩⟩ <;>
    · refine (abs_le.2 ⟨?_, ?_⟩).trans (le_max_right _ _) <;>
        linarith [Real.smoothTransition.nonneg (r + 1 - t), Real.smoothTransition.le_one (r + 1 - t)]
  have hcut : ∀ r, IsBoundedCutoff e fun x => ψ r (τ x) := fun r => by
    obtain ⟨D, hD⟩ := hbd r
    exact isBoundedCutoff_comp h.contMDiff hB (hψ r) fun t => ⟨(hD t).1, (hD t).2.2⟩
  refine ⟨fun x => ψ R (τ x), fun x => ψ (R + 1) (τ x), hcut R, ?_, hcut (R + 1),
    (h.isCompact_le (R + 1 + 1)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx => le_of_lt (not_le.1 fun hle => hx (hψ0 _ _ hle)))
        (isClosed_le h.contMDiff.continuous continuous_const)), fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => hψ1 _ _ hx⟩
  · obtain ⟨D, hD⟩ := hbd R
    exact isBoundedCutoff_comp (ψ := fun t => 1 - ψ R t) h.contMDiff hB
      (contDiff_const.sub (hψ R)) fun t => ⟨(hD t).2.1, by
        rw [deriv_const_sub, abs_neg]; exact (hD t).2.2⟩
  · show |ψ R (τ x)| ≤ |ψ (R + 1) (τ x)|
    rcases le_or_gt (τ x) (R + 1) with h0 | h0
    · rw [hψ1 (R + 1) _ h0, abs_one]
      exact abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩
    · rw [hψ0 R _ h0.le, abs_zero]
      exact abs_nonneg _
  · filter_upwards [(isOpen_Ioi.preimage h.contMDiff.continuous).mem_nhds
      (show R + 1 < τ x from not_le.1 hx)] with y hy using hψ0 R _ (le_of_lt hy)
  · filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds
      (show τ x < R from not_le.1 hx)] with y hy
    rw [hψ1 R _ (le_of_lt hy), sub_self]

/-- **The global estimate**: a jet is bounded by the operator and by its value cut off by a
function with compact support. -/
theorem exists_norm_le_boundedLinearization (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    ∃ (θ : M → ℝ) (hθ : IsBoundedCutoff e θ) (C : ℝ), HasCompactSupport θ ∧
      ∀ J, ‖J‖ ≤ C * (‖boundedLinearization he u c hc J‖ +
        ‖(tripleIncl he ∘L jetSmul he hθ) J‖) := by
  obtain ⟨R, C, -, hC, hend⟩ := exists_norm_le_end h hs hc hlim
  obtain ⟨θ, θ', hθ, hθ₁, hθ', hθ'c, habs, hθ0, hθ₁0, hθ'1⟩ := exists_cutoffs h R
  have hone : ∀ x i, frameDeriv e i θ x ≠ 0 → θ' x = 1 := fun x i hx => hθ'1 x (by
    by_contra hle
    exact hx (by unfold frameDeriv; rw [(hθ0 x hle).mfderiv_eq, mfderiv_const]; rfl))
  have hone₁ : ∀ x i, frameDeriv e i (fun y => 1 - θ y) x ≠ 0 → θ' x = 1 := fun x i hx =>
    hθ'1 x (by
      by_contra hle
      refine hx ?_
      have hev : (fun y => 1 - θ y) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [hθ0 x hle] with y hy
        rw [hy, sub_zero]
      unfold frameDeriv
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl)
  obtain ⟨b₁, hb₁, hcomm₁⟩ := exists_bound_commutator hc hθ hθ' hone
  obtain ⟨b₂, hb₂, hcomm₂⟩ := exists_bound_commutator hc hθ₁ hθ' hone₁
  obtain ⟨C₁, hC₁, hpiece⟩ := exists_norm_le_of_isCompact he hc (h.isCompact_le (R + 1))
  have hpiece' := norm_jetSmul_le (hc := hc) hθ hθ' habs hcomm₁ hb₁ hC₁
    fun J => hpiece _ (jetSmul_mem_supportedJets hθ hθ0 J)
  have hend' := norm_jetSmul_le_end (hc := hc) hθ₁ hθ' hC hcomm₂
    fun J => hend _ (jetSmul_mem_supportedJets hθ₁ hθ₁0 J)
  exact ⟨θ', hθ', _, hθ'c,
    norm_le_of_cutoffs hθ hθ₁ (fun x => add_sub_cancel _ _) hpiece' hend'⟩

/-- **The operator on a manifold with a cylindrical end is semi-Fredholm**: its kernel in `L²_1`
is finite dimensional and its range in `L²` is closed. -/
theorem semiFredholm_boundedLinearization (h : IsCylindricalEnd he u τ) (hs : s ≠ 0)
    (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hlim : Tendsto c (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    FiniteDimensional ℝ (boundedLinearization he u c hc).ker ∧
      IsClosed ((boundedLinearization he u c hc).range :
        Set (Lp TripleSpace 2 (frameVolume e))) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  obtain ⟨θ, hθ, C, hθc, hC⟩ := exists_norm_le_boundedLinearization h hs hc hlim
  exact FloerAnalysis.semiFredholm_of_norm_le (boundedLinearization he u c hc)
    (tripleIncl he ∘L jetSmul he hθ) (isCompactOperator_tripleIncl_jetSmul hθ hθc) hC

end SeibergWitten.Cylinder
