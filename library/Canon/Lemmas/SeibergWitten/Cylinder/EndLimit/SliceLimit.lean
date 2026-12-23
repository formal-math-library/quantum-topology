/-
Monopoles of long necks near one configuration converge, after gauge, to smooth monopoles of the
manifold with ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.SliceResidual

/-!
# The limit in the slices at one configuration

Let growing parts of a manifold with a cylindrical end be identified with parts of closed
manifolds, and let smooth configurations on all of them correspond and be the constant solution
beyond a fixed bound, where the direction is parallel.  Monopoles with bounded spinors which are
close to these configurations in square mean are moved into the slices at them.  There they have
uniformly small tails and, cut off to the manifold with the end, are bounded and solve gauge
fixed equations with converging right-hand sides.  So a subsequence converges in `L²_1`, the
limit is a smooth monopole, and the monopoles approach its glued configurations.

## Main results

* `SeibergWitten.Cylinder.totallyBounded_range_of_eventually`: precompactness from pieces.
* `SeibergWitten.Cylinder.exists_slice_limit`: the limit.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module Manifold.FrameHodge

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- A sequence is precompact if, up to any error and from some index on, it is near its image
under a map with precompact image. -/
theorem totallyBounded_range_of_eventually {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (h : ∀ ε > 0, ∃ P : X → X, TotallyBounded (P '' range x) ∧
      ∀ᶠ n in atTop, dist (x n) (P (x n)) ≤ ε) : TotallyBounded (range x) := by
  refine Metric.totallyBounded_iff.2 fun δ hδ => ?_
  obtain ⟨P, hP, hev⟩ := h (δ / 2) (half_pos hδ)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hP _ (half_pos hδ)
  refine ⟨t ∪ x '' Iio n₀, ht.union ((finite_Iio n₀).image x), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n n₀ with hn | hn
  · exact mem_iUnion₂.2 ⟨x n, Or.inr (mem_image_of_mem _ hn), Metric.mem_ball_self hδ⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover ⟨_, mem_range_self n, rfl⟩)
    refine mem_iUnion₂.2 ⟨y, Or.inl hy, Metric.mem_ball.2 ?_⟩
    rw [Metric.mem_ball] at hxy
    linarith [hn₀ n hn, dist_triangle (x n) (P (x n)) y]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {e : ℕ → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ k, IsLocalFrameOn I E ∞ (e k) univ}
  {u : ℕ → (x : M) → TangentSpace I x}
  {η : ℕ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' : (x : N) → TangentSpace I x} {η' : (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {j : ℕ → OpenPartialHomeomorph N M} {δ : ℕ → ℝ} {χ : ℕ → N → ℝ} {χ' : ℕ → M → ℝ}
  {S : ℕ → Set N} {τ : N → ℝ} {c : ℕ → M → C₇} {c' : N → C₇}

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [BorelSpace M] [MeasurableSpace M]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  [MeasurableSpace E] [BorelSpace E] in
/-- Beyond the bound the configuration on the manifold with the end is the constant solution. -/
theorem eq_of_forall_tailSet
    (hG : ∀ k, IsGlueing (he k) he' (u k) u' (η k) η' (j k) (δ k) (χ k) (χ' k) (S k))
    (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m → x ∈ (j k).source)
    (hc : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (c k))
    (hcc : ∀ k, ∀ x ∈ (j k).source, c k (j k x) = c' x) {R₁ s : ℝ}
    (hneck : ∀ k, ∀ y ∈ tailSet (j k) τ R₁, c k y = ((s : ℍ[ℝ]), 0) ∧
      (∀ i, frameDeriv (e k) i (c k) y = 0) ∧
      seibergWittenAt (he k) (u k) (η k) y (((s : ℍ[ℝ]), 0), fun _ => 0) = 0)
    {x : N} (hx : R₁ < τ x) :
    c' x = ((s : ℍ[ℝ]), 0) ∧
      seibergWittenAt he' u' η' x (c' x, fun i => frameDeriv e' i c' x) = 0 := by
  obtain ⟨k, hk⟩ := (hexh (τ x)).exists
  have hxs := hk x le_rfl
  have hj := (hG k).identification
  have hy : j k x ∈ tailSet (j k) τ R₁ := Or.inr ⟨(j k).map_source hxs, by
    simpa [(j k).left_inv hxs] using hx⟩
  obtain ⟨h1, h2, h3⟩ := hneck k _ hy
  have hcx : c' x = ((s : ℍ[ℝ]), 0) := (hcc k x hxs).symm.trans h1
  refine ⟨hcx, ?_⟩
  have hd : ∀ i, frameDeriv e' i c' x = 0 := fun i => by
    rw [← h2 i, ← hj.frameDeriv_comp hxs i ((hc k).mdifferentiableAt (by simp))]
    have hev : c k ∘ j k =ᶠ[𝓝 x] c' :=
      eventually_of_mem ((j k).open_source.mem_nhds hxs) fun z hz => hcc k z hz
    exact (congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e' i x))
      (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, C₇)))).symm
  rw [hcx, show (fun i => frameDeriv e' i c' x) = fun _ : Fin 3 => (0 : C₇) from funext hd,
    seibergWittenAt_of_identification hj (hG k).field (hG k).direction_eq hxs
      ((hG k).perturbation_eq x hxs)]
  exact h3

/-- The image of the jets under a cut-off with compact support is precompact. -/
theorem totallyBounded_jetSmul_image (hE : finrank ℝ E = 3)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I N)) ∧ ∀ x, u' x ≠ 0)
    (hcm : MemLp (linearizationField he' u' c') ∞ (frameVolume e'))
    {θ : N → ℝ} (hθ : IsBoundedCutoff e' θ) (hθc : HasCompactSupport θ)
    {J : ℕ → ↥(frameSobolevJets V₈ he')} {R : ℝ} (hJ : ∀ k, ‖J k‖ ≤ R)
    {Y : ℕ → Lp TripleSpace 2 (frameVolume e')} {Y₀ : Lp TripleSpace 2 (frameVolume e')}
    (hY : Tendsto Y atTop (𝓝 Y₀))
    (heq : ∀ k, ∀ᵐ x ∂frameVolume e', boundedLinearization he' u' c' hcm (J k) x +
      endQuadratic (direction he' u' x) ((J k).1 x).1 ((J k).1 x).1 = Y k x) :
    TotallyBounded (jetSmul he' hθ '' range J) := by
  have := completeSpace_frameSobolevJets (V := V₈) he'
  refine totallyBounded_of_forall_subseq_cauchySeq fun y hy => ?_
  choose m hm using fun i => exists_range_iff.1 (hy i)
  obtain ⟨Y₁, -, ψ, hψ, hYψ⟩ := hY.isCompact_insert_range.tendsto_subseq (x := Y ∘ m) fun i =>
    mem_insert_of_mem _ (mem_range_self _)
  obtain ⟨φ, hφ, hcau⟩ := exists_subseq_cauchySeq_cut hcm hE
    (q := fun x => endQuadratic (direction he' u' x)) (contMDiff_endQuadratic hu').continuous hθ hθc
    (J := fun i => J (m (ψ i))) (fun i => hJ _) hYψ fun i => heq _
  refine ⟨ψ ∘ φ, hψ.comp hφ, ?_⟩
  rw [show y ∘ (ψ ∘ φ) = fun i => jetSmul he' hθ (J (m (ψ (φ i)))) from
    funext fun i => (hm _).symm]
  exact hcau

omit [SigmaCompactSpace N] in
/-- Cutting off near the end costs at most twice the part of the jet there. -/
theorem norm_sub_jetSmul_le {θ : N → ℝ} (hθ : IsBoundedCutoff e' θ) (J : ↥(frameSobolevJets V₈ he'))
    (hτ : Continuous τ) {m : ℝ} (hlow : ∀ x, τ x ≤ m → θ x = 1 ∧ ∀ i, frameDeriv e' i θ x = 0)
    (hbd : ∀ x, |1 - θ x| ≤ 1 ∧ ∀ i, |frameDeriv e' i θ x| ≤ 1) {t : ℝ}
    (h : ∫ x in {x | τ x ≤ m}ᶜ, ‖J.1 x‖ ^ 2 ∂frameVolume e' ≤ t) :
    ‖J - jetSmul he' hθ J‖ ≤ 2 * √t := by
  have hT : MeasurableSet {x : N | τ x ≤ m}ᶜ :=
    (isClosed_le hτ continuous_const).measurableSet.compl
  have hF := (Lp.memLp J.1).indicator hT
  have hn := norm_le_of_ae_le_add (z := (J - jetSmul he' hθ J).1) (F := {x : N | τ x ≤ m}ᶜ.indicator
      (J.1 : N → V₈ × (Fin 3 → V₈)))
    (G := {x : N | τ x ≤ m}ᶜ.indicator (J.1 : N → V₈ × (Fin 3 → V₈))) (α := 2) (β := 0)
    zero_le_two le_rfl (Real.sqrt_nonneg t) (Real.sqrt_nonneg t) hF.1 hF.1 ?_
    (eLpNorm_indicator_le_sqrt _ hT h) (eLpNorm_indicator_le_sqrt _ hT h)
  · simpa using hn
  filter_upwards [Lp.coeFn_sub J.1 (jetSmul he' hθ J).1, coeFn_jetSmul he' hθ J] with x h1 h2
  rw [Submodule.coe_sub, h1, Pi.sub_apply, h2, zero_mul, add_zero]
  by_cases hx : τ x ≤ m
  · obtain ⟨h3, h4⟩ := hlow x hx
    rw [indicator_of_notMem (show x ∉ {x : N | τ x ≤ m}ᶜ from fun h' => h' hx)]
    simp [h3, h4]
  · rw [indicator_of_mem (show x ∈ {x : N | τ x ≤ m}ᶜ from hx),
      show J.1 x - (θ x • (J.1 x).1, fun i => θ x • (J.1 x).2 i + frameDeriv e' i θ x • (J.1 x).1) =
        (((1 - θ x) • (J.1 x).1, fun i => (1 - θ x) • (J.1 x).2 i +
          (-frameDeriv e' i θ x) • (J.1 x).1) : V₈ × (Fin 3 → V₈)) from
      Prod.ext (by simp only [Prod.fst_sub]; module)
        (funext fun i => by simp only [Prod.snd_sub, Pi.sub_apply]; module)]
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hbd x).1 (norm_fst_le (J.1 x)) (norm_nonneg _) zero_le_one).trans
        (by linarith [norm_nonneg (J.1 x)])
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, two_mul]
      exact add_le_add
        ((mul_le_mul (hbd x).1 ((norm_le_pi_norm _ i).trans (norm_snd_le (J.1 x))) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _))
        ((mul_le_mul ((hbd x).2 i) (norm_fst_le (J.1 x)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _))

/-- Jets bounded in `L²_1` which solve equations with converging right-hand sides and have
uniformly small tails are precompact. -/
theorem totallyBounded_range_of_tail (hE : finrank ℝ E = 3) (hend : IsCylindricalEnd he' u' τ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I N)) ∧ ∀ x, u' x ≠ 0)
    (hcm : MemLp (linearizationField he' u' c') ∞ (frameVolume e'))
    {J : ℕ → ↥(frameSobolevJets V₈ he')} {R : ℝ} (hR : ∀ k, ‖J k‖ ≤ R)
    {Y : ℕ → Lp TripleSpace 2 (frameVolume e')} {Y₀ : Lp TripleSpace 2 (frameVolume e')}
    (hY : Tendsto Y atTop (𝓝 Y₀))
    (heq : ∀ k, ∀ᵐ x ∂frameVolume e', boundedLinearization he' u' c' hcm (J k) x +
      endQuadratic (direction he' u' x) ((J k).1 x).1 ((J k).1 x).1 = Y k x)
    (htail : ∀ t > 0, ∃ a : ℝ, ∀ᶠ k in atTop,
      ∫ x in {x | τ x ≤ a}ᶜ, ‖(J k).1 x‖ ^ 2 ∂frameVolume e' ≤ t) :
    TotallyBounded (range J) := by
  refine totallyBounded_range_of_eventually fun γ hγ => ?_
  have hτ := hend.contMDiff.continuous
  obtain ⟨a, ha⟩ := htail ((γ / 2) ^ 2) (by positivity)
  obtain ⟨θ, K, hK0, hθ⟩ := hend.exists_tailCutoff
  obtain ⟨i, hi⟩ := exists_nat_gt (max a K)
  rw [max_lt_iff] at hi
  obtain ⟨hθi, hθc, hθv⟩ := hθ i
  have hθ1 : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 - θ i x := contMDiff_const.sub hθi.contMDiff
  have hb1 := isBoundedCutoff_of_hasCompactSupport (he := he') hθ1 hθc
  refine ⟨jetSmul he' hb1, totallyBounded_jetSmul_image hE hu' hcm hb1 hθc hR hY heq, ?_⟩
  have hdθ : ∀ x l, frameDeriv e' l (fun y => 1 - θ i y) x = -frameDeriv e' l (θ i) x := by
    intro x l
    have hm : MDifferentiableAt I 𝓘(ℝ) (θ i) x := hθi.contMDiff.mdifferentiableAt (by simp)
    unfold frameDeriv
    rw [show (fun y => 1 - θ i y) = (fun _ : N => (1 : ℝ)) - θ i from rfl,
      mfderiv_sub mdifferentiableAt_const hm, mfderiv_const]
    exact zero_sub _
  filter_upwards [ha] with k hk
  rw [dist_eq_norm]
  refine (norm_sub_jetSmul_le hb1 (J k) hτ (m := a) (fun x hx => ⟨?_, fun l => ?_⟩)
    (fun x => ⟨?_, fun l => ?_⟩) hk).trans (le_of_eq ?_)
  · rw [(hθv x).2.1 (hx.trans hi.1.le), sub_zero]
  · have hev : θ i =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      eventually_of_mem ((isOpen_Iio.preimage hτ).mem_nhds (hx.trans_lt hi.1))
        fun y hy => (hθv y).2.1 (le_of_lt hy)
    have h0 : frameDeriv e' l (θ i) x = 0 :=
      (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e' l x))
        (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ)))).trans (frameDeriv_fun_const e' l (0 : ℝ) x)
    rw [hdθ, h0, neg_zero]
  · rw [sub_sub_cancel]
    exact (hθv x).1
  · rw [hdθ, abs_neg]
    exact ((hθv x).2.2 l).trans ((div_le_one (by positivity)).2 (by linarith))
  · rw [Real.sqrt_sq (by positivity)]
    ring

omit [T2Space N] in
/-- The gauge and function rows pass to the limit. -/
private theorem ae_rows_limit
    (hG : ∀ k, IsGlueing (he k) he' (u k) u' (η k) η' (j k) (δ k) (χ k) (χ' k) (S k))
    (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m →
      x ∈ (j k).source ∧ χ k x = 1 ∧ ∀ i, frameDeriv e' i (χ k) x = 0)
    {hc : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (c k)}
    (hR₀ : ∀ k, ∀ᵐ x ∂frameVolume e', x ∈ (j k).source →
      (smoothJet (he k) (hc k)).1 (j k x) = (c' x, fun i => frameDeriv e' i c' x))
    {h : ∀ k, Configuration (he k)}
    (hslice : ∀ k, IsInSlice (he k) (u k) (smoothJet (he k) (hc k)) (h k))
    {J : ℕ → ↥(frameSobolevJets V₈ he')}
    (hJ : ∀ k, ((J k).1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x => pairJetToTriple
      (χ k x • ((h k).1 (j k x)).1, fun i => χ k x • ((h k).1 (j k x)).2 i +
        frameDeriv e' i (χ k) x • ((h k).1 (j k x)).1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {J₀ : ↥(frameSobolevJets V₈ he')}
    (hJ₀ : Tendsto (J ∘ φ) atTop (𝓝 J₀)) :
    ∀ᵐ x ∂frameVolume e', (J₀.1 x).1.2.2 = 0 ∧
      (linearizationSymbol he' u' x (c' x).1 (c' x).2 (J₀.1 x)).2.2 = 0 := by
  obtain ⟨χs, hχs, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtype_val.tendsto J₀).comp hJ₀)).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hJ, ae_all_iff.2 hR₀, ae_all_iff.2 fun k =>
    (hG k).identification.ae_eq_comp (F := fun y => (linearizationSymbol (he k) (u k) y
      ((smoothJet (he k) (hc k)).1 y).1.1 ((smoothJet (he k) (hc k)).1 y).1.2
        (pairJetToTriple ((h k).1 y))).2.2) (G := fun _ => (0 : ℝ)) (hslice k)]
    with x hx hJx hRx hsl
  refine ⟨tendsto_nhds_unique ((((continuous_snd.comp continuous_snd).comp
    continuous_fst).tendsto _).comp hx) (tendsto_const_nhds.congr fun k => ?_), ?_⟩
  · show (0 : ℝ) = ((J (φ (χs k))).1 x).1.2.2
    rw [hJx]
    rfl
  have hval : ∀ w : V₈ × (Fin 3 → V₈),
      (linearizationSymbol he' u' x (c' x).1 (c' x).2 w).2.2 = (tripleEquiv.symm
        (principalCLM w + linearizationField he' u' c' x w.1)).2.2 := fun w => by
    rw [← tripleEquiv.symm_apply_apply (linearizationSymbol he' u' x (c' x).1 (c' x).2 w)]
    congr 3
    rw [linearizationSymbol_eq_add, principalCLM_apply, linearizationField,
      _root_.add_apply, baseAt_apply]
    abel
  have hcont : Continuous fun w : V₈ × (Fin 3 → V₈) =>
      (linearizationSymbol he' u' x (c' x).1 (c' x).2 w).2.2 := by
    simp only [hval]
    fun_prop
  refine tendsto_nhds_unique ((hcont.tendsto _).comp hx) (tendsto_const_nhds.congr' ?_)
  filter_upwards [(hφ.tendsto_atTop.comp hχs.tendsto_atTop).eventually (hexh (τ x))] with k hk
  obtain ⟨hxs, h1, h0⟩ := hk x le_rfl
  have hsl' := hsl _ hxs
  rw [hRx _ hxs] at hsl'
  simp only [Function.comp_apply] at h1 h0 hsl' ⊢
  rw [hJx, h1]
  simp only [h0, one_smul, zero_smul, add_zero, Prod.mk.eta]
  rw [linearizationSymbol_of_identification (hG _).identification (hG _).field (hG _).direction_eq
    hxs]
  exact hsl'.symm

omit [T2Space M] in
/-- Increments with small tails whose cut-offs converge approach the glued limit. -/
private theorem tendsto_sub_glue (hj : ∀ k, IsFrameIdentification e' (e k) (j k))
    (hcut : ∀ k, IsSharedCutoff (e k) (j k) (δ k) (χ k) (χ' k)) (hδ : Tendsto δ atTop (𝓝 0))
    (hτ : Continuous τ) (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m →
      x ∈ (j k).source ∧ χ k x = 1 ∧ ∀ i, frameDeriv e' i (χ k) x = 0)
    {h : ∀ k, Configuration (he k)}
    (htail : ∀ t > 0, ∃ a : ℝ, ∀ᶠ k in atTop,
      ∫ y in tailSet (j k) τ a, ‖(h k).1 y‖ ^ 2 ∂frameVolume (e k) ≤ t)
    {D : ℕ → Configuration he'}
    (hD : ∀ k, ((D k).1 : N → C₇ × (Fin 3 → C₇)) =ᵐ[frameVolume e'] fun x =>
      (χ k x • ((h k).1 (j k x)).1, fun i => χ k x • ((h k).1 (j k x)).2 i +
        frameDeriv e' i (χ k) x • ((h k).1 (j k x)).1))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {d : Configuration he'}
    (hd : Tendsto (fun k => D (φ k)) atTop (𝓝 d)) {R : ∀ k, Configuration (he k)}
    {z : ∀ k, Configuration (he (φ k))}
    (hz : ∀ k, IsGlued (j (φ k)) (χ' (φ k)) (R (φ k)) d (z k)) :
    Tendsto (fun k => ‖R (φ k) + h (φ k) - z k‖) atTop (𝓝 0) := by
  choose G hGn hGl using fun k => (hj k).symm.exists_cutJets (he := he') (he' := he k) (V := C₇)
    (hcut k).contMDiff' (hcut k).tsupport_subset' (hcut k).nonneg (hcut k).abs_le
    (hcut k).abs_frameDeriv_le
  have hzeq : ∀ k, z k = R (φ k) + G (φ k) d := fun k =>
    Subtype.ext (Lp.ext (by
      filter_upwards [hz k, hGl (φ k) d, Lp.coeFn_add (R (φ k)).1 (G (φ k) d).1] with y h1 h2 h3
      rw [h1, Submodule.coe_add, h3, Pi.add_apply, h2]))
  refine Metric.tendsto_atTop.2 fun γ hγ => ?_
  obtain ⟨a, ha⟩ := htail ((γ / 2) ^ 2 / 50) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hφ.tendsto_atTop.eventually
    ((ha.and (hexh a)).and (hδ.eventually (ge_mem_nhds zero_lt_one)))).and
      (Metric.tendsto_nhds.1 hd (γ / 4) (by positivity)))
  refine ⟨n₀, fun k hk => ?_⟩
  obtain ⟨⟨⟨htl, hex⟩, hδk⟩, hdist⟩ := hn₀ k hk
  have h1 := norm_sub_glue_cut_sq_le (hj (φ k)) (hcut (φ k)) hδk hτ (fun x hx => (hex x hx).2)
    (h (φ k)) (G (φ k) (D (φ k))) (D (φ k)) (hD (φ k)) (hGl (φ k) (D (φ k)))
  have h1' : ‖h (φ k) - G (φ k) (D (φ k))‖ < γ / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (h1.trans_lt (by
      nlinarith [sq_pos_of_pos (half_pos hγ)]))
  have h2 : ‖G (φ k) (D (φ k) - d)‖ ≤ 2 * ‖D (φ k) - d‖ :=
    ((G (φ k)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hGn (φ k)).trans (by linarith)) (norm_nonneg _))
  rw [dist_eq_norm] at hdist
  have e1 : R (φ k) + h (φ k) - z k =
      (h (φ k) - G (φ k) (D (φ k))) + G (φ k) (D (φ k) - d) := by
    rw [hzeq, map_sub, sub_add_sub_cancel, add_sub_add_left_eq_sub]
  rw [dist_zero_right, norm_norm, e1]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **The limit in the slices.**  Monopoles on long necks with bounded spinors, close in square
mean to configurations which correspond and are the constant solution beyond a bound, approach,
after gauge and along a subsequence, the glued configurations of a smooth monopole of the
manifold with the end. -/
theorem exists_slice_limit [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (hG : ∀ k, IsGlueing (he k) he' (u k) u' (η k) η' (j k) (δ k) (χ k) (χ' k) (S k))
    (hδ : Tendsto δ atTop (𝓝 0)) (hend : IsCylindricalEnd he' u' τ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I N)) ∧ ∀ x, u' x ≠ 0)
    (hη' : ∀ i l, ContMDiff I 𝓘(ℝ) ∞ fun x => η' x ![e' i x, e' l x])
    (hexh : ∀ m : ℝ, ∀ᶠ k in atTop, ∀ x, τ x ≤ m →
      x ∈ (j k).source ∧ χ k x = 1 ∧ ∀ i, frameDeriv e' i (χ k) x = 0)
    {S₄ : ℝ} (hS0 : 0 ≤ S₄) (hS : ∀ k (J : ↥(frameSobolevJets V₈ (he k))),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume (e k)) ≤ ENNReal.ofReal (S₄ * ‖J‖))
    {S' : ℝ≥0} (hS' : ∀ J : ↥(frameSobolevJets V₈ he'),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e') ≤ S' * ENNReal.ofReal ‖J‖)
    (hc : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (c k))
    (hcc : ∀ k, ∀ x ∈ (j k).source, c k (j k x) = c' x) (hc' : ContMDiff I 𝓘(ℝ, C₇) ∞ c')
    {R₁ b s : ℝ} (hs : s ≠ 0)
    (hV : ∀ k, ∃ V, IsParallelRegion (he k) (u k) V ∧ tailSet (j k) τ R₁ ⊆ V ∧
      ∀ x ∈ V, ∀ i l m, |structureFunction (he k) i l m x| ≤ b)
    (hneck : ∀ k, ∀ y ∈ tailSet (j k) τ R₁, c k y = ((s : ℍ[ℝ]), 0) ∧
      (∀ i, frameDeriv (e k) i (c k) y = 0) ∧
      seibergWittenAt (he k) (u k) (η k) y (((s : ℍ[ℝ]), 0), fun _ => 0) = 0)
    {m : ∀ k, Configuration (he k)} (hm : ∀ k, IsMonopole (he k) (u k) (η k) (m k)) {B ε₀ : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ k, ∀ᵐ x ∂frameVolume (e k), ‖((m k).1 x).1.1‖ ≤ B)
    (hclose : ∀ k, ‖jetValue (he k) C₇ (m k - smoothJet (he k) (hc k))‖ ≤ ε₀)
    (hsmall : sliceTailFactor s b S₄ * √((B + |s|) * (2 * ε₀)) ≤ 1 / 2) :
    ∃ (ψ : ℕ → ℕ) (f : N → C₇) (d : Configuration he')
      (g : ∀ k, Configuration (he (ψ k))),
      StrictMono ψ ∧ IsEndMonopole he' u' η' c' f ∧
      (∀ᵐ x ∂frameVolume e', d.1 x =
        (f x - c' x, fun i => frameDeriv e' i f x - frameDeriv e' i c' x)) ∧
      (∀ k, GaugeEquivalent (he (ψ k)) (u (ψ k)) (m (ψ k)) (g k)) ∧
      ∀ z : ∀ k, Configuration (he (ψ k)),
        (∀ k, IsGlued (j (ψ k)) (χ' (ψ k)) (smoothJet (he (ψ k)) (hc (ψ k))) d (z k)) →
          Tendsto (fun k => ‖g k - z k‖) atTop (𝓝 0) := by
  have := completeSpace_frameSobolevJets (V := V₈) he'
  have hτ := hend.contMDiff.continuous
  have hj := fun k => (hG k).identification
  have hcut := fun k => (hG k).cutoff
  have hflat : ∀ x, R₁ < τ x → c' x = ((s : ℍ[ℝ]), 0) ∧
      seibergWittenAt he' u' η' x (c' x, fun i => frameDeriv e' i c' x) = 0 := fun x hx =>
    eq_of_forall_tailSet hG (fun a => (hexh a).mono fun k hk y hy => (hk y hy).1) hc hcc hneck hx
  have hlim : Tendsto c' (comap τ atTop) (𝓝 ((s : ℍ[ℝ]), 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop R₁)] with x hx using (hflat x hx).1.symm
  have hcm := memLp_top_linearizationField hend hu' hc'.continuous hlim
  -- the monopoles in the slices
  have hfix : ∀ k, ∃ h : Configuration (he k),
      GaugeEquivalent (he k) (u k) (m k) (smoothJet (he k) (hc k) + h) ∧
      IsInSlice (he k) (u k) (smoothJet (he k) (hc k)) h ∧
      ‖jetValue (he k) C₇ h‖ ≤ 2 * ε₀ := fun k => by
    obtain ⟨bk, hbk⟩ := (isCompact_range (hc k).continuous.norm).bddAbove
    obtain ⟨m', h1, h2, h3⟩ := exists_gaugeEquivalent_isInSlice hE (hG k).field
      (c := smoothJet (he k) (hc k)) (m := m k) (B := max B bk)
      ((hB k).mono fun x hx => hx.trans (le_max_left _ _)) (by
        filter_upwards [coeFn_smoothJet (he k) (hc k)] with x hx
        rw [hx]
        exact ((norm_fst_le _).trans (hbk ⟨x, rfl⟩)).trans (le_max_right _ _))
    exact ⟨m' - smoothJet (he k) (hc k), by rwa [add_sub_cancel], h2,
      h3.trans (mul_le_mul_of_nonneg_left (hclose k) zero_le_two)⟩
  choose h hgauge hslice hε using hfix
  have hmon := fun k => ((hgauge k).isMonopole_iff hE).1 (hm k)
  have hBh : ∀ k, ∀ᵐ x ∂frameVolume (e k),
      ‖((smoothJet (he k) (hc k) + h k).1 x).1.1‖ ≤ B := fun k => by
    filter_upwards [hB k, ae_norm_spinor_eq_of_gaugeEquivalent (hgauge k)] with x h1 h2
    exact h2.le.trans h1
  have htail := exists_setIntegral_tail_le hend hj
    (fun a => (hexh a).mono fun k hk y hy => (hk y hy).1) (fun k => (hG k).field) hc hs hV hneck
    hS0 hS hslice hmon hB0 hBh hε hsmall
  -- cut off to the end
  choose C hCn hC using fun k => (hj k).exists_cutJets (he := he k) (he' := he') (V := C₇)
    (hcut k).contMDiff (hcut k).tsupport_subset (hcut k).nonneg (hcut k).abs_le_left
    ((hcut k).abs_frameDeriv_left_le (hj k))
  obtain ⟨P, hP⟩ := SobolevEmbedding.exists_jetComp he' pairToTriple
  obtain ⟨Q, hQ⟩ := SobolevEmbedding.exists_jetComp he' tripleToPair
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ → ↥(frameSobolevJets V₈ he'), ∀ k, J k = P (C k (h k)) :=
    ⟨_, fun _ => rfl⟩
  have hJ : ∀ k, ((J k).1 : N → V₈ × (Fin 3 → V₈)) =ᵐ[frameVolume e'] fun x => pairJetToTriple
      (χ k x • ((h k).1 (j k x)).1, fun i => χ k x • ((h k).1 (j k x)).2 i +
        frameDeriv e' i (χ k) x • ((h k).1 (j k x)).1) := fun k => by
    rw [hJdef]
    filter_upwards [hP (C k (h k)), hC k (h k)] with x h1 h2
    rw [h1, h2]
    rfl
  obtain ⟨Y, Y₀, R, hY, hR, heq⟩ := exists_tendsto_residual_cut hG hδ hend hu' hη' hexh hc hcc hc'
    hs hflat hslice hmon hB0 hBh hε htail hcm hJ
  -- precompactness
  have htb : TotallyBounded (range J) := totallyBounded_range_of_tail hE hend hu' hcm hR hY heq
    fun t ht => by
      obtain ⟨a, ha⟩ := htail (t / 4) (by positivity)
      refine ⟨a, ?_⟩
      filter_upwards [ha, hδ.eventually (ge_mem_nhds zero_lt_one)] with k hk hδk
      refine le_trans (le_of_eq_of_le (setIntegral_congr_ae
        (isClosed_le hτ continuous_const).measurableSet.compl ?_)
        (setIntegral_cut_le (hj k) (hcut k) hδk hτ a (h k) (C k (h k)) (hC k (h k)))) (by linarith)
      filter_upwards [hJ k, hC k (h k)] with x h1 h2 _
      rw [h1, h2, norm_pairJetToTriple]
  obtain ⟨J₀, -, φ, hφ, hJ₀⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    (x := J) fun k => subset_closure (mem_range_self k)
  have hQP : ∀ k, Q (J k) = C k (h k) := fun k => Subtype.ext (Lp.ext (by
    filter_upwards [hQ (J k), hJ k, hC k (h k)] with x h1 h2 h3
    rw [h1, h2, h3]
    exact Prod.ext (Prod.ext (by simp) (by simp))
      (funext fun i => Prod.ext (by simp) (by simp))))
  set d : Configuration he' := Q J₀
  have hd : Tendsto (fun k => C (φ k) (h (φ k))) atTop (𝓝 d) :=
    ((Q.continuous.tendsto J₀).comp hJ₀).congr fun k => hQP (φ k)
  have hR₀ : ∀ k, ∀ᵐ x ∂frameVolume e', x ∈ (j k).source →
      (smoothJet (he k) (hc k)).1 (j k x) = (c' x, fun i => frameDeriv e' i c' x) := fun k => by
    filter_upwards [(hj k).ae_eq_comp (F := fun y => (smoothJet (he k) (hc k)).1 y)
      (coeFn_smoothJet (he k) (hc k))] with x h1 hx
    rw [h1 hx]
    refine Prod.ext (hcc k x hx) (funext fun i => ?_)
    show frameDeriv (e k) i (c k) (j k x) = frameDeriv e' i c' x
    rw [← (hj k).frameDeriv_comp hx i ((hc k).mdifferentiableAt (by simp))]
    have hev : c k ∘ j k =ᶠ[𝓝 x] c' :=
      eventually_of_mem ((j k).open_source.mem_nhds hx) fun z hz => hcc k z hz
    exact congrArg (fun L : TangentSpace I x →L[ℝ] C₇ => L (e' i x))
      (hev.mfderiv_eq (I := I) (I' := 𝓘(ℝ, C₇)))
  have hsol := ae_seibergWittenAt_limit (fun k => hG (φ k))
    (fun a => hφ.tendsto_atTop.eventually (hexh a))
    (R := fun k => smoothJet (he (φ k)) (hc (φ k)))
    (c := fun k => smoothJet (he (φ k)) (hc (φ k)) + h (φ k))
    (fun k => hR₀ (φ k)) (fun k => hmon (φ k))
    (D := fun k => C (φ k) (h (φ k))) (fun k => by
      simp only [add_sub_cancel_left]
      exact hC (φ k) (h (φ k))) hd
  have hrows := ae_rows_limit hG hexh hR₀ hslice hJ hφ hJ₀
  have hdae := hQ J₀
  obtain ⟨f, hf, hfae⟩ := exists_isEndMonopole_of_jet hend hs hu' hcm hlim hS' hE hη' hc'
    (R := c') (by simp) (fun i => by simp) J₀ (hrows.mono fun x hx => hx.1)
    (hrows.mono fun x hx => hx.2) (by
      filter_upwards [hsol, hdae] with x h1 h2
      rw [h2] at h1
      exact h1)
  refine ⟨φ, f, d, fun k => smoothJet (he (φ k)) (hc (φ k)) + h (φ k), hφ, hf, ?_,
    fun k => hgauge (φ k), fun z hz => ?_⟩
  · filter_upwards [hfae, hdae] with x h1 h2
    rw [h2, h1.1]
    exact Prod.ext (by simp) (funext fun i => by simp [h1.2 i])
  exact tendsto_sub_glue hj hcut hδ hτ hexh htail (fun k => hC k (h k)) hφ hd
    (R := fun k => smoothJet (he k) (hc k)) hz

end SeibergWitten.Cylinder

end
