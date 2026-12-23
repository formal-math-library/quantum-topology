/-
Limits of conjugate configurations are conjugate.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationLimit.Ball
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions

/-!
# Limits of conjugate configurations

Let configurations of the fields `u` and `u'`, conjugate by smooth maps on open sets which in the
end contain every compact set, converge in square mean on compact sets to smooth configurations.
The one-forms of the maps converge then, so on every small ball of a chart the maps converge, up
to constant phases; a diagonal subsequence makes the phases converge on countably many balls at
once.  So the limits are conjugate on the whole manifold.  On long necks this separates the glued
configurations of monopoles which are not conjugate.

## Main results

* `SeibergWitten.Cylinder.exists_conjugation_limit`: the limit of the maps.
* `SeibergWitten.Cylinder.isConjugate_of_tendsto`: the limits are conjugate.
* `SeibergWitten.Cylinder.exists_pos_eventually_not_conjugate`: separation on long necks.
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [T2Space M] in
/-- At every point a chart has a closed ball with a margin. -/
theorem exists_chartRadius (x : M) :
    ∃ s > 0, Metric.closedBall (extChartAt I x x) (5 * s) ⊆ (extChartAt I x).target := by
  obtain ⟨R, hR, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target (I := I) x))
  exact ⟨R / 5, by positivity, by rwa [mul_div_cancel₀ R (by norm_num : (5 : ℝ) ≠ 0)]⟩

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] in
/-- A map smooth near a closed ball of a chart coincides on a smaller one with a smooth map. -/
theorem exists_extension_of_contMDiffOn (x : M) {s : ℝ} (hs : 0 < s)
    (h5 : Metric.closedBall (extChartAt I x x) (5 * s) ⊆ (extChartAt I x).target) {U : Set M}
    (hUo : IsOpen U) (hU : (extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) (5 * s) ⊆ U)
    {g : M → ℍ[ℝ]} (hg : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g U) :
    ∃ G : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧
      EqOn G g (chartPatch I x (extChartAt I x x) (4 * s)) := by
  set p := extChartAt I x x
  let b : ContDiffBump p := ⟨4 * s, 5 * s, by positivity, by linarith⟩
  obtain ⟨w, hw, -, hws, hwv⟩ := SobolevEmbedding.exists_test_function (I := I) x b.contDiff
    b.hasCompactSupport (by rw [b.tsupport_eq]; exact h5)
  have hval : ∀ y ∈ (extChartAt I x).source, w y = b (extChartAt I x y) := fun y hy => by
    have h := hwv _ ((extChartAt I x).map_source hy)
    rwa [(extChartAt I x).left_inv hy] at h
  have hsupp : tsupport w ⊆ (extChartAt I x).symm '' Metric.closedBall p (5 * s) := by
    refine closure_minimal (fun y hy => ?_) (isCompact_image_closedBall x h5).isClosed
    have hys := hws (subset_closure hy)
    refine ⟨extChartAt I x y, ?_, (extChartAt I x).left_inv hys⟩
    rw [Function.mem_support, hval y hys] at hy
    by_contra hball
    exact hy (b.zero_of_le_dist (le_of_lt (not_le.1 hball)))
  refine ⟨fun y => w y • g y, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ tsupport w
    · exact (hw y).smul (hg.contMDiffAt (hUo.mem_nhds (hU (hsupp hy))))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      simp [show w z = 0 from hz]
  · show w y • g y = g y
    rw [hval y hy.1, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2), one_smul]

/-- **The limit of conjugations**: if their one-forms converge in square mean on compact sets to a
smooth form `θ`, a subsequence converges locally in square mean to a conjugation of form `θ`. -/
theorem exists_conjugation_limit
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {U : ℕ → Set M}
    (hUo : ∀ n, IsOpen (U n)) (hU : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n)
    {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (g n) (U n))
    (hconj : ∀ n, ∀ y ∈ U n, normSq (g n y) = 1 ∧
      imQ (direction he u' y) = star (g n y) * imQ (direction he u y) * g n y)
    {θ : M → Fin 3 → ℝ} (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hlim : ∀ K, IsCompact K → Tendsto (fun n => eLpNorm
      (fun x => conjugationForm he u (g n) x - θ x) 2 ((frameVolume e).restrict K)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (g₀ : M → ℍ[ℝ]), StrictMono φ ∧ ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g₀ ∧
      (∀ x, normSq (g₀ x) = 1 ∧
        imQ (direction he u' x) = star (g₀ x) * imQ (direction he u x) * g₀ x ∧
          conjugationForm he u g₀ x = θ x) ∧
      ∀ x, ∃ O, IsOpen O ∧ x ∈ O ∧ Tendsto (fun n => eLpNorm (fun y => g (φ n) y - g₀ y) 2
        ((frameVolume e).restrict O)) atTop (𝓝 0) := by
  classical
  have := isOpenPosMeasure_frameVolume he
  choose s hs h5 using fun x : M => exists_chartRadius (I := I) x
  set B : M → Set M := fun x => chartPatch I x (extChartAt I x x) (s x)
  set W : M → Set M := fun x => chartPatch I x (extChartAt I x x) (4 * s x)
  set K : M → Set M := fun x =>
    (extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) (5 * s x)
  have hKc : ∀ x, IsCompact (K x) := fun x => isCompact_image_closedBall x (h5 x)
  have hBW : ∀ x, B x ⊆ W x := fun x => chartPatch_mono _ _ (by linarith [hs x])
  have hWK : ∀ x, W x ⊆ K x := fun x =>
    (chartPatch_mono _ _ (by linarith [hs x])).trans (chartPatch_subset_image _ _ _)
  have hxB : ∀ x, x ∈ B x := fun x => ⟨mem_extChartAt_source x, Metric.mem_ball_self (hs x)⟩
  have hBo : ∀ x, IsOpen (B x) := fun x => isOpen_chartPatch _ _ _
  choose G hG hGW using fun (x : M) (n : ℕ) =>
    show ∃ G : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (K x ⊆ U n → EqOn G (g n) (W x)) from
    if h : K x ⊆ U n then
      let ⟨G, hG, hGg⟩ := exists_extension_of_contMDiffOn x (hs x) (h5 x) (hUo n) h (hg n)
      ⟨G, hG, fun _ => hGg⟩
    else ⟨fun _ => 1, contMDiff_const, fun h' => absurd h' h⟩
  have hloc : ∀ x, ∃ c : ℕ → ℝ × ℝ, (∀ n, c n ∈ Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      ∀ (φ : ℕ → ℕ) (c₀ : ℝ × ℝ), StrictMono φ → Tendsto (c ∘ φ) atTop (𝓝 c₀) →
        ∃ g₀ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g₀ ∧
          (∀ y ∈ B x, normSq (g₀ y) = 1 ∧
            imQ (direction he u' y) = star (g₀ y) * imQ (direction he u y) * g₀ y ∧
              conjugationForm he u g₀ y = θ y) ∧
          Tendsto (fun n => eLpNorm (fun y => G x (φ n) y - g₀ y) 2
            ((frameVolume e).restrict (B x))) atTop (𝓝 0) := fun x => by
    refine exists_phaseConstants he hdir hn x (hs x)
      ((Metric.closedBall_subset_closedBall (by linarith [hs x])).trans (h5 x))
      (isOpen_chartPatch x (extChartAt I x x) (4 * s x))
      (chartPatch_mono _ _ (by linarith [hs x])) (hG x)
      ((hU _ (hKc x)).mono fun n hn' y hy => ?_) hθ
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim _ (hKc x))
        (Eventually.of_forall fun n => zero_le) ((hU _ (hKc x)).mono fun n hn' => ?_))
    · rw [hGW x n hn' hy]
      exact hconj n y (hn' (hWK x hy))
    · have hsub : chartPatch I x (extChartAt I x x) (2 * s x) ⊆ W x :=
        chartPatch_mono _ _ (by linarith [hs x])
      refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
        (eLpNorm_mono_measure _ (Measure.restrict_mono (hsub.trans (hWK x)) le_rfl))
      filter_upwards [ae_restrict_mem (isOpen_chartPatch _ _ _).measurableSet] with y hy
      rw [conjugationForm_congr (Filter.eventually_of_mem
        ((isOpen_chartPatch _ _ _).mem_nhds (hsub hy)) (hGW x n hn'))]
  choose c hc hclim using hloc
  obtain ⟨S, hSc, hScov⟩ := countable_cover_nhds_of_sigmaCompact fun x =>
    (hBo x).mem_nhds (hxB x)
  have := hSc.to_subtype
  obtain ⟨c₀, -, φ, hφ, hc₀⟩ := (isCompact_univ_pi fun _ : S =>
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ).tendsto_subseq (x := fun n (i : S) => c i n) fun n i _ => hc i n
  choose gi hgi hgi' hgit using fun i : S =>
    hclim i φ (c₀ i) hφ (tendsto_pi_nhds.1 hc₀ i)
  have hgt : ∀ i : S, Tendsto (fun n => eLpNorm (fun y => g (φ n) y - gi i y) 2
      ((frameVolume e).restrict (B i))) atTop (𝓝 0) := fun i => by
    refine (hgit i).congr' ((hφ.tendsto_atTop.eventually (hU _ (hKc i.1))).mono fun n hn' =>
      eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem (hBo i).measurableSet] with y hy
    rw [hGW i _ hn' (hBW _ hy)]
  -- the limits agree where the balls meet
  have hagree : ∀ i j : S, EqOn (gi i) (gi j) (B i ∩ B j) := by
    intro i j
    refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) ?_ ((hBo i).inter (hBo j)) (hgi i).continuous.continuousOn
      (hgi j).continuous.continuousOn
    set μ := (frameVolume e).restrict (B i ∩ B j)
    have hsum : Tendsto (fun n => eLpNorm (fun y => g (φ n) y - gi j y) 2 μ +
        eLpNorm (fun y => g (φ n) y - gi i y) 2 μ) atTop (𝓝 0) := by
      have hmono : ∀ k : S, B i ∩ B j ⊆ B k → Tendsto (fun n =>
          eLpNorm (fun y => g (φ n) y - gi k y) 2 μ) atTop (𝓝 0) := fun k hk =>
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgt k) (fun n => zero_le)
          fun n => eLpNorm_mono_measure _ (Measure.restrict_mono hk le_rfl)
      simpa using (hmono j inter_subset_right).add (hmono i inter_subset_left)
    have hle : ∀ᶠ n in atTop, eLpNorm (fun y => gi i y - gi j y) 2 μ ≤
        eLpNorm (fun y => g (φ n) y - gi j y) 2 μ + eLpNorm (fun y => g (φ n) y - gi i y) 2 μ := by
      filter_upwards [hφ.tendsto_atTop.eventually (hU _ (hKc i.1))] with n hn'
      have hsub : B i ∩ B j ⊆ U (φ n) :=
        inter_subset_left.trans ((hBW _).trans ((hWK _).trans hn'))
      have hgm : AEStronglyMeasurable (g (φ n)) μ := ((hg _).continuousOn.mono hsub
        ).aestronglyMeasurable ((hBo i).inter (hBo j)).measurableSet
      refine le_trans (le_of_eq (eLpNorm_congr_ae (ae_of_all _ fun y => ?_)))
        (eLpNorm_sub_le (f := fun y => g (φ n) y - gi j y) (g := fun y => g (φ n) y - gi i y)
          (hgm.sub (hgi j).continuous.aestronglyMeasurable)
          (hgm.sub (hgi i).continuous.aestronglyMeasurable) (by norm_num))
      show gi i y - gi j y = g (φ n) y - gi j y - (g (φ n) y - gi i y)
      abel
    have hz := nonpos_iff_eq_zero.1 (ge_of_tendsto hsum hle)
    have hd : Continuous fun y => gi i y - gi j y := (hgi i).continuous.sub (hgi j).continuous
    rw [eLpNorm_eq_zero_iff hd.aestronglyMeasurable two_ne_zero] at hz
    exact hz.mono fun y hy => sub_eq_zero.1 hy
  have hmem : ∀ y : M, ∃ i : S, y ∈ B i := fun y => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hScov.ge (mem_univ y))
    exact ⟨⟨x, hx⟩, hy⟩
  choose idx hidx using hmem
  set g₀ : M → ℍ[ℝ] := fun y => gi (idx y) y
  have heq : ∀ i : S, EqOn g₀ (gi i) (B i) := fun i y hy => hagree _ i ⟨hidx y, hy⟩
  refine ⟨φ, g₀, hφ, fun y => ((hgi (idx y)) y).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((hBo _).mem_nhds (hidx y)) (heq _)), fun y => ?_,
    fun y => ⟨B (idx y), hBo _, hidx y, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hgi' (idx y) y (hidx y)
    exact ⟨h1, h2, (conjugationForm_congr (Filter.eventually_of_mem ((hBo _).mem_nhds (hidx y))
      (heq (idx y)))).trans h3⟩
  · refine (hgt (idx y)).congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (hBo _).measurableSet] with z hz
    rw [heq _ hz]

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [BorelSpace M] in
/-- The square mean of a product by `C` at most. -/
theorem eLpNorm_mul_le_const {μ : Measure M} {a b : M → ℍ[ℝ]} {C : ℝ}
    (h : ∀ᵐ y ∂μ, ‖a y‖ ≤ C) :
    eLpNorm (fun y => ‖a y‖ * ‖b y‖) 2 μ ≤ ENNReal.ofReal C * eLpNorm b 2 μ :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul (h.mono fun y hy => by
    rw [norm_mul, norm_norm, norm_norm]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)) 2

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The one-forms of maps which carry a convergent sequence to a convergent one converge. -/
theorem tendsto_eLpNorm_conjugationForm_sub {K : Set M} (hK : IsCompact K) {U : ℕ → Set M}
    (hU : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n) {g : ℕ → M → ℍ[ℝ]} {f f' : ℕ → M → C₇}
    {F F' : M → C₇} (hF : Continuous F) (hF' : Continuous F')
    (hfm : ∀ n, AEStronglyMeasurable (f n) (frameVolume e))
    (hfm' : ∀ n, AEStronglyMeasurable (f' n) (frameVolume e))
    (himage : ∀ n, ∀ᵐ x ∂frameVolume e, x ∈ U n →
      f' n x = ((f n x).1 * g n x, (f n x).2 + conjugationForm he u (g n) x))
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - F x) 2
      ((frameVolume e).restrict K)) atTop (𝓝 0))
    (hlim' : Tendsto (fun n => eLpNorm (fun x => f' n x - F' x) 2
      ((frameVolume e).restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => conjugationForm he u (g n) x - ((F' x).2 - (F x).2)) 2
      ((frameVolume e).restrict K)) atTop (𝓝 0) := by
  have h := (hlim').add (hlim)
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => zero_le) ((hU K hK).mono fun n hn' => ?_)
  refine le_trans (eLpNorm_mono_ae (g := (fun x => ‖f' n x - F' x‖) + fun x => ‖f n x - F x‖) ?_)
    ((eLpNorm_add_le ((hfm' n).restrict.sub hF'.aestronglyMeasurable).norm
      ((hfm n).restrict.sub hF.aestronglyMeasurable).norm (by norm_num)).trans_eq
      (congrArg₂ (· + ·) (eLpNorm_norm _) (eLpNorm_norm _)))
  filter_upwards [ae_restrict_of_ae (himage n), ae_restrict_mem hK.measurableSet] with x hx hxK
  have hsplit : conjugationForm he u (g n) x - ((F' x).2 - (F x).2) =
      (f' n x - F' x).2 - (f n x - F x).2 := by
    simp only [hx (hn' hxK), Prod.snd_sub]
    abel
  rw [hsplit, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  exact (norm_sub_le _ _).trans (add_le_add (norm_snd_le _) (norm_snd_le _))

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Spinors carried by converging maps converge to the image of the limit. -/
theorem eLpNorm_spinor_sub_eq_zero {K V : Set M} (hV : IsOpen V) (hVK : V ⊆ K)
    {C : ℝ} {F F' : M → C₇} (hF : Continuous F) (hF' : Continuous F')
    (hC : ∀ y ∈ K, ‖(F y).1‖ ≤ C) {g₀ : M → ℍ[ℝ]} (hg₀ : Continuous g₀) {g : ℕ → M → ℍ[ℝ]}
    {f f' : ℕ → M → C₇} (hfm : ∀ n, AEStronglyMeasurable (f n) (frameVolume e))
    (hfm' : ∀ n, AEStronglyMeasurable (f' n) (frameVolume e))
    (hgood : ∀ᶠ n in atTop, ContinuousOn (g n) V ∧ (∀ y ∈ V, normSq (g n y) = 1) ∧
      ∀ᵐ y ∂frameVolume e, y ∈ V → (f' n y).1 = (f n y).1 * g n y)
    (hlim : Tendsto (fun n => eLpNorm (fun y => f n y - F y) 2
      ((frameVolume e).restrict V)) atTop (𝓝 0))
    (hlim' : Tendsto (fun n => eLpNorm (fun y => f' n y - F' y) 2
      ((frameVolume e).restrict V)) atTop (𝓝 0))
    (hglim : Tendsto (fun n => eLpNorm (fun y => g n y - g₀ y) 2
      ((frameVolume e).restrict V)) atTop (𝓝 0)) :
    eLpNorm (fun y => (F' y).1 - (F y).1 * g₀ y) 2 ((frameVolume e).restrict V) = 0 := by
  have hF1 : Continuous fun y => (F y).1 := continuous_fst.comp hF
  set μ := (frameVolume e).restrict V
  have hsum := (hlim'.add hlim).add
    (ENNReal.Tendsto.const_mul hglim (Or.inr (ENNReal.ofReal_ne_top (r := C))))
  simp only [mul_zero, add_zero] at hsum
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hsum (hgood.mono fun n hn' => ?_))
  obtain ⟨hgc, hg1, himage⟩ := hn'
  have hgm : AEStronglyMeasurable (g n) μ := hgc.aestronglyMeasurable hV.measurableSet
  have hA : AEStronglyMeasurable (fun y => ‖f' n y - F' y‖) μ :=
    ((hfm' _).restrict.sub hF'.aestronglyMeasurable).norm
  have hB : AEStronglyMeasurable (fun y => ‖f n y - F y‖) μ :=
    ((hfm _).restrict.sub hF.aestronglyMeasurable).norm
  have hCm : AEStronglyMeasurable (fun y => ‖(F y).1‖ * ‖g n y - g₀ y‖) μ :=
    hF1.norm.aestronglyMeasurable.mul (hgm.sub hg₀.aestronglyMeasurable).norm
  refine le_trans (eLpNorm_mono_ae (g := ((fun y => ‖f' n y - F' y‖) +
      fun y => ‖f n y - F y‖) + fun y => ‖(F y).1‖ * ‖g n y - g₀ y‖) ?_)
    ((eLpNorm_add_le (hA.add hB) hCm (by norm_num)).trans (add_le_add
      ((eLpNorm_add_le hA hB (by norm_num)).trans_eq
        (congrArg₂ (· + ·) (eLpNorm_norm _) (eLpNorm_norm _)))
      (eLpNorm_mul_le_const ((ae_restrict_mem hV.measurableSet).mono fun y hy =>
        hC y (hVK hy)))))
  filter_upwards [ae_restrict_of_ae himage, ae_restrict_mem hV.measurableSet] with y hy hyV
  have hg1' : ‖g n y‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq, ← normSq_eq_norm_mul_self,
      hg1 y hyV]
  have hsplit : (F' y).1 - (F y).1 * g₀ y = -(f' n y - F' y).1 +
      (f n y - F y).1 * g n y + (F y).1 * (g n y - g₀ y) := by
    simp only [hy hyV, Prod.fst_sub, sub_mul, mul_sub]
    abel
  rw [hsplit, Pi.add_apply, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) (norm_mul_le _ _))
  · rw [norm_neg]
    exact norm_fst_le _
  · rw [norm_mul, hg1', mul_one]
    exact norm_fst_le _

/-- **Limits of conjugate configurations are conjugate.** -/
theorem isConjugate_of_tendsto
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U : ℕ → Set M} (hUo : ∀ n, IsOpen (U n)) (hU : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n)
    {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (g n) (U n))
    (hconj : ∀ n, ∀ y ∈ U n, normSq (g n y) = 1 ∧
      imQ (direction he u' y) = star (g n y) * imQ (direction he u y) * g n y)
    {f f' : ℕ → M → C₇} {F F' : M → C₇} (hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F)
    (hF' : ContMDiff I 𝓘(ℝ, C₇) ∞ F') (hfm : ∀ n, AEStronglyMeasurable (f n) (frameVolume e))
    (hfm' : ∀ n, AEStronglyMeasurable (f' n) (frameVolume e))
    (himage : ∀ n, ∀ᵐ x ∂frameVolume e, x ∈ U n →
      f' n x = ((f n x).1 * g n x, (f n x).2 + conjugationForm he u (g n) x))
    (hlim : ∀ K, IsCompact K → Tendsto (fun n => eLpNorm (fun x => f n x - F x) 2
      ((frameVolume e).restrict K)) atTop (𝓝 0))
    (hlim' : ∀ K, IsCompact K → Tendsto (fun n => eLpNorm (fun x => f' n x - F' x) 2
      ((frameVolume e).restrict K)) atTop (𝓝 0)) :
    IsConjugate he (u, F) (u', F') := by
  have := isOpenPosMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  set π := ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (F' x).2 - (F x).2 :=
    (π.contMDiff.comp hF').sub (π.contMDiff.comp hF)
  obtain ⟨φ, g₀, hφ, hg₀, hg₀', hg₀lim⟩ := exists_conjugation_limit hdir hn hUo hU hg hconj hθ
    fun K hK => tendsto_eLpNorm_conjugationForm_sub hK hU hF.continuous hF'.continuous hfm hfm'
      himage (hlim K hK) (hlim' K hK)
  refine ⟨g₀, hg₀, fun x => (hg₀' x).1, fun x => (hg₀' x).2.1, fun x => Prod.ext ?_ ?_⟩
  swap
  · simp [(hg₀' x).2.2]
  obtain ⟨O, hO, hxO, hOlim⟩ := hg₀lim x
  obtain ⟨s, hs, h5⟩ := exists_chartRadius (I := I) x
  set K := (extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) (5 * s)
  have hK : IsCompact K := isCompact_image_closedBall x h5
  set V := O ∩ chartPatch I x (extChartAt I x x) (5 * s)
  have hV : IsOpen V := hO.inter (isOpen_chartPatch _ _ _)
  have hxV : x ∈ V := ⟨hxO, mem_extChartAt_source x, Metric.mem_ball_self (by positivity)⟩
  have hVK : V ⊆ K := inter_subset_right.trans (chartPatch_subset_image _ _ _)
  have hF1 : Continuous fun y => (F y).1 := continuous_fst.comp hF.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF1.continuousOn
  have hd : Continuous fun y => (F' y).1 - (F y).1 * g₀ y :=
    (continuous_fst.comp hF'.continuous).sub (hF1.mul hg₀.continuous)
  have hsq : ∀ {h : ℕ → M → C₇} {G : M → C₇}, Tendsto (fun n => eLpNorm (fun y => h n y - G y) 2
      ((frameVolume e).restrict K)) atTop (𝓝 0) → Tendsto (fun n => eLpNorm
        (fun y => h (φ n) y - G y) 2 ((frameVolume e).restrict V)) atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp hφ.tendsto_atTop)
      (fun n => zero_le) fun n => eLpNorm_mono_measure _ (Measure.restrict_mono hVK le_rfl)
  have hzero := eLpNorm_spinor_sub_eq_zero (f := fun n => f (φ n)) (f' := fun n => f' (φ n))
    (g := fun n => g (φ n)) hV hVK hF.continuous hF'.continuous hC hg₀.continuous
    (fun n => hfm _) (fun n => hfm' _)
    ((hφ.tendsto_atTop.eventually (hU K hK)).mono fun n hn' =>
      ⟨(hg _).continuousOn.mono (hVK.trans hn'), fun y hy => (hconj _ y (hn' (hVK hy))).1,
        (himage (φ n)).mono fun y h hy => congrArg Prod.fst (h (hn' (hVK hy)))⟩)
    (hsq (hlim K hK)) (hsq (hlim' K hK))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hOlim (fun n => zero_le)
      fun n => eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  exact sub_eq_zero.1 (Measure.eqOn_open_of_ae_eq
    ((eLpNorm_eq_zero_iff hd.aestronglyMeasurable two_ne_zero).1 hzero) hV hd.continuousOn
    continuousOn_const hxV)

/-- **Separation**: small neighbourhoods of configurations which are not conjugate are not
joined by conjugations defined on large enough open sets. -/
theorem exists_pos_eventually_not_conjugate
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {U : ℕ → Set M} (hUo : ∀ n, IsOpen (U n)) (hU : ∀ K, IsCompact K → ∀ᶠ n in atTop, K ⊆ U n)
    {F F' : M → C₇} (hF : ContMDiff I 𝓘(ℝ, C₇) ∞ F) (hF' : ContMDiff I 𝓘(ℝ, C₇) ∞ F')
    (hne : ¬IsConjugate he (u, F) (u', F')) :
    ∃ r > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ (g : M → ℍ[ℝ]) (f f' : M → C₇),
      ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ g (U n) →
      (∀ y ∈ U n, normSq (g y) = 1 ∧
        imQ (direction he u' y) = star (g y) * imQ (direction he u y) * g y) →
      AEStronglyMeasurable f (frameVolume e) → AEStronglyMeasurable f' (frameVolume e) →
      (∀ᵐ x ∂frameVolume e, x ∈ U n → f' x = ((f x).1 * g x, (f x).2 + conjugationForm he u g x)) →
      eLpNorm (fun x => f x - F x) 2 ((frameVolume e).restrict (U n)) ≤ r →
      r < eLpNorm (fun x => f' x - F' x) 2 ((frameVolume e).restrict (U n)) := by
  by_contra hcon
  push Not at hcon
  have hfreq := fun k : ℕ => hcon ((k : ℝ≥0∞) + 1)⁻¹ (by simp)
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently hfreq
  choose g f f' hg hconj hfm hfm' him hle hle' using hbad
  have hto : ∀ (h : ℕ → M → C₇) (G : M → C₇),
      (∀ k, eLpNorm (fun x => h k x - G x) 2 ((frameVolume e).restrict (U (φ k))) ≤
        ((k : ℝ≥0∞) + 1)⁻¹) → ∀ K, IsCompact K →
      Tendsto (fun k => eLpNorm (fun x => h k x - G x) 2 ((frameVolume e).restrict K)) atTop
        (𝓝 0) := fun h G hh K hK =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun k => by simp)
      (Eventually.of_forall fun k => zero_le)
      ((hφ.tendsto_atTop.eventually (hU K hK)).mono fun k hk =>
        (eLpNorm_mono_measure _ (Measure.restrict_mono hk le_rfl)).trans (hh k))
  exact hne (isConjugate_of_tendsto hu (fun k => hUo (φ k))
    (fun K hK => hφ.tendsto_atTop.eventually (hU K hK)) hg hconj hF hF' hfm hfm' him
    (hto f F hle) (hto f' F' hle'))

end SeibergWitten.Cylinder
