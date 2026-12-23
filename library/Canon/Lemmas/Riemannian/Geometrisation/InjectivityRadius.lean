/-
Cheeger's lemma: volume and bounded geometry bound the injectivity radius from below.
-/
import Canon.Lemmas.Riemannian.Flat.Volume
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityRadius.Orbit
import Canon.Lemmas.Riemannian.Global.LocalComparison

/-!
# The injectivity radius from a lower bound on the volume

Let `F` be a map of the ball of radius `R` in `ℝⁿ` into a Riemannian manifold, such as an
exponential map within the conjugate radius, that pulls the metric back to one within the factor
`2` of the inner product and with Christoffel symbols at most `K`.  If the image of the ball of
radius `2 r`, `8 r ≤ R`, has volume at least `v`, then `F` is injective on a ball whose radius
depends on `n`, `R`, `r`, `v` and `K` only.  This is Cheeger's lemma.

* `Riemannian.isBranched_of_pullback`: such a map is a branched isometric immersion.
* `Riemannian.exists_injOn_partition`: the ball cut into pieces with injective map.
* `Riemannian.mul_volumeMeasure_le`: points with `N` preimages have volume at most a constant
  over `N`.
* `Riemannian.volume_le_mul_volumeMeasure`: images with at most `N` preimages of each point have
  volume at least a constant over `N`.
* `Riemannian.exists_injOn_radius`: Cheeger's lemma.
-/

open Set Filter Metric MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {F : Space n → M} {G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {R : ℝ}

/-- **A map pulling the metric back to a metric near the inner product is branched.** -/
theorem isBranched_of_pullback (hF : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F (Metric.ball 0 R))
    (hG : IsMetricOn G (Metric.ball 0 R))
    (hpull : ∀ y ∈ Metric.ball (0 : Space n) R, ∀ u v, G y u v =
      g.inner (F y) (mfderiv (𝓡 n) (𝓡 n) F y u) (mfderiv (𝓡 n) (𝓡 n) F y v))
    (hlo : ∀ y ∈ Metric.ball (0 : Space n) R, ∀ v, ‖v‖ ^ 2 ≤ 2 * G y v v)
    (hhi : ∀ y ∈ Metric.ball (0 : Space n) R, ∀ v, G y v v ≤ 2 * ‖v‖ ^ 2) : IsBranched F G R := by
  have hV : ∀ e : OpenPartialHomeomorph M (Space n), IsOpen (Metric.ball 0 R ∩ F ⁻¹' e.source) :=
    fun e => hF.continuousOn.isOpen_inter_preimage Metric.isOpen_ball e.open_source
  have hsm : ∀ e ∈ atlas (Space n) M,
      ContDiffOn ℝ ∞ (e ∘ F) (Metric.ball 0 R ∩ F ⁻¹' e.source) := fun e he =>
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he)).comp (hF.mono inter_subset_left) inter_subset_right)
  have hkey : ∀ e ∈ atlas (Space n) M, ∀ w ∈ Metric.ball 0 R ∩ F ⁻¹' e.source, ∀ u v,
      G w u v = chartMetric g.inner e ((e ∘ F) w) (fderiv ℝ (e ∘ F) w u)
        (fderiv ℝ (e ∘ F) w v) := by
    intro e he w hw u v
    rw [hpull w hw.1, ← chartMetric_apply_mfderiv g he hw.2]
    have hc : fderiv ℝ (e ∘ F) w =
        (mfderiv (𝓡 n) (𝓡 n) e (F w)).comp (mfderiv (𝓡 n) (𝓡 n) F w) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp w (mdifferentiableAt_atlas he hw.2)
        ((hF.contMDiffAt (Metric.isOpen_ball.mem_nhds hw.1)).mdifferentiableAt (by simp))
    rw [hc]
    rfl
  have hequiv : ∀ e ∈ atlas (Space n) M, ∀ w ∈ Metric.ball 0 R ∩ F ⁻¹' e.source,
      ∃ A : Space n ≃L[ℝ] Space n, HasFDerivAt (e ∘ F) (A : Space n →L[ℝ] Space n) w := by
    intro e he w hw
    set L := fderiv ℝ (e ∘ F) w
    have hinj : Function.Injective L := fun u u' huu => sub_eq_zero.1 <| by
      by_contra hne
      have h1 := hG.pos w hw.1 _ hne
      rw [hkey e he w hw, map_sub, huu, sub_self] at h1
      simp at h1
    set A := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,
      LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
    refine ⟨A, ?_⟩
    rw [show (A : Space n →L[ℝ] Space n) = L from ContinuousLinearMap.ext fun _ => rfl]
    exact (((hsm e he).contDiffAt ((hV e).mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨hG, IsLocalHomeomorph.mk _ fun y => ?_, fun a ha b hb hab => ?_, hlo, hhi⟩
  · have he := chart_mem_atlas (Space n) (F y)
    set e := chartAt (Space n) (F y)
    have hy : (y : Space n) ∈ Metric.ball 0 R ∩ F ⁻¹' e.source :=
      ⟨y.2, mem_chart_source (Space n) (F y)⟩
    obtain ⟨A, hA⟩ := hequiv e he _ hy
    have hc := (hsm e he).contDiffAt ((hV e).mem_nhds hy)
    let φ := (hc.toOpenPartialHomeomorph (e ∘ F) hA (by simp)).restrOpen _ (hV e)
    have : Nonempty (Metric.ball (0 : Space n) R) := ⟨y⟩
    refine ⟨(Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans
      (φ.trans e.symm), ?_, fun z hz => ?_⟩
    · refine ⟨mem_univ _, ⟨hc.mem_toOpenPartialHomeomorph_source hA (by simp), hy⟩, ?_⟩
      exact e.map_source hy.2
    · exact (e.left_inv hz.2.1.2.2).symm
  · have he := chart_mem_atlas (Space n) (F b)
    set e := chartAt (Space n) (F b)
    have hbV : b ∈ Metric.ball 0 R ∩ F ⁻¹' e.source := ⟨hb, mem_chart_source (Space n) (F b)⟩
    have haV : a ∈ Metric.ball 0 R ∩ F ⁻¹' e.source := ⟨ha, show F a ∈ e.source by rw [hab]; exact hbV.2⟩
    obtain ⟨A, hA⟩ := hequiv e he b hbV
    have hc := (hsm e he).contDiffAt ((hV e).mem_nhds hbV)
    let φ := (hc.toOpenPartialHomeomorph (e ∘ F) hA (by simp)).restrOpen _ (hV e)
    have hbφ : b ∈ φ.source := ⟨hc.mem_toOpenPartialHomeomorph_source hA (by simp), hbV⟩
    have hfa : (e ∘ F) a = φ b := congrArg e hab
    set T : Space n → Space n := fun z => φ.symm (e (F z))
    have hTa : T a = b := (congrArg φ.symm hfa).trans (φ.left_inv hbφ)
    have hnear : ∀ᶠ z in 𝓝 a, z ∈ Metric.ball 0 R ∩ F ⁻¹' e.source ∧ (e ∘ F) z ∈ φ.target :=
      ((hV e).eventually_mem haV).and ((((hsm e he).continuousOn.continuousAt
        ((hV e).mem_nhds haV))).eventually_mem (φ.open_target.mem_nhds
          (by rw [hfa]; exact φ.map_source hbφ)))
    have hT : ∀ z, z ∈ Metric.ball 0 R ∩ F ⁻¹' e.source ∧ (e ∘ F) z ∈ φ.target →
        T z ∈ Metric.ball 0 R ∩ F ⁻¹' e.source ∧ (e ∘ F) (T z) = (e ∘ F) z ∧ ContDiffAt ℝ ∞ T z := by
      intro z hz
      have hm := φ.map_target hz.2
      obtain ⟨B, hB⟩ := hequiv e he (T z) hm.2
      exact ⟨hm.2, φ.right_inv hz.2,
        (φ.contDiffAt_symm hz.2 hB ((hsm e he).contDiffAt ((hV e).mem_nhds hm.2))).comp z
          ((hsm e he).contDiffAt ((hV e).mem_nhds hz.1))⟩
    refine ⟨T, hTa, hnear.eventually_nhds.mono fun z hz => ?_⟩
    obtain ⟨hTz, hfT, hTc⟩ := hT z hz.self_of_nhds
    refine ⟨e.injOn hTz.2 hz.self_of_nhds.1.2 hfT, hTc, ?_⟩
    filter_upwards [hz.eventually_nhds] with w hw
    intro u v
    obtain ⟨hTw, hfw, hTwc⟩ := hT w hw.self_of_nhds
    have hd : fderiv ℝ (e ∘ F) w = (fderiv ℝ (e ∘ F) (T w)).comp (fderiv ℝ T w) := by
      rw [← fderiv_comp w (((hsm e he).contDiffAt ((hV e).mem_nhds hTw)).differentiableAt
        (by simp)) (hTwc.differentiableAt (by simp))]
      exact (Filter.EventuallyEq.fderiv_eq (f := (e ∘ F) ∘ T) (f₁ := e ∘ F)
        (hw.mono fun x hx => (hT x hx).2.1.symm))
    rw [hkey e he w hw.self_of_nhds.1, hkey e he (T w) hTw, hd, hfw]
    rfl

variable [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **A ball cut into sheets.** The ball of radius `s ≤ R` is cut into countably many Borel pieces
on which the map is injective and changes volumes by at most the factor `√2 ^ n`. -/
theorem exists_injOn_partition (h : IsBranched F G R)
    (hF : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F (Metric.ball 0 R))
    (hpull : ∀ y ∈ Metric.ball (0 : Space n) R, ∀ u v, G y u v =
      g.inner (F y) (mfderiv (𝓡 n) (𝓡 n) F y u) (mfderiv (𝓡 n) (𝓡 n) F y v))
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    ∃ P : ℕ → Set (Space n), (∀ k, MeasurableSet (P k)) ∧ Pairwise (Function.onFun Disjoint P) ∧
      (⋃ k, P k) = Metric.ball 0 s ∧ (∀ k, InjOn F (P k)) ∧
      (∀ k, MeasurableSet (F '' P k)) ∧
      ∀ k, Riemannian.volumeMeasure g (F '' P k) ≤ ENNReal.ofReal (√2 ^ n) * volume (P k) ∧
        volume (P k) ≤ ENNReal.ofReal (√2 ^ n) * Riemannian.volumeMeasure g (F '' P k) := by
  have hsub : Metric.ball (0 : Space n) s ⊆ Metric.ball 0 R := Metric.ball_subset_ball hsR
  choose V hV hVR hVinj using fun y : Metric.ball (0 : Space n) s => h.exists_injOn (hsub y.2)
  set U : Metric.ball (0 : Space n) s → Set (Space n) := fun y =>
    interior (V y) ∩ (Metric.ball 0 R ∩ F ⁻¹' (chartAt (Space n) (F y)).source)
  have hU : ∀ y, IsOpen (U y) := fun y => isOpen_interior.inter
    (hF.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (chartAt _ _).open_source)
  have hyU : ∀ y, (y : Space n) ∈ U y := fun y =>
    ⟨mem_interior_iff_mem_nhds.2 (hV y), hsub y.2, mem_chart_source (Space n) (F y)⟩
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  have hcov : ∀ y ∈ Metric.ball (0 : Space n) s, y ∈ ⋃ x ∈ t, U x := fun y hy => by
    rw [ht]
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
  obtain ⟨y₀, hy₀, -⟩ := mem_iUnion₂.1 (hcov 0 (Metric.mem_ball_self hs))
  obtain ⟨b, rfl⟩ := htc.exists_eq_range ⟨y₀, hy₀⟩
  let P : ℕ → Set (Space n) := fun k => disjointed (fun k => U (b k)) k ∩ Metric.ball 0 s
  have hP : ∀ k, MeasurableSet (P k) := fun k =>
    (MeasurableSet.disjointed (fun k => (hU (b k)).measurableSet) k).inter
      Metric.isOpen_ball.measurableSet
  have hPU : ∀ k, P k ⊆ U (b k) := fun k => inter_subset_left.trans (disjointed_subset _ k)
  have hPR : ∀ k, P k ⊆ Metric.ball 0 R := fun k y hy => (hPU k hy).2.1
  have hPinj : ∀ k, InjOn F (P k) := fun k =>
    (hVinj (b k)).mono fun y hy => interior_subset (hPU k hy).1
  have hm : ∀ k, MeasurableSet (F '' P k) := fun k =>
    (hP k).image_of_continuousOn_injOn (hF.continuousOn.mono (hPR k)) (hPinj k)
  refine ⟨P, hP, fun i j hij => (disjoint_disjointed _ hij).mono inter_subset_left inter_subset_left,
    ?_, hPinj, hm, fun k => ?_⟩
  · rw [← iUnion_inter, iUnion_disjointed]
    exact inter_eq_right.2 fun y hy => by simpa using hcov y hy
  have he := chart_mem_atlas (Space n) (F (b k))
  have hmaps : MapsTo F (P k) (chartAt (Space n) (F (b k))).source := fun y hy =>
    (hPU k hy).2.2
  obtain ⟨-, hint⟩ := lintegral_gramDensity_eq_of_subset (g := g) Metric.isOpen_ball hF
    (fun y hy u v => (hpull y hy u v).symm) he (hP k) (hPR k) (hPinj k) hmaps
  have hI : IsMetricOn (fun _ : Space n =>
      (innerSL ℝ : Space n →L[ℝ] Space n →L[ℝ] ℝ)) univ :=
    ⟨isOpen_univ, contDiffOn_const, fun _ a b => real_inner_comm b a,
      fun _ _ a ha => real_inner_self_pos.2 ha⟩
  rw [volumeMeasure_apply_of_subset_source he (hm k) hmaps.image_subset, ← image_comp, ← hint]
  refine ⟨(setLIntegral_mono measurable_const fun y hy => ?_).trans_eq (setLIntegral_const _ _),
    ?_⟩
  · refine (Global.gramDensity_le_ofReal_mul (c := 2) hI (mem_univ y)
      (fun a b => h.isMetricOn.symm y a b) zero_le_two
      (fun a => by nlinarith [h.le_apply y (hPR k hy) a]) (fun a => ?_)).trans_eq ?_
    · refine (h.apply_le y (hPR k hy) a).trans_eq ?_
      show 2 * ‖a‖ ^ 2 = 2 * ⟪a, a⟫
      rw [real_inner_self_eq_norm_sq]
    · rw [Flat.gramDensity_innerSL, mul_one]
  · rw [← setLIntegral_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hP k) fun y hy => ?_
    rw [← Flat.gramDensity_innerSL (n := n)]
    exact Global.gramDensity_le_ofReal_mul (c := 2) (P := innerSL ℝ) h.isMetricOn (hPR k hy)
      (fun a b => real_inner_comm b a) zero_le_two (fun a => (real_inner_self_nonneg : 0 ≤ ⟪a, a⟫))
      fun a => by
        show ⟪a, a⟫ ≤ 2 * G y a a
        rw [real_inner_self_eq_norm_sq]
        exact h.le_apply y (hPR k hy) a

/-- **Points with many preimages have small volume.** -/
theorem mul_volumeMeasure_le (h : IsBranched F G R)
    (hF : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F (Metric.ball 0 R))
    (hpull : ∀ y ∈ Metric.ball (0 : Space n) R, ∀ u v, G y u v =
      g.inner (F y) (mfderiv (𝓡 n) (𝓡 n) F y u) (mfderiv (𝓡 n) (𝓡 n) F y v))
    {S : Set M} {N : ℕ}
    (hN : ∀ q ∈ S, ∃ f : Fin N → Space n, Function.Injective f ∧
      ∀ i, f i ∈ Metric.ball 0 R ∧ F (f i) = q) :
    (N : ℝ≥0∞) * Riemannian.volumeMeasure g S ≤
      ENNReal.ofReal (√2 ^ n) * volume (Metric.ball (0 : Space n) R) := by
  rcases le_or_gt R 0 with hR | hR
  · rcases Nat.eq_zero_or_pos N with rfl | hN0
    · simp
    have hSe : S = ∅ := eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨f, -, hf⟩ := hN q hq
      simpa [Metric.ball_eq_empty.2 hR] using (hf ⟨0, hN0⟩).1
    simp [hSe]
  obtain ⟨P, hP, hdisj, hPR, hPinj, hm, hvol⟩ := exists_injOn_partition h hF hpull hR le_rfl
  classical
  calc (N : ℝ≥0∞) * Riemannian.volumeMeasure g S
      = ∫⁻ _q in S, (N : ℝ≥0∞) ∂Riemannian.volumeMeasure g := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ q in S, ∑' k, (F '' P k).indicator 1 q ∂Riemannian.volumeMeasure g := by
        refine setLIntegral_mono (Measurable.tsum fun k =>
          measurable_one.indicator (hm k)) fun q hq => ?_
        obtain ⟨f, hf, hfF⟩ := hN q hq
        choose j hj using fun i => mem_iUnion.1 (hPR.symm ▸ (hfF i).1)
        have hjinj : Function.Injective j := fun i i' he => hf (hPinj (j i) (hj i)
          (by rw [he]; exact hj i') ((hfF i).2.trans (hfF i').2.symm))
        calc (N : ℝ≥0∞) = ∑ k ∈ Finset.univ.image j, (F '' P k).indicator 1 q := by
              rw [Finset.sum_image fun i _ i' _ e => hjinj e,
                Finset.sum_congr rfl fun i _ => indicator_of_mem
                  (show q ∈ F '' P (j i) from ⟨f i, hj i, (hfF i).2⟩) (1 : M → ℝ≥0∞)]
              simp
          _ ≤ _ := ENNReal.sum_le_tsum _
    _ ≤ ∫⁻ q, ∑' k, (F '' P k).indicator 1 q ∂Riemannian.volumeMeasure g :=
        setLIntegral_le_lintegral _ _
    _ = ∑' k, Riemannian.volumeMeasure g (F '' P k) := by
        rw [lintegral_tsum fun k => (measurable_one.indicator (hm k)).aemeasurable]
        exact tsum_congr fun k => lintegral_indicator_one (hm k)
    _ ≤ ∑' k, ENNReal.ofReal (√2 ^ n) * volume (P k) :=
        ENNReal.tsum_le_tsum fun k => (hvol k).1
    _ = _ := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hdisj hP, hPR]

/-- **Balls with few preimages of each point have large images.** -/
theorem volume_le_mul_volumeMeasure (h : IsBranched F G R)
    (hF : ContMDiffOn (𝓡 n) (𝓡 n) ∞ F (Metric.ball 0 R))
    (hpull : ∀ y ∈ Metric.ball (0 : Space n) R, ∀ u v, G y u v =
      g.inner (F y) (mfderiv (𝓡 n) (𝓡 n) F y u) (mfderiv (𝓡 n) (𝓡 n) F y v))
    {s : ℝ} (hs : 0 < s) (hsR : s ≤ R) {N : ℕ}
    (hN : ∀ t : Finset (Space n), ↑t ⊆ Metric.ball (0 : Space n) s →
      (∀ a ∈ t, ∀ b ∈ t, F a = F b) → t.card ≤ N) :
    volume (Metric.ball (0 : Space n) s) ≤
      ENNReal.ofReal (√2 ^ n) * N * Riemannian.volumeMeasure g (F '' Metric.ball 0 s) := by
  obtain ⟨P, hP, hdisj, hPs, hPinj, hm, hvol⟩ := exists_injOn_partition h hF hpull hs hsR
  classical
  have hsub : ∀ k, P k ⊆ Metric.ball 0 s := fun k => hPs ▸ subset_iUnion P k
  have hcount : ∀ q, ∑' k, (F '' P k).indicator (1 : M → ℝ≥0∞) q ≤
      (⋃ k, F '' P k).indicator (fun _ => (N : ℝ≥0∞)) q := by
    intro q
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun K => ?_
    rw [← Finset.sum_filter_of_ne (p := fun k => q ∈ F '' P k) fun k _ hk =>
        mem_of_indicator_ne_zero hk,
      Finset.sum_congr rfl fun k hk => indicator_of_mem (Finset.mem_filter.1 hk).2 _]
    rcases (K.filter fun k => q ∈ F '' P k).eq_empty_or_nonempty with he | ⟨k₀, hk₀⟩
    · rw [he, Finset.sum_empty]
      exact zero_le
    rw [indicator_of_mem (mem_iUnion.2 ⟨k₀, (Finset.mem_filter.1 hk₀).2⟩)]
    simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    choose! z hz hzq using fun k (hk : k ∈ K.filter fun k => q ∈ F '' P k) =>
      (Finset.mem_filter.1 hk).2
    rw [← Finset.card_image_of_injOn (f := z) fun i hi j hj he => by_contra fun hne =>
      disjoint_left.1 (hdisj hne) (hz i hi) (he ▸ hz j hj)]
    refine hN _ ?_ ?_
    · rw [Finset.coe_image]
      rintro _ ⟨k, hk, rfl⟩
      exact hsub k (hz k hk)
    · intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
      rw [hzq i hi, hzq j hj]
  have hU : (⋃ k, F '' P k) = F '' Metric.ball 0 s := by rw [← image_iUnion, hPs]
  calc volume (Metric.ball (0 : Space n) s) = ∑' k, volume (P k) := by
        rw [← measure_iUnion hdisj hP, hPs]
    _ ≤ ∑' k, ENNReal.ofReal (√2 ^ n) * Riemannian.volumeMeasure g (F '' P k) :=
        ENNReal.tsum_le_tsum fun k => (hvol k).2
    _ = ENNReal.ofReal (√2 ^ n) *
        ∫⁻ q, ∑' k, (F '' P k).indicator 1 q ∂Riemannian.volumeMeasure g := by
        rw [ENNReal.tsum_mul_left,
          lintegral_tsum fun k => (measurable_one.indicator (hm k)).aemeasurable]
        exact congrArg _ (tsum_congr fun k => (lintegral_indicator_one (hm k)).symm)
    _ ≤ ENNReal.ofReal (√2 ^ n) *
        ∫⁻ q, (⋃ k, F '' P k).indicator (fun _ => (N : ℝ≥0∞)) q ∂Riemannian.volumeMeasure g :=
        mul_le_mul_right (lintegral_mono hcount) _
    _ = _ := by rw [lintegral_indicator_const (MeasurableSet.iUnion hm), hU, mul_assoc]

omit M [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M] g F G R
  [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **Cheeger's lemma.** A map of the ball of radius `R` that pulls the metric back to one within
the factor `2` of the inner product, with Christoffel symbols at most `K`, is injective on a ball
of a radius that depends only on the dimension, `R`, `r`, `K` and a lower bound `v` of the volume
of the image of the ball of radius `2 r`. -/
theorem exists_injOn_radius (n : ℕ) {R r v : ℝ} (K : ℝ) (hr : 0 < r) (hrR : 8 * r ≤ R)
    (hv : 0 < v) :
    ∃ ι > 0, ι ≤ r ∧ ∀ (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace (Space n) M]
      [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
      (F : Space n → M) (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ),
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ F (Metric.ball 0 R) → IsMetricOn G (Metric.ball 0 R) →
      (∀ y ∈ Metric.ball (0 : Space n) R, ∀ a b, G y a b =
        g.inner (F y) (mfderiv (𝓡 n) (𝓡 n) F y a) (mfderiv (𝓡 n) (𝓡 n) F y b)) →
      (∀ y ∈ Metric.ball (0 : Space n) R, ∀ a, ‖a‖ ^ 2 ≤ 2 * G y a a ∧ G y a a ≤ 2 * ‖a‖ ^ 2) →
      (∀ y ∈ Metric.ball (0 : Space n) R, ∀ a, ‖christoffel G y a a‖ ≤ K * ‖a‖ ^ 2) →
      ENNReal.ofReal v ≤ Riemannian.volumeMeasure g (F '' Metric.ball 0 (2 * r)) →
      InjOn F (Metric.ball 0 ι) := by
  set c := √2 ^ n * (volume (Metric.ball (0 : Space n) R)).toReal
  set N := ⌊c / v⌋₊ + 1
  have hN : c < N * v := (div_lt_iff₀ hv).1 (by
    simpa [N] using Nat.lt_floor_add_one (c / v))
  have hN0 : (0 : ℝ) < N := by positivity
  set K' := max K 0
  set ι := min (r / (32 * (N : ℝ) ^ 2)) (1 / (4800 * (N : ℝ) ^ 2 * (K' + 1)))
  have hK' : 0 ≤ K' := le_max_right _ _
  have hι : 0 < ι := lt_min (by positivity) (by positivity)
  have h1 : 32 * (N : ℝ) ^ 2 * ι ≤ r := (le_div_iff₀' (by positivity)).1 (min_le_left _ _)
  have h2 : 4800 * (N : ℝ) ^ 2 * (K' + 1) * ι ≤ 1 :=
    (le_div_iff₀' (by positivity)).1 (min_le_right _ _)
  have hιr : ι ≤ r := le_trans (le_mul_of_one_le_left hι.le
    (by nlinarith [show (1 : ℝ) ≤ N from Nat.one_le_cast.2 (Nat.succ_le_succ (Nat.zero_le _))])) h1
  refine ⟨ι, hι, hιr, fun M _ _ _ _ _ _ g F G hF hG hpull hbd hK hvol => ?_⟩
  have h := isBranched_of_pullback hF hG hpull (fun y hy a => (hbd y hy a).1)
    (fun y hy a => (hbd y hy a).2)
  intro a ha b hb hab
  by_contra hne
  have hsub : Metric.ball (0 : Space n) (2 * r) ⊆ Metric.ball 0 R := Metric.ball_subset_ball (by linarith)
  have key := (mul_le_mul_right hvol (N : ℝ≥0∞)).trans
    (mul_volumeMeasure_le h hF hpull (N := N) (by
      rintro _ ⟨y, hy, rfl⟩
      refine h.exists_preimages (fun z hz w => (hK z hz w).trans
        (mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg _))) hK' hrR h1 ?_
        (mem_ball_zero_iff.1 ha) (mem_ball_zero_iff.1 hb) hne hab (mem_ball_zero_iff.1 hy).le
      nlinarith [mul_nonneg (sq_nonneg (N : ℝ)) hι.le]))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le,
    ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  linarith

end Riemannian
