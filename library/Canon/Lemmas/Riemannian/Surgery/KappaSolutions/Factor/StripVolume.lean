/-
The volume of the strips over the sets of a level.
-/
import Canon.Lemmas.Manifold.LevelBoxes
import Canon.Lemmas.Riemannian.Coordinate.LineProduct
import Canon.Lemmas.Riemannian.Global.ImageVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.LevelLines
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.HausdorffVolume
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The volume of a strip

Let `φ` split a real factor off the distance, with projection `P`, and let about every point of
the level `c` a box show the metric as the product of the metric of the level with a line.  Then
the points over a set `A` of the level at which `φ` lies in an interval have at most the volume
of `A` times the length of the interval.

* `Riemannian.volumeMeasure_boxStrip_le`: over a set in one box.
* `Riemannian.volumeMeasure_strip_le`: over every measurable set, for every interval.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ}

/-- The standard coordinates on the product with a line preserve Lebesgue measure. -/
theorem Coord.measurePreserving_snocEquiv_symm :
    MeasurePreserving (Coord.snocEquiv n).symm (volume : Measure (Space (n + 1)))
      ((volume : Measure (Space n)).prod volume) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have h3 : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) (Measure.prod volume volume) :=
    Measure.measurePreserving_swap
  have h4 :=
    (PiLp.volume_preserving_toLp (Fin n)).prod (MeasurePreserving.id (volume : Measure ℝ))
  refine (h4.comp (h3.comp (h2.comp h1))).congr (Coord.snocEquiv n).symm.continuous.measurable
    (Filter.Eventually.of_forall fun x => ?_)
  refine Prod.ext ?_ ?_
  · ext i
    simp [Coord.snocEquiv, MeasurableEquiv.piFinSuccAbove, Fin.init]
  · simp [Coord.snocEquiv, MeasurableEquiv.piFinSuccAbove]

/-- The density of a product with a line is that of the factor. -/
theorem gramDensity_lineProduct (h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (w : Space (n + 1)) :
    gramDensity (lineProduct (Coord.snocEquiv n) h w) =
      gramDensity (h ((Coord.snocEquiv n).symm w).1) := by
  unfold gramDensity
  refine congrArg (fun d => ENNReal.ofReal √d) ?_
  have hv : ∀ i : Fin (n + 1), (EuclideanSpace.single i (1 : ℝ)) = Coord.vec i := fun i => rfl
  rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  simp [hv, lineProduct_apply]
  congr 1
  ext i j
  simp

variable {M : Type*} [MetricSpace M] [ChartedSpace (Space (n + 1)) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (Space (n + 1))
    (fun x : M => TangentSpace (𝓡 (n + 1)) x)}
  {φ : M → ℝ} {P : M → M} {c : ℝ}
  [ChartedSpace (Space n) {x // φ x = c}] [IsManifold (𝓡 n) ∞ {x // φ x = c}]
  {gS : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : {x // φ x = c} => TangentSpace (𝓡 n) x)}

/-- **The strip over a set in one box.** -/
theorem volumeMeasure_boxStrip_le
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x) :=
        ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 (n + 1)) x y = ENNReal.ofReal (dist x y))
    (hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2)
    {r : ℝ} {B : OpenPartialHomeomorph (Space n × ℝ) M} (hB : Manifold.IsLevelBox φ c B)
    (hsrc : B.source = Metric.ball 0 r ×ˢ Ioo (-r) r) {e : OpenPartialHomeomorph M (Space (n + 1))}
    (he : e ∈ atlas (Space (n + 1)) M) (hBe : B.target ⊆ e.source)
    (hs : ContDiffOn ℝ ∞ (e ∘ B) B.source)
    {es : OpenPartialHomeomorph {x // φ x = c} (Space n)}
    (hes : es ∈ atlas (Space n) {x // φ x = c}) (htgt : es.target = Metric.ball 0 r)
    (hsymm : ∀ z ∈ Metric.ball 0 r, (es.symm z : M) = B (z, 0))
    (hprod : ∀ p ∈ B.source, ∀ a b σ τ, chartMetric g.inner e (e (B p))
        (fderiv ℝ (e ∘ B) p (a, σ)) (fderiv ℝ (e ∘ B) p (b, τ)) =
      chartMetric gS.inner es p.1 a b + σ * τ)
    {A : Set {x // φ x = c}} (hA : MeasurableSet A) (hAs : A ⊆ es.source) {I : Set ℝ}
    (hI : MeasurableSet I) (hIr : I ⊆ Ioo (-r) r) :
    Riemannian.volumeMeasure g {x | (∃ y ∈ A, P x = P (y : M)) ∧ φ x - c ∈ I} ≤
      volume I * Riemannian.volumeMeasure gS A := by
  set L := Coord.snocEquiv n
  set S : Set (Space n) := es '' A with hS
  have hSm : MeasurableSet S := by
    rw [hS, es.image_eq_target_inter_inv_preimage hAs, inter_comm]
    exact measurableSet_symm_preimage_inter_target hA es
  have hSs : S ⊆ Metric.ball 0 r := fun z ⟨a, ha, haz⟩ => htgt ▸ haz ▸ es.map_source (hAs ha)
  have hSI : S ×ˢ I ⊆ B.source := hsrc ▸ prod_mono hSs hIr
  -- the strip lies in the box
  have hsub : {x | (∃ y ∈ A, P x = P (y : M)) ∧ φ x - c ∈ I} ⊆
      (B ∘ L.symm) '' (L.symm ⁻¹' (S ×ˢ I)) := by
    rintro x ⟨⟨y, hy, hxy⟩, hxI⟩
    have hmem : (es y, φ x - c) ∈ S ×ˢ I := ⟨mem_image_of_mem _ hy, hxI⟩
    refine ⟨L (es y, φ x - c), by simpa using hmem, ?_⟩
    simp only [Function.comp_apply, L.symm_apply_apply]
    refine eq_of_proj_eq hsq (by rw [hB.apply_eq _ (hSI hmem)]; ring) ?_
    rw [hxy, proj_eq_of_box hd hsq he hsrc hB.apply_eq hBe hs
      (fun p hp => by simpa using hprod p hp 0 0 1 1) (hSI hmem),
      ← hsymm _ (hSs hmem.1), es.left_inv (hAs hy)]
  set W : Set (Space (n + 1)) := L.symm ⁻¹' B.source
  have hW : IsOpen W := B.open_source.preimage L.symm.continuous
  have hφW : ContMDiffOn (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (B ∘ L.symm) W :=
    hB.smooth.comp L.symm.contDiff.contMDiff.contMDiffOn fun w hw => hw
  have hG : ∀ w ∈ W, ∀ a b, g.inner ((B ∘ L.symm) w)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (B ∘ L.symm) w a)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (B ∘ L.symm) w b) =
        lineProduct L (chartMetric gS.inner es) w a b := by
    intro w hw a b
    have hwe : B (L.symm w) ∈ e.source := hBe (B.map_source hw)
    have key : ∀ v : Space (n + 1), mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e (B (L.symm w))
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (B ∘ L.symm) w v) =
        fderiv ℝ (e ∘ B) (L.symm w) (L.symm v) := fun v => by
      have h1 := mfderiv_comp w (mdifferentiableAt_atlas (I := 𝓡 (n + 1)) he hwe)
        ((hφW.contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h1
      refine (congrArg (fun T : Space (n + 1) →L[ℝ] Space (n + 1) => T v) h1).symm.trans ?_
      exact congrArg (fun T : Space (n + 1) →L[ℝ] Space (n + 1) => T v) (HasFDerivAt.comp
        (g := e ∘ B) (f := L.symm) w ((hs.contDiffAt (B.open_source.mem_nhds hw)).differentiableAt
          (by simp)).hasFDerivAt L.symm.hasFDerivAt).fderiv
    show g.inner (B (L.symm w)) _ _ = _
    rw [← chartMetric_apply_mfderiv g he hwe]
    exact (congrArg₂ (fun u v => chartMetric g.inner e (e (B (L.symm w))) u v) (key a)
      (key b)).trans ((hprod _ hw _ _ _ _).trans (lineProduct_apply L a b).symm)
  have hf : ContinuousOn (fun z => gramDensity (chartMetric gS.inner es z)) (Metric.ball 0 r) := by
    have hm := (isMetricOn_chartMetric gS hes).contDiffOn.continuousOn
    rw [htgt] at hm
    exact ENNReal.continuous_ofReal.comp_continuousOn <| Real.continuous_sqrt.comp_continuousOn <|
      continuous_id.matrix_det.comp_continuousOn <| continuousOn_pi.2 fun i =>
        continuousOn_pi.2 fun j => (hm.clm_apply continuousOn_const).clm_apply continuousOn_const
  refine (measure_mono hsub).trans_eq ?_
  rw [volumeMeasure_image_eq_lintegral_gramDensity hW hφW hG
    (L.symm.continuous.measurable (hSm.prod hI)) (preimage_mono hSI)
    ((B.injOn.mono hSI).comp L.symm.injective.injOn fun w hw => hw),
    volumeMeasure_apply_of_subset_source hes hA hAs]
  simp only [L, gramDensity_lineProduct, chartVolumeDensity_eq]
  rw [(Coord.measurePreserving_snocEquiv_symm (n := n)).setLIntegral_comp_preimage_emb
      L.symm.toHomeomorph.measurableEmbedding
      (fun p : Space n × ℝ => gramDensity (chartMetric gS.inner es p.1)) (S ×ˢ I),
    ← Measure.prod_restrict, lintegral_prod _
      ((hf.mono hSs).aemeasurable hSm).comp_fst]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [lintegral_mul_const'' _ ((hf.mono hSs).aemeasurable hSm), mul_comm]

/-- **The strip over a set of the level** has at most the product of the volume and the length. -/
theorem volumeMeasure_strip_le [SecondCountableTopology M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x) :=
        ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 (n + 1)) x y = ENNReal.ofReal (dist x y))
    (hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, φ y = u ∧ P y = P x)
    (hbox : ∀ x : {x // φ x = c}, ∃ r > 0, ∃ B : OpenPartialHomeomorph (Space n × ℝ) M,
      ∃ e ∈ atlas (Space (n + 1)) M, ∃ es ∈ atlas (Space n) {x // φ x = c},
        Manifold.IsLevelBox φ c B ∧ B.source = Metric.ball 0 r ×ˢ Ioo (-r) r ∧ B.target ⊆ e.source ∧
        ContDiffOn ℝ ∞ (e ∘ B) B.source ∧ x ∈ es.source ∧ es.target = Metric.ball 0 r ∧
        (∀ z ∈ Metric.ball 0 r, (es.symm z : M) = B (z, 0)) ∧
        ∀ p ∈ B.source, ∀ a b σ τ, chartMetric g.inner e (e (B p))
            (fderiv ℝ (e ∘ B) p (a, σ)) (fderiv ℝ (e ∘ B) p (b, τ)) =
          chartMetric gS.inner es p.1 a b + σ * τ)
    {A : Set {x // φ x = c}} (hA : MeasurableSet A) (a b : ℝ) :
    Riemannian.volumeMeasure g {x | (∃ y ∈ A, P x = P (y : M)) ∧ φ x ∈ Ico a b} ≤
      ENNReal.ofReal (b - a) * Riemannian.volumeMeasure gS A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  choose r hr B e he es hes hB hsrc hBe hs hx htgt hsymm hprod using hbox
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => (es x).source)
    fun x => (es x).open_source
  have hcov : ⋃ x ∈ t, (es x).source = univ := by
    rw [ht]
    exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨s, rfl⟩ := htc.exists_eq_range (nonempty_iff_ne_empty.2 fun h => by
    simp [h, eq_univ_iff_forall] at hcov
    exact hcov x₀.1 x₀.2)
  set D : ℕ → Set {x // φ x = c} := disjointed fun k => A ∩ (es (s k)).source with hD
  have hDm : ∀ k, MeasurableSet (D k) := fun k =>
    MeasurableSet.disjointed (fun k => hA.inter (es (s k)).open_source.measurableSet) k
  have hDs : ∀ k, D k ⊆ (es (s k)).source := fun k =>
    (disjointed_subset _ k).trans inter_subset_right
  have hDA : ⋃ k, D k = A := by
    rw [hD, iUnion_disjointed, ← inter_iUnion, ← biUnion_range (g := fun x => (es x).source),
      hcov, inter_univ]
  set St : Set {x // φ x = c} → Set ℝ → Set M :=
    fun A I => {x | (∃ y ∈ A, P x = P (y : M)) ∧ φ x ∈ I}
  -- translations along the factor preserve volume
  obtain ⟨β, -, -, hβ⟩ := exists_volumeMeasure_eq_mul_hausdorffMeasure g fun x y => by
    rw [hd, edist_dist]
  have hshort : ∀ k a b, b - a ≤ r (s k) →
      Riemannian.volumeMeasure g (St (D k) (Ico a b)) ≤
        ENNReal.ofReal (b - a) * Riemannian.volumeMeasure gS (D k) := by
    intro k a b hab
    obtain ⟨T, hT⟩ := exists_translation hsq hsurj (a - c)
    have hsub : St (D k) (Ico a b) ⊆
        T '' {x | (∃ y ∈ D k, P x = P (y : M)) ∧ φ x - c ∈ Ico 0 (b - a)} := by
      rintro x ⟨⟨y, hy, hxy⟩, hxI⟩
      refine ⟨T.symm x, ⟨⟨y, hy, ?_⟩, ?_⟩, T.apply_symm_apply x⟩
      · rw [← hxy, ← (hT (T.symm x)).2, T.apply_symm_apply]
      · have := (hT (T.symm x)).1
        rw [T.apply_symm_apply] at this
        constructor <;> linarith [hxI.1, hxI.2]
    refine (measure_mono hsub).trans ?_
    rw [hβ, T.hausdorffMeasure_image, ← hβ]
    refine (volumeMeasure_boxStrip_le hd hsq (hB _) (hsrc _) (he _) (hBe _) (hs _) (hes _)
      (htgt _) (hsymm _) (hprod _) (hDm k) (hDs k) measurableSet_Ico fun u hu => ?_).trans_eq
        (by rw [Real.volume_Ico, sub_zero])
    exact ⟨(neg_lt_zero.2 (hr _)).trans_le hu.1, hu.2.trans_le hab⟩
  have hlong : ∀ k (N : ℕ) a b, b - a ≤ (N + 1) * r (s k) →
      Riemannian.volumeMeasure g (St (D k) (Ico a b)) ≤
        ENNReal.ofReal (b - a) * Riemannian.volumeMeasure gS (D k) := by
    intro k N
    induction N with
    | zero => exact fun a b h => hshort k a b (by simpa using h)
    | succ N ih =>
      intro a b h
      rcases le_or_gt (b - a) (r (s k)) with h' | h'
      · exact hshort k a b h'
      have h0 := hr (s k)
      have hsub : St (D k) (Ico a b) ⊆
          St (D k) (Ico a (a + r (s k))) ∪ St (D k) (Ico (a + r (s k)) b) :=
        fun x ⟨hxy, hxI⟩ => (lt_or_ge (φ x) (a + r (s k))).imp
          (fun hlt => ⟨hxy, hxI.1, hlt⟩) fun hge => ⟨hxy, hge, hxI.2⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add (hshort k a _ (by linarith))
        (ih _ b (by push_cast at h; linarith))).trans_eq ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      ring_nf
  calc Riemannian.volumeMeasure g (St A (Ico a b))
      ≤ Riemannian.volumeMeasure g (⋃ k, St (D k) (Ico a b)) := measure_mono fun x hx => by
        obtain ⟨⟨y, hy, hxy⟩, hxI⟩ := hx
        rw [← hDA] at hy
        obtain ⟨k, hk⟩ := mem_iUnion.1 hy
        exact mem_iUnion.2 ⟨k, ⟨y, hk, hxy⟩, hxI⟩
    _ ≤ ∑' k, ENNReal.ofReal (b - a) * Riemannian.volumeMeasure gS (D k) :=
        (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun k => by
          obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / r (s k))
          refine hlong k N a b ?_
          rw [div_le_iff₀ (hr _)] at hN
          linarith [hr (s k)])
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed _) hDm, hDA]

end Riemannian
