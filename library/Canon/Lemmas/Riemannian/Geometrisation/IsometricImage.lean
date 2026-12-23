/-
Volumes of isometric images and of comparable metrics, and normalisation of the scalar bound.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.ScaleMetric

/-!
# Volumes of isometric images

* `Riemannian.volumeMeasure_image_eq_of_isometricOn`: an embedding that is isometric on an open
  set keeps the volumes of its measurable subsets.
* `Riemannian.volumeMeasure_le_of_inner_le_sq`: on a closed manifold `g' ≤ C² g` multiplies
  volumes by at most `Cⁿ`.
* `Riemannian.exists_le_scal_volume_lt_of_almost`: metrics whose scalar curvature is almost at
  least `a < 0` and whose volume is almost at most `V₁ < V` give one with scalar curvature at
  least `a` and volume less than `V`.
-/

open Bundle Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin n)) H]
  [IsManifold (𝓡 n) ∞ H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {Φ : OpenPartialHomeomorph H M}

/-- Where the embedding is isometric, the transported volume measure of the target agrees with
that of the domain on each compact set. -/
theorem restrict_map_volumeMeasure_eq_of_isCompact [T2Space H]
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source)
    (hiso : ∀ x ∈ Φ.source, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {K : Set H} (hK : IsCompact K) (hKΦ : K ⊆ Φ.source) :
    (((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm).restrict K =
      (Riemannian.volumeMeasure g).restrict K := by
  obtain ⟨ι, _, s, hs, hcover, hloc⟩ := exists_pieces_of_isCompact (g := g) (h := h) hΦ hK hKΦ
  have hpiece : ∀ i A, MeasurableSet A → A ⊆ s i →
      (((Riemannian.volumeMeasure h).restrict Φ.target).map Φ.symm).restrict K A =
        (Riemannian.volumeMeasure g).restrict K A := by
    intro i A hA hAs
    obtain ⟨e, he, P, hP, hPW, h1, h2⟩ := hloc i A hA hAs
    rw [h1, h2]
    refine setLIntegral_congr_fun hP fun y hy => congrArg gramDensity ?_
    ext u v
    exact hiso _ (hPW hy).2 _ _
  exact le_antisymm (Global.measure_le_of_cover hs hcover fun i A hA hAs => (hpiece i A hA hAs).le)
    (Global.measure_le_of_cover hs hcover fun i A hA hAs => (hpiece i A hA hAs).ge)

/-- **Isometric images keep the volume.** A smooth embedding that pulls `h` back to `g` on an open
set takes each measurable subset of it to a set of the same volume. -/
theorem volumeMeasure_image_eq_of_isometricOn [T2Space H] [SecondCountableTopology H]
    (hΦ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source) {O : Set H} (hO : IsOpen O) (hOΦ : O ⊆ Φ.source)
    (hiso : ∀ x ∈ O, ∀ v w, h.inner (Φ x) (mfderiv (𝓡 n) (𝓡 n) Φ x v)
      (mfderiv (𝓡 n) (𝓡 n) Φ x w) = g.inner x v w)
    {S : Set H} (hS : MeasurableSet S) (hSO : S ⊆ O) :
    Riemannian.volumeMeasure h (Φ '' S) = Riemannian.volumeMeasure g S := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  set Ψ := Φ.restrOpen O hO
  have hsrc : Ψ.source = O := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right.2 hOΦ]
  have hsm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ψ Ψ.source := by
    rw [hsrc]
    exact hΦ.mono hOΦ
  choose C hC hxC hCO using fun x : O => exists_compact_subset hO x.2
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => interior (C x))
    fun x => isOpen_interior
  have hcov : O ⊆ ⋃ x ∈ t, C x := fun x hx => by
    have hmem : x ∈ ⋃ y ∈ t, interior (C y) := by
      rw [ht]
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hxC ⟨x, hx⟩⟩
    exact iUnion₂_mono (fun y _ => interior_subset) hmem
  have heq : (((Riemannian.volumeMeasure h).restrict Ψ.target).map Ψ.symm).restrict
      (⋃ x ∈ t, C x) = (Riemannian.volumeMeasure g).restrict (⋃ x ∈ t, C x) :=
    (Measure.restrict_biUnion_congr htc).2 fun x _ =>
      restrict_map_volumeMeasure_eq_of_isCompact hsm (fun y hy => hiso y (hsrc ▸ hy)) (hC x)
        (hsrc.symm ▸ hCO x)
  have := congrArg (fun μ : Measure H => μ S) heq
  simp only [Measure.restrict_apply hS, inter_eq_left.2 (hSO.trans hcov)] at this
  rwa [map_restrict_volumeMeasure_apply hS (hsrc.symm ▸ hSO)] at this

/-- **Comparable metrics have comparable volumes.** On a closed manifold, `g' ≤ C² g` gives
`vol_{g'} ≤ Cⁿ vol_g` on every measurable set. -/
theorem volumeMeasure_le_of_inner_le_sq [CompactSpace M]
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ (x : M) (v : TangentSpace (𝓡 n) x), g₂.inner x v v ≤ C ^ 2 * g₁.inner x v v) :
    Riemannian.volumeMeasure g₂ ≤ ENNReal.ofReal C ^ n • Riemannian.volumeMeasure g₁ := by
  have := Global.map_restrict_volumeMeasure_le (g := g₁) (h := g₂)
    (Φ := OpenPartialHomeomorph.refl M) (sq_nonneg C) contMDiffOn_id fun x _ v => by
      rw [Global.comapForm_apply, OpenPartialHomeomorph.refl_apply, mfderiv_id]
      exact hle x v
  simpa [Real.sqrt_sq hC, ENNReal.ofReal_pow hC] using this

omit [MeasurableSpace H] [BorelSpace H] in
/-- **Normalisation.** If for every `ε > 0` there is a metric with `R ≥ a - ε`, `a < 0`, of volume
at most `V₁ + ε`, and `V₁ < V`, then there is one with `R ≥ a` of volume less than `V`. -/
theorem exists_le_scal_volume_lt_of_almost {a V₁ V : ℝ} (ha : a < 0) (hV : V₁ < V)
    (halmost : ∀ ε > 0, ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), (∀ y, a - ε ≤ Global.scal g' y) ∧
        (Riemannian.volumeMeasure g').real univ ≤ V₁ + ε) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), (∀ y, a ≤ Global.scal g' y) ∧
        (Riemannian.volumeMeasure g').real univ < V := by
  have ht : Tendsto (fun ε : ℝ => √((a - ε) / a) ^ n * (V₁ + ε)) (𝓝 0) (𝓝 V₁) := by
    have hc : Continuous (fun ε : ℝ => √((a - ε) / a) ^ n * (V₁ + ε)) := by fun_prop
    simpa [ha.ne] using hc.tendsto 0
  obtain ⟨ε, hε, hεlt⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
    ((ht.eventually (gt_mem_nhds hV)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨g', hscal, hvol⟩ := halmost ε hε
  have hc : 0 < (a - ε) / a := div_pos_of_neg_of_neg (by linarith [mem_Ioi.1 hε]) ha
  refine ⟨scaleMetric g' ((a - ε) / a), fun y => ?_, ?_⟩
  · rw [Global.scal_scaleMetric hc, le_inv_mul_iff₀ hc, div_mul_cancel₀ _ ha.ne]
    exact hscal y
  · rw [volumeMeasure_scaleMetric hc, measureReal_def, Measure.smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
    exact (mul_le_mul_of_nonneg_left hvol (by positivity)).trans_lt hεlt

end Riemannian
