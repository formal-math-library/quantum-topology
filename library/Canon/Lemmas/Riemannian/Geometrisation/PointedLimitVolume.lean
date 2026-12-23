/-
Volume and compactness of pointed limits.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.ClosedLimit
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Geometrisation.PointedEmbeddings

/-!
# Volume and compactness of pointed limits

* `Riemannian.IsChartPointedLimit.volumeMeasure_univ_le`: the volume of a pointed limit is at most
  the
  limit of the volumes.
* `Riemannian.IsChartPointedLimit.exists_diffeomorph`: a compact pointed limit is diffeomorphic to
  the
  manifold.
* `Riemannian.IsChartPointedLimit.exists_hasConstantCurvature`: so if it has constant curvature, the
  manifold has a metric of this curvature.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.IsChartPointedLimit

variable {κ : Type*} {n : ℕ} {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {x : ℕ → M}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)} {p : H}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
  {ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}

/-- **The volume of a pointed limit** is at most the limit of the volumes. -/
theorem volumeMeasure_univ_le (h : IsChartPointedLimit gM x g p e ψ) [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace M] [BorelSpace M] {V : ℝ}
    (hvol : ∀ ε > 0, ∀ᶠ i in atTop,
      Riemannian.volumeMeasure (gM i) univ ≤ ENNReal.ofReal (V + ε)) :
    Riemannian.volumeMeasure g univ ≤ ENNReal.ofReal V := by
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) H
  let K : CompactExhaustion H := CompactExhaustion.choice H
  rw [← K.iUnion_eq, Monotone.measure_iUnion fun a b hab => K.subset hab]
  refine iSup_le fun m => ?_
  obtain ⟨F, U, -, hKU, hF, hiso, -, -⟩ := h.exists_embeddings (K.isCompact m)
  have hkey : ∀ c ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal c ^ n * Riemannian.volumeMeasure g (K m) ≤ ENNReal.ofReal (V + (1 - c)) := by
    intro c hc
    obtain ⟨i, ⟨Φ, hΦ, hΦs, hΦc, -⟩, hi, hiV⟩ :=
      (hF.and ((hiso (1 - c ^ 2) (by nlinarith [hc.1, hc.2])).and
        (hvol (1 - c) (by linarith [hc.2])))).exists
    refine ((mul_volumeMeasure_le_image (g := g) (h := gM i) hΦc hc.1.le (fun y hy v => ?_)
      (K.isCompact m) (hΦs ▸ hKU)).trans (measure_mono (subset_univ _))).trans hiV
    have h1 := (hi y (hΦs ▸ hy) v).1
    rw [show 1 - (1 - c ^ 2) = c ^ 2 by ring] at h1
    exact h1.trans_eq (by rw [← hΦ]; rfl)
  have hl : Tendsto (fun c : ℝ => ENNReal.ofReal c ^ n * Riemannian.volumeMeasure g (K m))
      (𝓝[<] 1) (𝓝 (ENNReal.ofReal 1 ^ n * Riemannian.volumeMeasure g (K m))) :=
    ENNReal.Tendsto.mul_const ((ENNReal.Tendsto.pow ((ENNReal.continuous_ofReal.tendsto 1).mono_left
      nhdsWithin_le_nhds))) (Or.inl (by simp))
  have hr : Tendsto (fun c : ℝ => ENNReal.ofReal (V + (1 - c))) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (V + (1 - 1)))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.add (continuous_const.sub continuous_id))
      ).tendsto 1).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hl hr (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hkey)
  simpa using this

/-- A compact pointed limit maps, from some index on, diffeomorphically onto the manifold. -/
theorem exists_diffeomorph (h : IsChartPointedLimit gM x g p e ψ) [CompactSpace H]
    [PreconnectedSpace M] :
    Nonempty (H ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  obtain ⟨F, U, -, hU, hF, -, -, -⟩ := h.exists_embeddings isCompact_univ
  obtain ⟨i, Φ, hΦ, hΦs, hΦc, hΦc'⟩ := hF.exists
  have hu : Φ.source = univ := hΦs.trans (univ_subset_iff.1 hU)
  have : Nonempty H := ⟨p⟩
  obtain ⟨Ψ, -⟩ := Manifold.exists_diffeomorph_of_injective_immersion (f := Φ)
    (contMDiffOn_univ.1 (hu ▸ hΦc)) (injOn_univ.1 (hu ▸ Φ.injOn)) fun y =>
      (OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
        ⟨hΦc.mdifferentiableOn (by simp), hΦc'.mdifferentiableOn (by simp)⟩ (hu ▸ mem_univ y))
  exact ⟨Ψ⟩

/-- **Compact pointed limits of constant curvature** give the manifold a metric of this
curvature. -/
theorem exists_hasConstantCurvature (h : IsChartPointedLimit gM x g p e ψ) [CompactSpace H]
    [PreconnectedSpace M] {k : ℝ} (hg : HasConstantCurvature g k) :
    ∃ g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x), HasConstantCurvature g' k := by
  obtain ⟨Φ⟩ := h.exists_diffeomorph
  obtain ⟨g', hg'⟩ := exists_metric_isIsometry g Φ.symm
  exact ⟨g', hg'.hasConstantCurvature_iff.2 hg⟩

end Riemannian.IsChartPointedLimit
