/-
Positivity, energy and chains of the holomorphic discs of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramDirichlet
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Models.FurtherTheory.FloerCount.Discs

/-!
# Energy of the discs of a pointed diagram

## Main results

* `FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le`: domains of discs
  are non-negative and the energy of the discs of one class is bounded.
* `FurtherTheory.FloerCount.hasChainSubseq`: sequences of discs of bounded energy have chain
  subsequences.
-/

noncomputable section

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

attribute [local instance 10000] NormedField.toNormedCommRing

namespace FurtherTheory.FloerCount

/-- The domain of every disc is non-negative, a disc with zero domain is constant, and the energy
of the discs of one class is bounded. -/
theorem exists_metric_forall_domain_nonneg_and_energy_le (D : PointedDiagram) :
    ∃ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p,
      ∀ (A : AnalyticData D)
        (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
        A.IsPath J → ∀ (x y : D.Generator)
          (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
            (HeegaardFloer.torus (Set.range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
          (∀ u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
              (HeegaardFloer.torus (Set.range ∘ D.lower))
              (HeegaardFloer.torus (Set.range ∘ D.upper)) x y φ,
            ∃ f : D.Surface → ℤ, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
              (∀ p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ j, Set.range (D.upper j), 0 ≤ f p) ∧
              ((∀ p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ j, Set.range (D.upper j), f p = 0) →
                ∀ z, u z = x)) ∧
            ∃ C : NNReal, ∀ u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
                (HeegaardFloer.torus (Set.range ∘ D.lower))
                (HeegaardFloer.torus (Set.range ∘ D.upper)) x y φ,
              ∀ v : ℂ → SymmetricProductSpace D.Surface D.d,
                (∀ z : Metric.closedBall (0 : ℂ) 1, v z = u z) →
                energy G (Metric.ball 0 1) v ≤ C := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) := by
    refine ⟨?_⟩
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  refine ⟨G, fun A J hJ x y φ => ?_⟩
  obtain ⟨-, ⟨hBfin, hBoff, hdata⟩, -⟩ := A.exists_isNearlySymmetric
  have ha : ∀ k, IsClosed ((Set.range ∘ D.lower) k) := fun k =>
    (isCompact_range (D.lower_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hb : ∀ k, IsClosed ((Set.range ∘ D.upper) k) := fun k =>
    (isCompact_range (D.upper_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hN : IsChartNull (⋃ k, (Set.range ∘ D.lower) k ∪ (Set.range ∘ D.upper) k) := by
    rw [iUnion_union_distrib]
    exact (isChartNull_iUnion fun k => isChartNull_range
      (D.lower_isSmoothEmbedding k).contMDiff).union
        (isChartNull_iUnion fun k => isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)
  obtain ⟨C, hC⟩ := exists_energy_le_mul G ha hb hN A.meetsEveryRegion hdata hJ
  have hbound : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) x y φ, ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
    intro u hu M hM
    obtain ⟨hsm, hends⟩ := isSmooth_and_hasExponentialEnds D A J hJ x y φ u hu
    exact hC x y φ u hu (EN.energy_ball_ne_top hsm hends) M hM
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨f, hf, hf0⟩ :=
      exists_nonneg_isDomain ha hb A.meetsEveryRegion hdata.1 hdata.2.2.1 hJ.2.1 hu
    refine ⟨f, hf, hf0, fun hzero => eq_of_mem_moduliSpace_of_energy_eq_zero G hu ?_⟩
    refine le_antisymm ((hbound u hu 0 fun z hz n hn => ?_).trans_eq (by simp)) zero_le
    have hz' : z ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper) := fun h =>
      Set.disjoint_left.1 hBoff hz (by rw [iUnion_union_distrib]; exact h)
    rw [(hf z hz' n).1 hn, hzero z hz']
    simp
  · obtain ⟨M, hM⟩ := exists_natCast_bound hBfin hBoff φ
    refine ⟨C * M, fun u hu v hv => ?_⟩
    rw [energy_congr_of_eqOn G isOpen_ball (v := diskExtension u) fun z hz => by
      rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
      exact hv ⟨z, ball_subset_closedBall hz⟩]
    exact (hbound u hu M hM).trans_eq (by simp)

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **Compactness for discs of a diagram.**  A sequence of holomorphic discs of `w`-free classes
between two generators with bounded Dirichlet integrals has a chain subsequence. -/
theorem hasChainSubseq (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, htame⟩ := exists_forall_sum_sq_le_taming_of_path A.metric hV hdiag hg hJ
  choose _ hW hφ hhol using hu
  have hsm := fun n => (isSmooth_and_hasExponentialEnds D A J hJ x y (φ n) (u n)
    ⟨hJ.1, hW n, hφ n, hhol n⟩).1
  have hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u n)) w‖ ^ 2) ≤ ENNReal.ofReal η := fun η hη => by
    obtain ⟨r, hr, h⟩ := A.exists_small_energy_stripForm T.contMDiff hC₁ hη
    exact ⟨r, hr, fun n z hz s hs => h J hJ (fun t ht p hp a b hab => (htame t ht p hp a b hab).2)
      x.1 y.1 (φ n) (hfree n) (u n) ⟨hJ.1, hW n, hφ n, hhol n⟩ (hsm n) z hz s hs⟩
  have hB' : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal (max B 0) :=
    fun n => (hB n).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))
  obtain ⟨C, hC⟩ := A.exists_isBoundedStrip hJ T hW hhol hsm hsmall hB'
  exact hasChainSubseq_of_isBoundedStrip T (fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz')
    (A.sq_apply_of_isPath hJ) (fun q hq => A.isTamedCorner_of_isPath hJ hq) (le_max_right B 0) hW hC

/-- The Dirichlet integrals of the discs of one class are bounded. -/
theorem exists_dirichletIntegral_le (hJ : A.IsPath J) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    ∃ B : ℝ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le D
  obtain ⟨B, hB⟩ := exists_forall_dirichletIntegral_le_of_finite (G := G) he (J := J)
    (Set.finite_singleton φ) fun ψ hψ => hψ ▸ (hG A J hJ x y φ).2
  exact ⟨B, fun u hu => hB φ rfl u hu⟩

end FurtherTheory.FloerCount
