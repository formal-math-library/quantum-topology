/-
Regularity, decay and chart families of the holomorphic discs of a pointed diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.NICE.RegularFrame
import Canon.Lemmas.FloerAnalysis.NICE.VariationTranslate
import Canon.Lemmas.FloerAnalysis.REG.DiscAssembly
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.TR.DiagramDensity
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.RegularityOpenDiagram
import Canon.Lemmas.FloerAnalysis.TR.Transversality
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.StandardDisk

/-!
# Regular discs of a pointed diagram

The facts about single holomorphic discs that an explicit count on a diagram needs, in a form
that examples can import.

## Main results

* `FurtherTheory.FloerCount.isSmooth_and_hasExponentialEnds`: discs are smooth and decay.
* `FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs`: for a generic path discs are
  regular.
* `FurtherTheory.FloerCount.isRegularDisc_complexStructure`: a disc at the complex structure with
  a family of variations is regular.
-/

noncomputable section

open Complex Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

namespace FurtherTheory.FloerCount

/-- For every path of nearly symmetric structures, every holomorphic disc between two generators
is smooth up to the boundary away from `±i` and converges exponentially at its ends. -/
theorem isSmooth_and_hasExponentialEnds (D : PointedDiagram) (A : AnalyticData D) :
    ∀ (J : ℝ → ∀ z : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z),
      A.IsPath J → ∀ (x y : D.Generator)
        (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
          (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
          (HeegaardFloer.torus (Set.range ∘ D.lower)) (HeegaardFloer.torus (Set.range ∘ D.upper))
          x.1 y.1 φ →
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
  intro J hJ x y φ u hu
  obtain ⟨hpath, hw, -, hol⟩ := hu
  refine ⟨StripDisc.isSmoothUpToBoundary_of_stripForm
    (StripChart.contMDiffOn_closedStrip hol ?_), ?_⟩
  · rintro c (rfl | rfl) t
    · have hmem := StripDisc.stripForm_mem_of_zero hw t
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hmem
      exact StripChart.contMDiffWithinAt_edge hpath hol hG (c := 0) (ε := 1) (Or.inl ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_zero hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
    · have hmem := StripDisc.stripForm_mem_of_one hw t
      obtain ⟨G, hG⟩ := TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hmem
      exact StripChart.contMDiffWithinAt_edge hpath hol hG (c := 1) (ε := -1) (Or.inr ⟨rfl, rfl⟩)
        (StripDisc.stripForm_mem_of_one hw)
        ⟨mem_extChartAt_source _, by rw [mem_preimage, ← hG.apply_zero]; exact G.map_source hG.mem⟩
  · have hend : ∀ (z : D.Generator) (τ : ℝ), τ * τ = 1 →
        (∀ U ∈ 𝓝 z.1, ∃ R, MapsTo (fun p => stripForm u (p.1, τ * p.2)) (halfStrip R) U) →
        ConvergesExponentially 𝓘(ℝ, Fin D.d → ℂ) (fun p => stripForm u (p.1, τ * p.2)) z.1 := by
      intro z τ hτ hlim
      obtain ⟨G, form, κ, hGa, hGb, hself, hfa, hfb, hκ, htame⟩ :=
        TorusChart.exists_straightening_generator A.toNearlySymmetricData hJ z
      refine StripChart.convergesExponentially_end hpath hol hGb hGa ?_ (fun v w => ?_) hfb hfa hκ
        htame hτ (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw) hlim
      · rw [Submodule.disjoint_def]
        intro v hre him
        funext k
        exact Complex.ext (TorusChart.coordRe_eq_zero_iff.1 hre k)
          (TorusChart.coordIm_eq_zero_iff.1 him k)
      · have h := hself (v + w)
        simp only [map_add, add_apply, hself v, hself w] at h
        linarith
    refine ⟨?_, ?_⟩
    · have h := hend x (-1) (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_bot hw hU
      simpa using h
    · have h := hend y 1 (by norm_num) fun U hU => by
        simpa using StripDisc.exists_mapsTo_halfStrip_top hw hU
      simpa using h

variable {D : PointedDiagram} (A : AnalyticData D)

/-- All discs of all paths are smooth up to the boundary with exponential ends. -/
theorem hasSmoothDiscs : TR.HasSmoothDiscs A := fun x y J v hv =>
  isSmooth_and_hasExponentialEnds D A J.1 J.2 x y (Quot.mk _ ⟨v, hv.1⟩) v
    ⟨J.2.1, hv.1, rfl, hv.2⟩

/-- Every holomorphic disc between two generators is a section of some chart family. -/
theorem hasDiscCharts (p : ℝ≥0∞) [Fact (1 ≤ p)] : TR.HasDiscCharts A p := fun J x y u hu => by
  obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y J u hu
  exact GLUA.exists_sectionChart_diagram A p J x y hu.1 hsm hends

/-- A property that follows from the regularity of every non-constant disc holds for a generic
path. -/
theorem holdsForGenericPath_regularDiscs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p)
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : ∀ J : A.PathsOf,
      (∀ x y u, TR.IsDisc A J x y u → (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) → P J.1) :
    A.HoldsForGenericPath P :=
  TR.holdsForGenericPath_isRegularDisc (hasSmoothDiscs A)
    (TR.hasOpenRegularity hp hp' hindex (hasSmoothDiscs A))
    (TR.hasNullSingularDirections hp hp' (hasDiscCharts A p) hindex (hasSmoothDiscs A)) hP

/-- A holomorphic disc between two generators for the complex structure of the symmetric product
that has a family of variations is regular. -/
theorem isRegularDisc_complexStructure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : TR.HasDiscIndex A p)
    {x y : D.Generator} {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A ⟨_, A.isPath_complexStructurePath⟩ x y u)
    {W : ℂ → (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    (hW : NICE.IsVariationFamily (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u W) :
    TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  set J₀ : A.PathsOf := ⟨_, A.isPath_complexStructurePath⟩
  obtain ⟨Φ, Ψ, V, O, ρ, R, h, ξ, hξ⟩ := hasDiscCharts A p J₀ x y u hu
  obtain ⟨hfred, -⟩ := hindex J₀ x y u hu Φ Ψ V O ρ R h ξ hξ
  obtain ⟨hsm, hends⟩ := isSmooth_and_hasExponentialEnds D A J₀.1 J₀.2 x y
    (Quot.mk _ ⟨u, hu.1⟩) u ⟨J₀.2.1, hu.1, rfl, hu.2⟩
  exact NICE.isRegularDisc_of_isVariationFamily hp hp' h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J₀) J₀.2.1 hu.1 hu.2 hsm hends hξ
    hfred.isClosed_range hW

end FurtherTheory.FloerCount
