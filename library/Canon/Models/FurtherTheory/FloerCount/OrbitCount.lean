/-
An odd count for a class with one embedded bigon and no flat domain below it.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.NICE.RegularModel
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Models.FurtherTheory.FloerCount.Parity

/-!
# The count of a class with one embedded bigon

If a class of index one is the only one with its domain, this domain is an embedded bigon off the
basepoints and has no flat domain below it, then for a generic path the class has an odd number of
discs up to translation.

## Main results

* `FurtherTheory.FloerCount.exists_unparametrizedModuli_eq_singleton`: one disc at the complex
  structure.
* `FurtherTheory.FloerCount.holdsForGenericPath_odd_of_bigonModel`: the odd count.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

namespace FurtherTheory.FloerCount

open FloerAnalysis.NICE in
/-- **At the complex structure an embedded bigon has one disc** up to translation, and it is
regular. -/
theorem exists_unparametrizedModuli_eq_singleton {D : PointedDiagram} (A : AnalyticData D)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (huniq : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f → ψ = φ)
    (M : BigonModel ((Cells.cellPair D).circles false) ((Cells.cellPair D).circles true) x.1 y.1)
    (hf₁ : ∀ q ∈ (Cells.cellPair D).off, q ∈ M.chart.param '' Metric.ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ (Cells.cellPair D).off,
      q ∉ M.chart.param '' Metric.closedBall 0 1 → f q = 0) :
    ∃ O, unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ)
        (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ = {O} ∧
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
          (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
        TR.IsRegularDisc p (complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d))
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v := by
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  set J₀ : A.PathsOf := ⟨_, A.isPath_complexStructurePath⟩
  obtain ⟨u, hW, hu, -, hone, g, hg, hpts⟩ := exists_singleton_bigon M
    (isClosed_circles (Cells.cellPair D) false) (isClosed_circles (Cells.cellPair D) true)
    (pairwise_disjoint_circles (Cells.cellPair D) false)
    (pairwise_disjoint_circles (Cells.cellPair D) true) (Cells.cellPair D).dense_off hf₁ hf₀
  obtain ⟨hsm, hends⟩ := isSmooth_and_hasExponentialEnds D A J₀.1 J₀.2 x y
    (Quot.mk _ ⟨u, hW⟩) u ⟨J₀.2.1, hW, rfl, hu⟩
  obtain ⟨W, hvar⟩ := exists_isVariationFamily_bigon D.isCurveFamily_lower
    D.isCurveFamily_upper M hg hpts hsm hends
  -- the translates of the model disc are all the discs of the class at the complex structure
  have hφ : unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ = {{v | IsTranslate u v}} := by
    refine Eq.trans ?_ hone
    exact Subset.antisymm (subset_biUnion_of_mem (u := fun ψ => unparametrizedModuli
        𝓘(ℝ, Fin D.d → ℂ) J₀.1 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ) hf)
      (iUnion₂_subset fun ψ hψ => (huniq ψ hψ) ▸ subset_rfl)
  refine ⟨_, hφ, fun v hv => ?_⟩
  have horb : {w | IsTranslate v w} ∈ ({{w | IsTranslate u w}} : Set (Set _)) :=
    hφ ▸ ⟨v, hv, rfl⟩
  obtain ⟨hdisc, -⟩ := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := J₀)).1 hv
  have hvv : v ∈ {w | IsTranslate v w} := by
    simpa [translate_eq_comp_diskShift, diskShift_zero] using GLUB.isTranslate_translate 0 v
  obtain ⟨W', hW'⟩ := hvar.exists_of_isTranslate
    (show v ∈ {w | IsTranslate u w} from (mem_singleton_iff.1 horb) ▸ hvv)
  exact isRegularDisc_complexStructure A hp hp' hindex hdisc hW'

open FloerAnalysis.NICE in
/-- **An embedded bigon without flat domains below it is counted oddly** for a generic path. -/
theorem holdsForGenericPath_odd_of_bigonModel {D : PointedDiagram} (A : AnalyticData D)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (huniq : ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f → ψ = φ)
    (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q)
    (hf0 : ∀ m, f (D.w m) = 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hflat : Cells.HasNoFlatDomainsBelow D f)
    (M : BigonModel ((Cells.cellPair D).circles false) ((Cells.cellPair D).circles true) x.1 y.1)
    (hf₁ : ∀ q ∈ (Cells.cellPair D).off, q ∈ M.chart.param '' Metric.ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ (Cells.cellPair D).off,
      q ∉ M.chart.param '' Metric.closedBall 0 1 → f q = 0) :
    A.HoldsForGenericPath fun J =>
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite ∧
      Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hindex : TR.HasDiscIndex A 3 := TR.hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  obtain ⟨O, hφ, hreg₀⟩ := exists_unparametrizedModuli_eq_singleton A hp hp' hf huniq M hf₁ hf₀
  refine holdsForGenericPath_regularDiscs A hp hp' hindex fun J hG => ?_
  have hregJ : ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      TR.IsRegularDisc 3 J.1 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v :=
    fun v hv => by
      obtain ⟨hdisc, hcls⟩ := TR.mem_moduliSpace_iff_isDisc.1 hv
      exact hG x y v hdisc (CPT.not_forall_eq_of_isMaslovIndex_one
        (fun ν hν => (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
          D.isCurveFamily_upper D.crosses φ).unique hν hμ) hdisc.1 hcls)
  obtain ⟨hfin, -, hmod⟩ := finite_and_ncard_mod_two_eq_of_below A hp hp' J.1 _ J.2
    A.isPath_complexStructurePath x y φ hflat hf hf0 hpos hμ hregJ hreg₀
  refine ⟨hfin, ?_⟩
  rw [Nat.odd_iff, hmod, hφ, ncard_singleton]

end FurtherTheory.FloerCount
