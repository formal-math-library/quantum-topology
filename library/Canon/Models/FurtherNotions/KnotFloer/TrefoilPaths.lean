/-
Generic paths of every triple on the diagram of the trefoil are regular.
-/
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex
import Canon.Models.FurtherTheory.TrefoilDiagram.Tau
import Canon.Models.FurtherNotions.KnotFloer.LensSigns

/-!
# Regular paths on the diagram of the trefoil

For every marked set, open set and metric a generic path on the diagram of the right-handed trefoil
cuts out the moduli spaces of index one transversally and counts both lenses oddly.

## Main results

* `FurtherNotions.KnotFloer.holdsForGenericPath_isRegularPath`: generic paths are regular.
-/

noncomputable section

namespace FurtherNotions.KnotFloer

open Complex Metric Set HeegaardFloer FloerAnalysis FurtherTheory FurtherTheory.TrefoilDiagram
open scoped Manifold ContDiff Real

/-- Off the region of the second basepoint the only non-negative domain of non-positive index is
zero. -/
theorem hasNoFlatDomainsBelow_of_mem {p : AngleTorus}
    (hp : p ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) zPoint)
    (f₀ : AngleTorus → ℤ) :
    Cells.HasNoFlatDomainsBelow (diagramAt p (connectedComponentIn_subset _ _ hp)) f₀ := by
  intro x y ψ g μ hg hw hpos _ hμ hμ0
  obtain ⟨i, hi⟩ := gen_bijective.2 x
  obtain ⟨j, hj⟩ := gen_bijective.2 y
  change gen i = x at hi
  change gen j = y at hj
  subst hi hj
  have hμ' : μ = height i - height j := by
    exact_mod_cast hμ.trans ((diagramAt p _).maslovIndex_eq_measures (gen i) (gen j)
      ((isMaslovIndex_iff ψ _).2 rfl) hg).symm
  obtain ⟨h1, h2, -⟩ := domain_markedPoints hg
  have h2' : g zPoint = 0 := (hg.eq_of_mem_connectedComponentIn
    (fun k => (diagram.isClosed_circles k).1) (fun k => (diagram.isClosed_circles k).2)
    (mem_offCurves_of_mem_markedPoints (Or.inr (Or.inl rfl))) hp).symm.trans (hw 0)
  have h1' := hpos wPoint (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp_all [height]
  exact ⟨fun q hq => domain_eq_zero hg hij hq, by rw [hij]⟩

/-- For a generic path the lens of the first basepoint has an odd number of discs. -/
theorem holdsForGenericPath_odd_pointedClass {p : AngleTorus}
    (hp : p ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) zPoint)
    (A : AnalyticData (diagramAt p (connectedComponentIn_subset _ _ hp))) :
    A.HoldsForGenericPath fun J =>
      Odd (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen 0).1 pointedClass).ncard := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens abs_one lens_one_I
  obtain ⟨M, hball, hclosed⟩ := exists_lensModel abs_one lens_one_I hf hf₁ hf₀
  have := subsingleton_whitneyClass 1 0
  obtain ⟨U, hU, hUd, h⟩ := FloerCount.holdsForGenericPath_odd_of_bigonModel A (x := gen 1)
    (y := gen 0) hf (fun ψ _ => Subsingleton.elim ψ _) (fun q hq => by
      obtain ⟨h1, h2, h3⟩ := domain_markedPoints hf
      rcases exists_eq_markedPoint hf hq with h | h | h <;> rw [h] <;> simp [h1, h2, h3])
    (fun _ => by
      show f p = 0
      rw [hf.eq_of_mem_connectedComponentIn (fun k => (diagram.isClosed_circles k).1)
        (fun k => (diagram.isClosed_circles k).2)
        (mem_offCurves_of_mem_markedPoints (Or.inr (Or.inl rfl))) hp]
      simpa using (domain_markedPoints hf).2.1)
    ((isMaslovIndex_iff _ _).2 rfl) (hasNoFlatDomainsBelow_of_mem hp f) M
    (fun q hq h => hf₁ q hq (hball ▸ h)) (fun q hq h => hf₀ q hq (hclosed ▸ h))
  exact ⟨U, hU, hUd, fun J hJ => (h J hJ).2⟩

/-- **Generic paths of every triple are regular.** -/
theorem holdsForGenericPath_isRegularPath {B : Set AngleTorus}
    {V : Set (SymmetricProductSpace AngleTorus 1)}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (hB : MeetsEveryRegion (range ∘ lowerCurve) (range ∘ upperCurve) B)
    (hV : Disjoint (closure V) (torus (range ∘ lowerCurve) ∪ torus (range ∘ upperCurve)))
    (hT : ∃ J, IsNearlySymmetric (range ∘ lowerCurve) (range ∘ upperCurve) B V η J) :
    HoldsForGenericPath hT IsRegularPath := by
  obtain ⟨p, hpB, hp⟩ : ∃ p ∈ B,
      p ∈ connectedComponentIn (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) zPoint := by
    have hz := mem_offCurves_of_mem_markedPoints (q := zPoint) (Or.inr (Or.inl rfl))
    rw [offCurves_eq] at hz ⊢
    exact hB zPoint hz
  obtain ⟨b, hb, A, rfl, rfl, rfl⟩ := exists_analyticData_of_triple hB hV hT
  let A' : AnalyticData (diagramAt p (connectedComponentIn_subset _ _ hp)) :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := hB
      disjoint_closure := hV
      w_mem := fun _ => hpB }
  have : CompactSpace AngleTorus := inferInstanceAs (CompactSpace diagram.Surface)
  have hP : HoldsForGenericPath hT fun J => IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J :=
    ⟨univ, IsGδ.univ, dense_univ, fun J _ => J.2.1.1⟩
  obtain ⟨U, hU, hUd, h⟩ := (hP.and_of_compactSpace
    (holdsForGenericPath_hasTransverseModuli A)).and_of_compactSpace
      ((holdsForGenericPath_odd_lensClass hb A).and_of_compactSpace
        (holdsForGenericPath_odd_pointedClass hp A'))
  exact ⟨U, hU, hUd, fun J hJ =>
    ⟨(h J hJ).1.1, (h J hJ).1.2, (h J hJ).2.1.2, (h J hJ).2.2⟩⟩

end FurtherNotions.KnotFloer
