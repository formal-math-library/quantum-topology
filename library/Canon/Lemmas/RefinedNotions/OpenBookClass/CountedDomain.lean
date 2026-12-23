/-
Lemmas only: discs that count over the integers have positive domains.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedMoves

/-!
# Domains of discs that count

If the number of discs between two generators over the integers is not zero, some class of index one
contains holomorphic discs.  Its domain has no negative values and at the basepoint the value at
which the discs are counted.

## Main results

* `RefinedNotions.OpenBookClass.exists_isDomain_of_orientedCount_ne_zero`
-/

open Set HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **Discs that count** over the integers have a class of index one and a positive domain. -/
theorem exists_isDomain_of_orientedCount_ne_zero {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {or : D.Orientations} {G : Set D.Generator} {x y : G} {k : ℤ}
    (h : orientedCount or J x y k ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x.1 : D.SymProduct)
        y.1) (g : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g ∧
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g p) ∧ g D.basepoint = k := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses (a := D.lower) (b := D.upper)
    D.isDiagram fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨_, ⟨-, hoff, hV, -, hBV, -, -⟩, -⟩ := D.exists_isNearlySymmetric
  unfold orientedCount AnalyticDiagram.integralHomology.count at h
  split_ifs at h with hk
  · exact absurd rfl h
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  split_ifs at hφ with hc
  swap
  · exact absurd rfl hφ
  obtain ⟨_, ⟨u, hu, rfl⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hφ
  obtain ⟨g, hg, hpos⟩ := exists_nonneg_isDomain ha.isClosed_range hb.isClosed_range
    D.meetsEveryRegion hV hBV hJ.2.1 hu
  have hw : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rw [offCurves_eq]
    exact disjoint_left.1 hoff D.basepoint_mem_marked
  exact ⟨φ, g, (hc.1 1).2 rfl, hg, hpos, (hc.2 _).1 ((hg _ hw _).2 rfl)⟩

end RefinedNotions.OpenBookClass

end
