/-
The fundamental class of an oriented triangulation and the fundamental cycles of a manifold.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Triangulation.LocalClass
import Canon.StateSum.ManifoldInvariant

/-!
# The fundamental class of a triangulated closed oriented manifold

The fundamental class `T.fundamentalClass o` of an oriented triangulation is a class in Mathlib's
singular homology; the fundamental cycles of an oriented manifold (`Manifold.IsFundamentalCycle`)
are finite integer combinations of singular simplices.  This file joins the two.  The class of
an oriented triangulation is that of its chain `o.singularChain`, so two oriented triangulations
whose chains differ by a boundary have the same class.  On a closed oriented manifold any two
fundamental cycles differ by a boundary; hence all the oriented triangulations whose chains are
fundamental cycles of the manifold have one fundamental class, and it pairs with a cohomology
class as every fundamental cycle does with a representing cocycle.

## Main results

* `TriangulationB.fundamentalClass_eq_of_boundary_eq_sub`: chains that differ by a boundary give
  the same fundamental class.
* `TriangulationB.kronecker_mk_fundamentalClass_eq_linearCombination`: the Kronecker pairing with
  the fundamental class is the value of a cocycle on the chain of the orientation.
* `TriangulationB.fundamentalClass_eq_of_isFundamentalCycle_singularChain`: on a closed oriented
  manifold the fundamental class does not depend on the triangulation.
* `TriangulationB.kronecker_mk_fundamentalClass_of_isFundamentalCycle_singularChain`: there the
  pairing is the value of the cocycle on any fundamental cycle of the manifold.
-/

universe u w

open AlgebraicTopology CategoryTheory

namespace TriangulationB

variable {X : Type u} [TopologicalSpace X] {T T' : TriangulationB X} {d : ℕ}

/-- The chain `∑ sign Δ • Δ` of an oriented triangulation in Mathlib's singular chain complex
corresponds to the finitely supported function `o.singularChain` on the singular simplices. -/
theorem Orientation.singularChainLinearEquivFinsupp_finsum (o : T.Orientation d) :
    singularChainLinearEquivFinsupp ℤ X d
      (∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        singularChainComplexB.ofSimplex ℤ d s.toSingular) = o.singularChain := by
  rw [finsum_eq_sum_of_fintype, map_sum, Orientation.singularChain]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, singularChainComplexB.ofSimplex_int, simplexChain_eq_singularSimplexChain,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rfl

/-- Two oriented triangulations of a space whose chains differ by a boundary have the same
fundamental class. -/
theorem fundamentalClass_eq_of_boundary_eq_sub (o : T.Orientation d) (o' : T'.Orientation d)
    (a : singularChain X (d + 1))
    (ha : singularChainBoundary X (d + 1) a = o'.singularChain - o.singularChain) :
    T.fundamentalClass o = T'.fundamentalClass o' := by
  rw [fundamentalClass_eq_cycleClass, fundamentalClass_eq_cycleClass]
  have hd : ((singularChainComplexB ℤ X).d (d + 1) d).hom
      ((singularChainLinearEquivFinsupp ℤ X (d + 1)).symm a) =
      (∑ᶠ s : T'.Simplex d, ((o'.sign s : ℤˣ) : ℤ) •
        singularChainComplexB.ofSimplex ℤ d s.toSingular) -
      ∑ᶠ s : T.Simplex d, ((o.sign s : ℤˣ) : ℤ) •
        singularChainComplexB.ofSimplex ℤ d s.toSingular := by
    apply (singularChainLinearEquivFinsupp ℤ X d).injective
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) d)
      ((singularChainLinearEquivFinsupp ℤ X (d + 1)).symm a)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [← h1, ha, map_sub, o.singularChainLinearEquivFinsupp_finsum,
      o'.singularChainLinearEquivFinsupp_finsum]
  have h := cycleClass_d ℤ d ((singularChainLinearEquivFinsupp ℤ X (d + 1)).symm a)
  rw [hd, cycleClass_sub ℤ d _ _ o'.isCycle_chain o.isCycle_chain, sub_eq_zero] at h
  exact h.symm

/-- The Kronecker pairing of a cohomology class with the fundamental class of an oriented
triangulation is the value of a representing cocycle on the chain `∑ sign Δ • Δ`. -/
theorem kronecker_mk_fundamentalClass_eq_linearCombination {A : Type w} [AddCommGroup A]
    (o : T.Orientation d) (φ : singularCocyclesB ℤ X A d) :
    singularCohomologyB.kronecker ℤ X A d (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
      Finsupp.linearCombination ℤ (φ : singularCochain X A d) o.singularChain := by
  rw [kronecker_mk_fundamentalClass, Orientation.singularChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.linearCombination_single]

section Manifold

open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] {oM : Manifold.Orientation I M}
  {T T' : TriangulationB M} {d : ℕ}

/-- **The fundamental class of a closed oriented manifold does not depend on the
triangulation**: two oriented triangulations whose chains are fundamental cycles of the manifold
for the same orientation have the same fundamental class. -/
theorem fundamentalClass_eq_of_isFundamentalCycle_singularChain {o : T.Orientation d}
    {o' : T'.Orientation d} (h : Manifold.IsFundamentalCycle oM o.singularChain)
    (h' : Manifold.IsFundamentalCycle oM o'.singularChain) :
    T.fundamentalClass o = T'.fundamentalClass o' := by
  obtain ⟨a, ha⟩ := h.exists_boundary_eq_sub h'
  exact fundamentalClass_eq_of_boundary_eq_sub o o' a ha

/-- On a closed oriented manifold with an oriented triangulation whose chain is a fundamental
cycle, the Kronecker pairing of a cohomology class with the fundamental class of the
triangulation is the value of a representing cocycle on any fundamental cycle of the manifold. -/
theorem kronecker_mk_fundamentalClass_of_isFundamentalCycle_singularChain {A : Type w}
    [AddCommGroup A] {o : T.Orientation d}
    (h : Manifold.IsFundamentalCycle oM o.singularChain) {z : singularChain M d}
    (hz : Manifold.IsFundamentalCycle oM z) (φ : singularCocyclesB ℤ M A d) :
    singularCohomologyB.kronecker ℤ M A d (Submodule.Quotient.mk φ) (T.fundamentalClass o) =
      Finsupp.linearCombination ℤ (φ : singularCochain M A d) z := by
  obtain ⟨a, ha⟩ := h.exists_boundary_eq_sub hz
  have h1 := linearCombination_singularCoboundary_eq (R := ℤ) d (φ : singularCochain M A d) a
  rw [LinearMap.mem_ker.1 φ.2, Finsupp.linearCombination_zero, LinearMap.zero_apply, ha,
    map_sub] at h1
  rw [kronecker_mk_fundamentalClass_eq_linearCombination]
  exact (sub_eq_zero.1 h1.symm).symm

end Manifold

end TriangulationB
