/-
Solutions of positive level are solutions of level one half.
-/
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.HalfSolutionLink
import Canon.Lemmas.Knot.Solvable.LagrangianPieces
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# Solutions of positive level are half-solutions

An `(m/2)`-solution with `m` positive is a `(0.5)`-solution in the sense of the homology classes of
its infinite cyclic covering: the levels of its dual classes may go down.

## Main results

* `MixedLemmas.HalfSolvable.isHalfSolution_of_isSolution`: the solution.
* `MixedLemmas.HalfSolvable.isHalfSolvable_of_isSolvable`: the knots.
-/

open AlgebraicTopology CategoryTheory TopManifold
open scoped Manifold

namespace MixedLemmas.HalfSolvable

variable {m : ℕ}

/-- **A solution of positive level is a half-solution.** -/
theorem isHalfSolution_of_isSolution {M W : Type} [TopologicalSpace M] [TopologicalSpace W]
    {i : C(M, W)} (hm : 0 < m) (h : IsSolution m i)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) ≃+ ℤ) : IsHalfSolution i := by
  have hi := h.isH1Bordism
  have := hi.1.2.1
  have := hi.2.1
  exact isHalfSolution_iff.2 ⟨hi, .of_piece hi.1.1 hi.1.1 hi.1.2.2.1 (f := .id W)
    hi.1.1.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal rfl zero_le_one (by omega) bot_le
    (Supplements.hasDualClasses_of_isSolution h), ⟨(AddEquiv.ofBijective
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom i)).hom.toAddMonoidHom hi.2.2.2.2).symm.trans e⟩⟩

/-- **Knots that are solvable at a positive level are half-solvable.** -/
theorem isHalfSolvable_of_isSolvable
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hm : 0 < m)
    (h : Knot.IsSolvable m K) : IsHalfSolvable K := by
  obtain ⟨T, M, _, W, _, i, hT, hM, hi⟩ := h
  obtain ⟨e⟩ := hM.nonempty_homologyOne_addEquiv_int hT
  exact ⟨T, M, _, W, _, i, hT, hM, isHalfSolution_of_isSolution hm hi e⟩

end MixedLemmas.HalfSolvable
