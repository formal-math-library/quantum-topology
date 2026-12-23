/-
Connected semisimple groups and their Lie algebras.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.Hopf.RadicalLieAlgebra
import Canon.StatementNotions.SemisimpleGroup
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Connected semisimple groups and semisimple Lie algebras

## Main results

* `StatementNotions.isConnectedSemisimple_iff`: a connected complex group is semisimple exactly when
  its Lie algebra is.
-/

namespace StatementNotions

/-- **A connected complex group is semisimple exactly when its Lie algebra is.** -/
theorem isConnectedSemisimple_iff {G : ComplexAlgebraicGroup} :
    IsConnectedSemisimple G ↔ ConnectedSpace (PrimeSpectrum G.functions) ∧
      LieAlgebra.IsSemisimple ℂ G.LieAlg := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨_, h⟩
    have := HopfAlgebra.isRadical_ker_counit_iff.1 h
    infer_instance
  · have := HopfAlgebra.smooth_of_charZero (k := ℂ) (H := G.functions)
    exact ⟨this, HopfAlgebra.isRadical_ker_counit_iff.2 inferInstance⟩

end StatementNotions
