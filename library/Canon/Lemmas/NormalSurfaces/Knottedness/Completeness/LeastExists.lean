/-
A good stage failing the final test has a least surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.NonzeroClass
import Canon.Lemmas.NormalSurfaces.Knottedness.EndComplete
import Canon.Lemmas.NormalSurfaces.Knottedness.Least

/-!
# The surface of the next step

When a good stage fails the final test, some component of its boundary with lakes is no sphere, so
there are surfaces of non-zero class and among them a least one.

## Main results

* `PatternedComplex.IsGoodStage.exists_isLeastSurface`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C : PatternedComplex}

/-- **A good stage failing the final test has a least surface.** -/
theorem IsGoodStage.exists_isLeastSurface (hC : C.IsGoodStage) (h : ¬ C.PassesEndTest) :
    ∃ P : C.Pattern, P.IsLeastSurface := by
  obtain ⟨φ, hφ⟩ : ∃ φ : C.BoundaryFlag, ¬ C.IsSphereAt φ := by
    by_contra hne
    exact h (hC.passesEndTest fun φ _ => not_not.1 (not_exists.1 hne φ))
  obtain ⟨Q, t, ht, hn, -⟩ := exists_pattern_not_isNull hC.spherical hC.discLinks hC.regular
    hC.separateCaps hC.sphereCaps hC.connectedBoundary hφ
  exact Pattern.exists_isLeastSurface ht hn

end NormalSurfaces.Knottedness.PatternedComplex
