/-
A useful subdivision makes the complex useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewRetract

/-!
# Uselessness through resewing

A null walk of a complex of balls has a null subdivided walk in the resewn complex, and when this
is trivial so is the walk.

## Main results

* `PatternedComplex.isPiUseful_of_resew`: the subdivided complex useful, so is the complex.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

/-- **A useful subdivision makes the complex useful.** -/
theorem isPiUseful_of_resew {C : PatternedComplex} {P : C.Pattern} (hC : C.IsSpherical)
    (h : (C.resew P).IsPiUseful) : C.IsPiUseful := fun l hl h3 hv => by
  obtain ⟨L, hlift, hL⟩ := P.exists_isLiftedWalk hl
  exact P.isTrivialWalk_of_isLiftedWalk hlift (h L (isWalk_iff.2 ⟨hlift.kind_eq, hL⟩)
    (hlift.countP_mark ▸ h3) (P.piValue_eq_one_of_isLiftedWalk hC hlift hL hv))

end NormalSurfaces.Knottedness.PatternedComplex
