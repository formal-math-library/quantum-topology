/-
The cost of surfaces lifted out of a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cost
import Canon.Lemmas.NormalSurfaces.Knottedness.Lift

/-!
# Costs of lifted surfaces

A surface of a cut complex without points on the cuts and its lift have the same flags, so the
same double: lifting keeps the cost.

## Main results

* `PatternedComplex.Pattern.cost_lift`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern} {Q : (C.cut P).Pattern}

/-- **Lifting keeps the cost.** -/
theorem cost_lift (hQ : IsOnSegments Q) : (lift hQ).cost = Q.cost := by
  classical
  rw [cost, cost, crossings_lift hQ]
  suffices h : Q.doubleDefect = (lift hQ).doubleDefect by rw [h]
  refine FlagMove.defect_congr ((liftPoint hQ).prodCongr (Equiv.refl Bool))
    (fun u => Prod.ext (lift_arc hQ u.1).symm rfl)
    (fun u => Prod.ext (lift_flipPoint hQ u.1).symm rfl) fun u => ?_
  obtain ⟨p, i⟩ := u
  rw [doubleSwap_apply]
  have hg := lift_gluePoint hQ p
  refine Eq.trans ?_
    (doubleSwap_apply _ _ ((liftPoint hQ).prodCongr (Equiv.refl Bool) (p, i))).symm
  simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
  by_cases hp : Q.gluePoint p = p
  · rw [if_pos hp]
    exact (if_pos (hg.trans (congrArg (liftPoint hQ) hp))).symm
  · rw [if_neg hp]
    refine Eq.trans ?_ (if_neg fun e => hp ((liftPoint hQ).injective (hg.symm.trans e))).symm
    exact Prod.ext hg.symm rfl

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
