/-
Collapsed groups and useful complexes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseContraction
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseNodes

/-!
# Collapsing

Putting plates in place of the groups of a collapse list takes no useful complex from one that is
not useful: the complex contracts to the one with plates.

## Main results

* `PatternedComplex.IsCollapseList.isPiUseful_of_plated`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

variable {C : PatternedComplex} {V : Finset (Fin C.size)} {rs : List C.CapRecord}

/-- **If the complex with the plates of a collapse list is useful, so is the complex.** -/
theorem IsCollapseList.isPiUseful_of_plated (hsc : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake) (hM : C.HasClosedMarks)
    (hV : C.IsProductSet V) (hrs : C.IsCollapseList V rs) {D : C.PlateData}
    (hD : D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs)) (h : (C.plated D).IsPiUseful) :
    C.IsPiUseful :=
  let ⟨S, _⟩ := hrs.exists_collapseSetting hsc hseam hM hV hD
  S.isPiUseful h

end NormalSurfaces.Knottedness.PatternedComplex
