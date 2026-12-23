/-
The classes inside the groups of one step as leaf groups.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.BundleClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RecordCases

/-!
# The inputs of purge data from the groups of one step

A class inside a group of one step is over a disc with few marks. The class between the copies of
a double of a least surface is not, so every such class reaches the frontier of the bundle: it is
a leaf group.

## Main results

* `Pattern.IsDouble.IsStepGroups.exists_isLeafGroup`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble

open Equiv Finset

variable {C : PatternedComplex} {P Q : C.Pattern} {h : Q.IsDouble P}

open scoped Classical in
/-- **The classes inside the groups of one step are leaf groups.** -/
theorem IsStepGroups.exists_isLeafGroup
    (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
    {es : List (C.cut Q).CapRecord}
    (hes : h.IsStepGroups (isBundleClosed_parallelGaps.isProductSet hedge) es)
    (hG : C.IsGoodStage) (hP : P.IsLeastSurface)
    (hcap : ∀ d ∈ Q.bundleVerticals Q.parallelGaps, (C.cut Q).kind d ≠ .cap)
    (hseam : ∀ d, (C.cut Q).mark d = true → (C.cut Q).kind d = .lake)
    {r : (C.cut Q).CapRecord} (hr : r ∈ es) {x : Place Q.count} (hx : Q.IsParallelGap x)
    (hxr : cutEquiv Q (.seg x) ∈ r.node) :
    ∃ s : (C.cut Q).CapRecord,
      s.IsLeafGroup (isBundleClosed_parallelGaps.isProductSet hedge) (cutEquiv Q (.seg x)) ∧
      s.node = (C.cut Q).productDarts
        (Q.bundleVerticals (univ.filter fun y => Q.bundleSetoid x y)) := by
  obtain ⟨hχ, hm⟩ := hes.leaf r hr x hx hxr
  refine exists_isLeafGroup_seg hedge hcap hseam hx hχ hm
    ((h.bundleClass_spec hedge hG hP hx).resolve_right ?_)
  rintro (h0 | ⟨-, h8⟩) <;> omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsDouble
