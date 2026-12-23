import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Closure
import Canon.Other.Proofs.Lemmas.Knot.DiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BraidCode
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat

/-!
# The `(-2, 3, 2n + 1)` pretzel knot is a closed three-braid

A pretzel knot `(-2, 3, 2n + 1)` is isotopic, up to orientation, to the closure of
`σ₁^(2n+1) σ₂ σ₁³ σ₂`.

## Main results

* `Canon.Knot.IsPretzel.isIsotopicUnoriented_closedLink`
-/

noncomputable section

namespace Canon

/-- A pretzel knot `(-2, 3, 2n + 1)` is the closure of `σ₁^(2n+1) σ₂ σ₁³ σ₂`, orientation aside. -/
theorem Knot.IsPretzel.isIsotopicUnoriented_closedLink {n : ℤ} {K : Knot}
    (h : K.IsPretzel [-2, 3, 2 * n + 1]) :
    (PretzelTwoThree.braidWord n).closedLink.IsIsotopicUnoriented K.1 := by
  obtain ⟨hnum, -⟩ :=
    UnorientedVirtualTangleDiagram.pretzelDiagram_slotCode (q := 2 * n + 1) (by omega)
  have hfree := UnorientedDiagram.Represents.numFreeCircles_eq_zero h K.2
    (Nat.lt_of_lt_of_eq (by omega) hnum.symm)
  obtain ⟨E, hE, r, hr⟩ := h
  have hproj := (PretzelTwoThree.braidWord n).isProjectionOf_closedLink
  obtain ⟨r', hr'⟩ := hproj.exists_represents_of_isIso
    ((PretzelTwoThree.closureDiagram_braidWord_isIso n hfree).trans hE.symm)
  exact Link.IsIsotopicUnoriented.trans ⟨r', hr'.isIsotopic hr⟩
    (Link.IsIsotopicUnoriented.symm ⟨r, Link.isIsotopic_refl _⟩)

end Canon
