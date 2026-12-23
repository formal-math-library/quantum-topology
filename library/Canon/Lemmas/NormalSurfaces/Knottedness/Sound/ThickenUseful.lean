/-
A thickened complex that is useful makes the complex useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenCochain
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenRetract

/-!
# Uselessness through thickening

A null walk of a complex with steady bridges and capped corners is followed by a null walk of the
thickened complex, and when this is trivial so is the walk.

## Main results

* `PatternedComplex.IsThickenable.isPiUseful_of_thicken`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsThickenable

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

/-- **Useful thickened, useful.** -/
theorem isPiUseful_of_thicken (h : C.IsThickenable W) (hs : C.HasSteadyBridges)
    (hc : C.IsVertexCapped)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hT : (C.thicken h).IsPiUseful) : C.IsPiUseful := fun l hl h3 hv =>
  h.isTrivialWalk_of_thickWalk hc hs hseam hl.1
    (hT _ (h.isWalk_thickWalk hs hl) (h.countP_thickWalk l ▸ h3)
      (h.piValue_thickWalk hs hc (fun d hd => by rw [hl.1 d hd]; exact RegionKind.noConfusion) hv))

end NormalSurfaces.Knottedness.PatternedComplex.IsThickenable
