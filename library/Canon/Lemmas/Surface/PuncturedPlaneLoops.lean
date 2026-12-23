/-
The fundamental group of the punctured plane is free on the loops round the punctures.
-/
import Canon.Lemmas.Surface.PunctureLoops
import Canon.Surface.CutPlanarModel

/-!
# The fundamental group of the punctured plane

## Main results

* `Surface.exists_mulEquiv_freeGroup_puncturedPlane`: the fundamental group of the punctured plane
  is free on the loops round the punctures.
-/

namespace Surface

/-- **The fundamental group of the punctured plane** at `-i` is free on the loops round the
punctures. -/
theorem exists_mulEquiv_freeGroup_puncturedPlane (n : ℕ) :
    ∃ ψ : FundamentalGroup (puncturedPlane n) (puncturedPlaneBase n) ≃* FreeGroup (Fin n),
      ∀ k : Fin n, ψ (punctureClass k) = FreeGroup.of k := by
  obtain ⟨F⟩ := nonempty_crossingFunction n
  exact ⟨F.equiv, F.equiv_punctureClass⟩

end Surface
