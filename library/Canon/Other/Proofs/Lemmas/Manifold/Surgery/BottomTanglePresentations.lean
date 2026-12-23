import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SplitPresentation

/-!
# Homology spheres from bottom tangles

An algebraically split link with framings `±1` is the closure of a bottom tangle with zero linking
matrix with those framings, so every integral homology sphere has such a presentation.

## Main results

* `Canon.ClosedOrientedManifold.exists_isFramedPresentation_isPresentedBy`
-/

noncomputable section

namespace Canon.ClosedOrientedManifold

/-- An integral homology sphere is presented by a bottom tangle with zero linking matrix and a
sign for each component. -/
theorem exists_isFramedPresentation_isPresentedBy (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) :
    ∃ (n : ℕ) (T : BottomTangleDiagram n) (ε : Fin n → ℤˣ) (L : SpatialFramedLink),
      T.IsFramedPresentation (fun i ↦ (ε i : ℤ)) L ∧ M.IsPresentedBy L := by
  obtain ⟨L, w, hw, hdiag, hML⟩ := M.exists_isPresentedBy_diagonal_units hM
  obtain ⟨n, T, ε, h⟩ := L.exists_isFramedPresentation hw hdiag
  have hε : ∀ i, IsUnit (ε i) := fun i => Int.isUnit_iff.2 (h.1 i)
  exact ⟨n, T, fun i => (hε i).unit, L, by simpa only [IsUnit.unit_spec] using h, hML⟩

end Canon.ClosedOrientedManifold

end
