/-
Closed irreducible 3-manifolds have trivial second homotopy group.
-/
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.PiTwo

/-!
# The second homotopy group of a closed irreducible manifold

A closed orientable irreducible smooth 3-manifold has trivial second homotopy group: it is
homeomorphic to a compact side in a smooth manifold, where the sphere theorem applies.

## Main results

* `Geometrisation.subsingleton_piTwo`: `π₂(M, x)` is trivial.
-/

noncomputable section

open scoped Manifold ContDiff Topology Topology.Homotopy

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed orientable irreducible 3-manifold has trivial second homotopy group. -/
theorem subsingleton_piTwo (hor : Manifold.IsOrientableB (𝓡 3) M)
    (hirr : Manifold3.IsIrreducible M) (x : M) : Subsingleton (π_ 2 M x) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace_euclideanSpace
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by decide)
  have hor' := Bridge.isOrientableManifold_of_isOrientableB hor
  obtain ⟨P, _, _, _, _, _, h, hh, -, e, -⟩ := KneserMilnor.exists_compactSideModel hM.toOther
  have : CompactSpace {x | 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  obtain ⟨cs, hsm, -⟩ := hh.exists_sideManifold
  let _ : ChartedSpace (EuclideanHalfSpace 3) {x | 0 ≤ h x} := cs
  have : IsManifold (𝓡∂ 3) ∞ {x | 0 ≤ h x} := hsm
  exact Canon.subsingleton_piTwo_of_homeomorph e.symm
    (((hirr.toOther hM).of_homeomorph e).subsingleton_piTwo (hor'.of_homeomorph e) _)

end Geometrisation
