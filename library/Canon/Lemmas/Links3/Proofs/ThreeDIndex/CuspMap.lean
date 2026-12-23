import Canon.Lemmas.Links3.Proofs.CombinatorialMap.DartSurface
import Canon.Lemmas.ThreeDIndex.Homology.CuspDarts
import Canon.Published3.ThreeDIndex.CuspMap

/-!
# The cusp triangulation as a dart surface and as a combinatorial map

The truncation triangles of an oriented ideal triangulation form the closed oriented surface
`TuraevViro.GluedTetrahedra.cuspDarts`, given by the corners of the triangles. Read as a
combinatorial map it is `Published3.GluedTetrahedra.cuspMap`, and the two maps from the vertices of
this surface to the edges of the triangulation agree.
-/

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace Published3.Links.CuspTriangulation

variable {M : Type*} [TopologicalSpace M] {T : TuraevViro.GluedTetrahedra M}

/-- The two names for a corner of a truncation triangle. -/
def wedgeEquiv (T : TuraevViro.GluedTetrahedra M) :
    T.Wedge ≃ T.Tet × alternatingGroup (Fin 4) :=
  (Equiv.refl _).prodCongr (Equiv.subtypeEquivRight fun _ => Perm.mem_alternatingGroup.symm)

/-- **The cusp triangulations agree.** The combinatorial map of the dart surface made of the
truncation triangles is the cusp triangulation, with the same turns, vertices and triangles. -/
theorem cuspMap_wedgeEquiv (hT : T.IsOrientedIdeal) (s : T.Wedge) :
    (Published3.GluedTetrahedra.cuspMap hT).rot (wedgeEquiv T s) =
        wedgeEquiv T ((DartMap.toMap (cuspDarts hT)).rot s) ∧
      (Published3.GluedTetrahedra.cuspMap hT).flip (wedgeEquiv T s) =
        wedgeEquiv T ((DartMap.toMap (cuspDarts hT)).flip s) ∧
      (Published3.GluedTetrahedra.cuspMap hT).vert (wedgeEquiv T s) =
        (DartMap.toMap (cuspDarts hT)).vert s ∧
      (Published3.GluedTetrahedra.cuspMap hT).face (wedgeEquiv T s) =
        (DartMap.toMap (cuspDarts hT)).face s := by
  have hflip (s : T.Wedge) : (Published3.GluedTetrahedra.cuspMap hT).flip (wedgeEquiv T s) =
      wedgeEquiv T ((DartMap.toMap (cuspDarts hT)).flip s) := by
    obtain ⟨t, π, hπ⟩ := s
    have h : (π * turnCycle) 1 = π 2 := congrArg π turnCycle_one
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (T.neighbourSide t (π 2)).1 = (T.neighbourSide t ((π * turnCycle) 1)).1
      rw [h]
    · show T.gluingPerm t (π 2) * π * swap 1 3 =
        T.gluingPerm t ((π * turnCycle) 1) * (π * turnCycle) * swap 2 3 * turnCycle * turnCycle
      rw [h]
      simp only [mul_assoc]
      rw [show turnCycle * (swap 2 3 * (turnCycle * turnCycle)) = swap 1 3 by decide]
  exact ⟨hflip (turnWedge s), hflip s, rfl, rfl⟩

/-- **The edges at the vertices of the cusp triangulation agree.** -/
theorem cuspVertexEdge_eq (v : T.CuspVertex) :
    Published3.GluedTetrahedra.cuspVertexEdge v = CuspVertex.edge T v :=
  rfl

end Published3.Links.CuspTriangulation
