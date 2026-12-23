import Canon.Lemmas.Tangle.CutOpen
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Diagram.Checkerboard

/-!
# Planarity of a link diagram cut open, from its counts

A planar link code of which `k ≥ 1` arcs are cut is a planar tangle code as soon as it has the
right numbers of vertices, arcs and faces and not more connected pieces than the link code:
Euler's inequality gives the rest (`Diagram.PD.IsPlanar.cutOpen_of_counts`).  The code without
darts is planar (`TangleB.RawPD.isPlanar_of_isEmpty`).
-/

namespace TangleB.RawPD

variable {a b : ℕ}

/-- A tangle code without darts, the empty diagram, is planar. -/
theorem isPlanar_of_isEmpty (D : RawPD a b) [IsEmpty D.Dart] : D.IsPlanar := by
  have h : ∀ σ : Equiv.Perm D.Dart, Diagram.numCycles σ = 0 := by
    intro σ
    rw [Diagram.numCycles_eq_natCard]
    exact Nat.card_of_isEmpty
  show Diagram.numCycles D.rotPerm + Diagram.numCycles (D.rotPerm * D.edgePerm) =
    Diagram.numCycles D.edgePerm + 2 * D.numPieces
  have hp : D.numPieces = 0 := by
    unfold numPieces
    rw [Finset.univ_eq_empty, Finset.image_empty, Finset.card_empty]
  rw [h, h, h, hp]

end TangleB.RawPD

namespace Diagram.PD

/-- **A planar link code cut open is planar**, from the counts of its vertices, arcs, faces and
pieces.  Let `X` be a planar link code `E` with `k ≥ 1` arcs cut.  If `X` has one more vertex
than `E` (the vertex outside the strip), `k` more arcs, `k - 1` more faces and at most as many
connected pieces, then `X` is a planar tangle code. -/
theorem IsPlanar.cutOpen_of_counts {E : PD} (hE : E.IsPlanar) {k : ℕ} {x : Fin k → E.Dart}
    (hx : Function.Injective x) (hxe : ∀ i j, E.edge (x i) ≠ x j) (hk : 0 < k)
    (hV : Diagram.numCycles (E.cutOpen hx hxe).rotPerm = E.numCrossings + 1)
    (hA : Diagram.numCycles (E.cutOpen hx hxe).edgePerm = 2 * E.numCrossings + k)
    (hF : Diagram.numCycles ((E.cutOpen hx hxe).rotPerm * (E.cutOpen hx hxe).edgePerm) =
      Diagram.numCycles (E.rotPerm * E.edgePerm) + (k - 1))
    (hC : (E.cutOpen hx hxe).numPieces ≤ E.numPieces) : (E.cutOpen hx hxe).IsPlanar := by
  have hE' : Diagram.numCycles (E.rotPerm * E.edgePerm) = E.numCrossings + 2 * E.numPieces := hE
  have h1 := CombinatorialMapB.euler_le (E.cutOpen hx hxe).rotPerm (E.cutOpen hx hxe).edgePerm
    (E.cutOpen hx hxe).edge_edge (E.cutOpen hx hxe).edge_ne
  have h2 := (E.cutOpen hx hxe).numOrbits_le_numPieces
  rw [← Diagram.numCycles_eq_numOrbits, ← Diagram.numCycles_eq_numOrbits,
    ← Diagram.numCycles_eq_numOrbits] at h1
  show Diagram.numCycles (E.cutOpen hx hxe).rotPerm +
      Diagram.numCycles ((E.cutOpen hx hxe).rotPerm * (E.cutOpen hx hxe).edgePerm) =
    Diagram.numCycles (E.cutOpen hx hxe).edgePerm + 2 * (E.cutOpen hx hxe).numPieces
  omega

end Diagram.PD
