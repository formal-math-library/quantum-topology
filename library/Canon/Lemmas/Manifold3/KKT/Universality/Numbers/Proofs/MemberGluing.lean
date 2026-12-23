/-
The surgery along a subfamily of Y-graphs as a surgery on a framed link.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.MemberPeriodsGluing
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Bracket

/-!
# The framed link of a subfamily

The solid tori of the components of a subfamily along which a surgery exists form a framed link
when read on the circle, and the gluing maps in normal form of a surgery along their parallels are
gluing maps of a surgery on this framed link.

## Main results

* `Manifold3.isFramedLinkTubes_memberTubes`: the framed link.
* `Manifold3.periodic_memberTubes`: the solid tori do not see full turns.
* `Manifold3.ParallelGluing.isFramedSurgeryGluing_memberSet`: the surgery on it, with the map of
  the gluing and with the new solid tori `Manifold3.ParallelGluing.circleTube`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M N N' : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {s : Finset (Fin d)}
  (hsurg : Clasper.IsTubeSurgery M.orientation
    (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N'.orientation)
include hsurg

/-- The solid tori of a subfamily along which a surgery exists form a framed link. -/
theorem isFramedLinkTubes_memberTubes :
    Canon.IsFramedLinkTubes M.orientation.toOther
      (Clasper.tubeCircleForm fun p : memberSet S s => memberTubes κ p) := by
  obtain ⟨σ, ψ, g⟩ := hsurg.isFramedSurgery
  let e : memberSet S s ≃ Σ i : s, Fin (S i).numEdges × Bool :=
    { toFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      invFun := fun q => ⟨⟨q.1, q.2⟩, q.1.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  exact (g.reindex e).link

/-- The solid tori of a subfamily along which a surgery exists do not see full turns. -/
theorem periodic_memberTubes {p : memberCores S} (hp : p ∈ memberSet S s) (w : ℂ) :
    Periodic (fun t : ℝ => memberTubes κ p (t, w)) (2 * Real.pi) := by
  obtain ⟨c, e, L, T, hT, -⟩ := hsurg
  intro t
  obtain ⟨j, hj⟩ := e.surjective ⟨⟨p.1, hp⟩, p.2⟩
  have h : (fun x => T j x) = memberTubes κ p := by
    rw [hT j, hj]
    rfl
  show memberTubes κ p (t + 2 * Real.pi, w) = memberTubes κ p (t, w)
  rw [← h]
  exact T.periodic' j t w

/-- **The gluing maps in normal form are those of a surgery on the framed link.** -/
theorem ParallelGluing.isFramedSurgeryGluing_memberSet
    (G : ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation) :
    Canon.IsFramedSurgeryGluing M.toOther.orientation N.toOther.orientation
      (Clasper.tubeCircleForm fun p : memberSet S s => memberTubes κ p) G.circleTube G.map :=
  G.isFramedSurgeryGluing (isFramedLinkTubes_memberTubes hsurg) fun _ hp =>
    periodic_memberTubes hsurg hp 0

end Manifold3

end
