import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkPiece
import Canon.Published3.Manifold3.Drilling

/-!
# The complement of a link with a tube

A link with a tube in a closed oriented 3-manifold is a framed link in the official sense, and its
complement is the manifold that the proofs use.  The official complement has its ends from the
height zero on: its torus at the height `t` is that of the proofs at the height `eᵗ`.

## Main statement

* `Published3.Links.LinkPiece.exists_diffeomorph_drill`: the two complements.
-/

noncomputable section

namespace Published3.Links.LinkPiece

open SeibergWitten.TorsionSide
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (o : Manifold.Orientation (𝓡 3) M)

/-- A link with a tube in a closed oriented manifold is a framed link. -/
def framedLink : (TorusEndedManifold.ofClosed { carrier := M, orientation := o }).FramedLink n where
  link := L
  tube := T

/-- A closed manifold has no ends, so those of the complement begin at the height zero. -/
theorem height_framedLink : (framedLink T o).height = 0 := by
  rw [TorusEndedManifold.FramedLink.height, show {t | ∃ j q, (TorusEndedManifold.ofClosed
    { carrier := M, orientation := o }).torusEnd j (q, t) ∈ (framedLink T o).tube.closedTube} = ∅
    from Set.eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => j.elim]
  simp

/-- **The complement of a link with a tube** is the official one: the points are the same, and so
is the orientation, and the tori of the ends are the same up to the height. -/
theorem exists_diffeomorph_drill :
    ∃ φ : (linkPiece T o).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (framedLink T o).drill.carrier,
      (∀ y : L.complement, φ y = y) ∧
        (linkPiece T o).orientation.Preserves (framedLink T o).drill.orientation φ ∧
          ∀ i q t, φ ((linkPiece T o).torusEnd i (q, Real.exp t)) =
            (framedLink T o).drill.torusEnd (.inl i) (q, t) := by
  refine ⟨Diffeomorph.refl (𝓡 3) L.complement ∞, fun _ => rfl, Manifold.Orientation.Preserves.id _,
    fun i q t => Subtype.ext ?_⟩
  have h : TorusEndedManifold.raise (framedLink T o).height (q, t) = (q, Real.exp t) := by
    rw [height_framedLink, TorusEndedManifold.raise, zero_add]
  exact (congrArg ((framedLink T o).endMap (.inl i)) h).symm

end Published3.Links.LinkPiece
