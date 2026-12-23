import Canon.Lemmas.Links3.Proofs.Manifold3.LinkPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry

/-!
# The exterior of the unknot with a narrow tube

The proofs about Seiberg-Witten invariants use the complement of the unknot in the 3-sphere, with
the end that a narrow tube around it gives. It is the official complement of the unknot, framed by
this tube, whose torus at the height `t` is that of the proofs at the height `eᵗ`.

## Main results

* `Published3.Links.UnknotPiece.exists_diffeomorph_drill`: the two complements.
-/

noncomputable section

namespace Published3.Links.UnknotPiece

open SeibergWitten.TorsionSide
open scoped Manifold ContDiff

/-- The unknot in the 3-sphere, framed by the narrow tube. -/
def framedUnknot : (TorusEndedManifold.ofClosed
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }).FramedLink 1 :=
  LinkPiece.framedLink Unknot.narrowTube (Manifold.sphereOrientation 3)

theorem link_framedUnknot : framedUnknot.link = Knot.unknot.toSphere :=
  rfl

/-- **The exterior of the unknot** is the official one: the points are the same, and so is the
orientation, and the tori of the end are the same up to the height. -/
theorem exists_diffeomorph_drill :
    ∃ φ : Unknot.piece.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ framedUnknot.drill.carrier,
      (∀ y : Knot.unknot.toSphere.complement, φ y = y) ∧
        Unknot.piece.orientation.Preserves framedUnknot.drill.orientation φ ∧
          ∀ i q t, φ (Unknot.piece.torusEnd i (q, Real.exp t)) =
            framedUnknot.drill.torusEnd (.inl i) (q, t) :=
  LinkPiece.exists_diffeomorph_drill Unknot.narrowTube _

end Published3.Links.UnknotPiece
