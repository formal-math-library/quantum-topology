import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Triangles
import Canon.Published3.Triangulation.OrientedSurface

/-!
# Positively ordered triangles of an oriented surface

The proof about the universal pairing sums over the positively ordered triangles of an oriented
surface.  It asks for two of the three official laws: the triangles can be rotated, and exactly one
triangle lies across each side.

## Main results

* `Published3.Links.PositiveTriangles.isOrientedTriangulatedSurface_iff`
* `Published3.Links.PositiveTriangles.isOrientedSurface_point`
-/

namespace Published3.Links.PositiveTriangles

/-- An oriented triangulated surface is a surface of the proof in which the other order of a
triangle is negative. -/
theorem isOrientedTriangulatedSurface_iff {V : Type*} {T : V → V → V → Prop} :
    IsOrientedTriangulatedSurface T ↔
      UniversalPairing.IsOrientedSurface T ∧ ∀ a b c, T a b c → ¬ T b a c :=
  ⟨fun h => ⟨⟨h.rotate, h.existsUnique_across⟩, fun _ _ _ => h.not_swap⟩,
    fun h => ⟨h.1.rotate, h.2 _ _ _, h.1.existsUnique⟩⟩

/-- The last law does not follow: the proof admits a point with one degenerate triangle. -/
theorem isOrientedSurface_point :
    UniversalPairing.IsOrientedSurface (fun _ _ _ : Unit => True) ∧
      ¬ IsOrientedTriangulatedSurface (fun _ _ _ : Unit => True) :=
  ⟨⟨id, fun _ => ⟨(), trivial, fun _ _ => rfl⟩⟩,
    fun h => h.not_swap (a := ()) (b := ()) (c := ()) trivial trivial⟩

end Published3.Links.PositiveTriangles
