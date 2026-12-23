import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ShiftColouring
import Canon.Lemmas.Links3.Triangulation.Coboundary

/-!
# The shift of a colouring by a potential is the addition of a coboundary

An H-triangulation with a positive numbering is a complex of tetrahedra, and a colouring of it is a
colouring of the complex.  The shift of the colouring of the complex by a potential on its vertices
belongs to the colouring of the triangulation with the coboundary of the potential added.

## Main results

* `Published3.Links.toColouring_addCoboundary`
-/

noncomputable section

open TuraevViro SpineCalculus Published3.HTriangulation
open scoped Manifold

namespace Published3.Links

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)

/-- The vertices of an H-triangulation are the points at the corners of its tetrahedra, which are
the vertices of its complex. -/
def vertexEquiv : H.tri.Vertex ≃ cornerSet H :=
  Equiv.ofBijective
    (Quot.lift (fun x => cornerVertex H x.1.1 x.1.2) fun _ _ h =>
      Subtype.ext (vertex_eq_iff.1 (Quot.sound h)))
    ⟨by
      rintro ⟨x⟩ ⟨y⟩ h
      exact vertex_eq_iff.2 (congrArg Subtype.val h), by
      rintro ⟨_, ⟨t, a⟩, rfl⟩
      exact ⟨vertex H t a, rfl⟩⟩

/-- The vertex of a tetrahedron is the point at its corner. -/
theorem vertexEquiv_vertex (t : H.tri.Tet) (a : Fin 4) :
    vertexEquiv H (vertex H t a) = cornerVertex H t a :=
  rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π) {G : Type*} [AddCommGroup G]

/-- **The shift by a potential is the addition of its coboundary.** -/
theorem toColouring_addCoboundary (Φ : H.Colouring G) (g : (toTetComplex H hπ).Vertex → G) :
    toColouring H (addCoboundary Φ fun v => g (vertexEquiv H v)) hπ =
      (toColouring H Φ hπ).shift g := by
  obtain ⟨d, hd⟩ := exists_forall_vertex_eq fun v => g (vertexEquiv H v)
  have hg : (fun v : cornerSet H => d v) = g := by
    funext v
    obtain ⟨_, ⟨t, a⟩, rfl⟩ := v
    exact hd t a
  rw [← hg]
  exact toColouring_eq_shift H hπ d fun t a b => by rw [hd, hd, ← hg]; rfl

end Published3.Links
