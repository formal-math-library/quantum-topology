/-
Triangulable surfaces in the two parts of the library.
-/
import Canon.Lemmas.Links3.Proofs.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.SameSides
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Surface.Triangulable

/-!
# Triangulable surfaces

`Surface.IsTriangulable X` says that the space `X` is glued from finitely many ideal triangles along
all their sides.  `Canon.MarkedSurface.IsTriangulable` says that a marked surface has a marked point
and an ideal triangulation, in which boundary edges are allowed.  So the first notion, for the
surface without its marked points, is the second one for surfaces without boundary.

## Main results

* `Published3.Links.isTriangulable_iff`: the two notions for a marked surface without boundary.
* `Published3.Links.isTriangulable_punctured_iff`: the first notion is the second one together with
  the absence of boundary.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links

variable {M : Canon.MarkedSurface}

/-- If the surface without its marked points is triangulable, the surface has no boundary. -/
theorem boundary_eq_empty_of_isTriangulable (h : Surface.IsTriangulable M.punctured) :
    M.boundary = ∅ := by
  obtain ⟨F, E, T, hT⟩ := h
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  refine Surface.infinite_boundary_of_mem hx (M.marked.finite_toSet.subset fun y hy => ?_)
  by_contra hym
  obtain ⟨e, he, -⟩ := (T.coe_mem_boundary_iff ⟨y, hym⟩).1 hy
  exact hT e he

/-- **Triangulable surfaces.**  A marked surface without boundary is triangulable exactly when it
has a marked point and the surface without its marked points is glued from ideal triangles along all
their sides. -/
theorem isTriangulable_iff (hM : M.boundary = ∅) :
    M.IsTriangulable ↔ M.marked.Nonempty ∧ Surface.IsTriangulable M.punctured := by
  constructor
  · rintro ⟨hne, ⟨T⟩⟩
    refine ⟨hne, _, _, idealTriangulation T, fun e he => ?_⟩
    obtain ⟨x, hx⟩ := (idealTriangulation T).edgeSet_nonempty e
    have := ((idealTriangulation T).forall_coe_mem_boundary_iff e).2 he x hx
    change (x : M.carrier) ∈ M.boundary at this
    rw [hM] at this
    exact this
  · rintro ⟨hne, F, E, T, hT⟩
    refine ⟨hne, ?_⟩
    let o := Manifold.Orientation.ofOther M.orientation
    have ho : (o.restrictOpens M.punctured).Preserves o Subtype.val :=
      Manifold.Orientation.restrictOpens_preserves _ _
    have hS : Surface.IsPuncturedBordered (o.restrictOpens M.punctured) := by
      refine ⟨M.carrier, inferInstance, inferInstance, inferInstance, o, M.marked, M.punctured,
        Diffeomorph.refl _ _ _, inferInstance, inferInstance, M.marked.finite_toSet, hne,
        fun y hy => ?_, rfl, ho⟩
      change y ∈ M.boundary at hy
      rw [hM] at hy
      exact absurd hy (notMem_empty y)
    have hb : (𝓡∂ 2).boundary M.punctured = ∅ := by
      rw [T.boundary_eq_iUnion_edgeSet]
      simp [hT]
    -- a smooth triangulation with the same sides
    obtain ⟨T', -, hs⟩ := T.exists_isSmooth_side_eq (o.restrictOpens M.punctured)
      (hS.isFiniteType hb).2
    have := T'.finite_faces
    have : Finite E := Finite.of_surjective (fun p : F × Fin 3 => T'.side p.1 p.2) fun e =>
      let ⟨f, k, h⟩ := T'.side_surjective e; ⟨(f, k), h⟩
    have := Fintype.ofFinite F
    have := Fintype.ofFinite E
    obtain ⟨T₁, -⟩ := T'.exists_other ho hs
    exact ⟨T₁⟩

/-- **Triangulable surfaces, with boundary allowed.**  The surface without its marked points is
glued from ideal triangles along all their sides, and there is a marked point, exactly when the
marked surface is triangulable and has no boundary. -/
theorem isTriangulable_punctured_iff :
    M.marked.Nonempty ∧ Surface.IsTriangulable M.punctured ↔ M.IsTriangulable ∧ M.boundary = ∅ :=
  ⟨fun h => have hM := boundary_eq_empty_of_isTriangulable h.2
    ⟨(isTriangulable_iff hM).2 h, hM⟩, fun h => (isTriangulable_iff h.2).1 h.1⟩

end Published3.Links
