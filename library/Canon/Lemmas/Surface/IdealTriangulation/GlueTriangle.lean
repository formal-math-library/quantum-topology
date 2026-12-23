/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.ModelTriangle

/-!
# Gluing a triangle to a boundary edge of a triangulated surface

Let `lam` be an ideal triangulation of a surface `S` and `e` one of its boundary edges.  The
surface obtained by gluing one more triangle, along its side `0`, to the edge `e` is built here
in the universe of `S`, as a glued space of triangles with its charts, so that `lam` and the
model triangle are the two pieces of a gluing (`Surface.IdealTriangulation.Gluing`) onto it.
When `lam` is smooth and none of its sides are glued, the two maps of the gluing are smooth and
preserve the orientations.

## Main definitions and results

* `Surface.ModelTriangle.triangulationULift`: the parametrisation of the model triangle by the
  triangle, with its face and its edges named in any universes.
* `Surface.IdealTriangulation.addTriangle`: the triangulated surface with one more triangle
  glued to the edge `e`; its faces are the faces of `lam` and one more, its edges the edges of
  `lam` and the two free sides of the new triangle.
* `Surface.IdealTriangulation.addTriangleGluing`: the gluing of `lam` and of the model triangle
  onto it.
* `Surface.IdealTriangulation.exists_gluing_modelTriangle`: a smooth triangulated surface
  without glued sides, with an edge, is a piece of a gluing whose other piece is the model
  triangle, with smooth maps which preserve the orientations.
-/

open Set Topology Module
open scoped Manifold ContDiff

universe u v t

noncomputable section

namespace Surface

/-! ### The model triangle with its face and its edges in any universes -/

namespace ModelTriangle

/-- The parametrisation of the model triangle by the ideal triangle, as an ideal triangulation
whose one face is the point of the one-point type of the universe `v` and whose side `k` is the
edge `k`, lifted to the universe `t`. -/
def triangulationULift :
    IdealTriangulation ModelTriangle.{u} PUnit.{v + 1} (ULift.{t} (Fin 3)) where
  side := fun _ k => ULift.up k
  finite_faces := inferInstance
  side_surjective := fun a => ⟨PUnit.unit, a.down, rfl⟩
  side_le_two := fun _ _ _ hpq _ => Or.inl (Prod.ext rfl (ULift.up_injective hpq))
  toHomeomorph := IdealRealization.mapHomeomorph (Equiv.ofUnique PUnit.{v + 1} PUnit.{u + 1})
    Equiv.ulift fun _ _ => rfl

/-- The parametrisation of the model triangle is smooth, and the vertices `0, 1, 2` follow each
other counterclockwise for its orientation. -/
theorem isSmooth_triangulationULift :
    triangulationULift.{u, v, t}.IsSmooth (𝓡∂ 2) orientation :=
  ⟨finrank_euclideanSpace_fin, fun _ =>
    ⟨IdealRealization.planeFace modelTriangleSide PUnit.unit,
      fun _ hp => IdealRealization.planeFace_of_mem PUnit.unit hp,
      IdealRealization.contMDiffOn_planeFace PUnit.unit,
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace PUnit.unit hp⟩⟩

end ModelTriangle

/-! ### The labels of the sides of a new triangle -/

/-- The labels of the sides of a triangle which is glued along its side `0` to the edge `e`:
the side `0` carries the label `e`, and the sides `1` and `2` carry two new labels. -/
def newTriangleSide {E : Type*} (e : E) : Fin 3 → E ⊕ Bool :=
  ![Sum.inl e, Sum.inr true, Sum.inr false]

/-- The three sides of the new triangle carry three different labels. -/
theorem newTriangleSide_injective {E : Type*} (e : E) :
    Function.Injective (newTriangleSide e) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [newTriangleSide] at h ⊢

namespace IdealTriangulation

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t}
  (lam : IdealTriangulation S F E) [Small.{u} F] (e : E)

/-! ### The surface with one more triangle -/

/-- The side labelling of the surface with one more triangle glued along its side `0` to the
edge `e`: the triangles are indexed by the copy of the set of faces in the universe of the
surface and one more index; the sides of the given faces keep their labels, and the new triangle
has the labels `e` and two new ones. -/
def addTriangleSide : Option (Shrink.{u} F) → Fin 3 → E ⊕ Bool
  | some i, k => Sum.inl (lam.side ((equivShrink F).symm i) k)
  | none, k => newTriangleSide e k

/-- The sides of a given face keep their labels. -/
@[simp]
theorem addTriangleSide_some (f : F) (k : Fin 3) :
    lam.addTriangleSide e (some (equivShrink F f)) k = Sum.inl (lam.side f k) := by
  rw [addTriangleSide, Equiv.symm_apply_apply]

variable {lam}

/-- A side of a given face that carries the label of a side of the new triangle lies on the
edge `e`. -/
theorem side_eq_of_addTriangleSide_eq {i : Shrink.{u} F} {k n : Fin 3}
    (h : lam.addTriangleSide e (some i) k = newTriangleSide e n) :
    lam.side ((equivShrink F).symm i) k = e := by
  have h' : (Sum.inl (lam.side ((equivShrink F).symm i) k) : E ⊕ Bool) = newTriangleSide e n := h
  fin_cases n <;> simp [newTriangleSide] at h'
  exact h'

/-- After a triangle has been glued to a boundary edge, no label is carried by three sides. -/
theorem sideLeTwo_addTriangleSide (he : lam.IsBoundaryEdge e) :
    SideLeTwo (lam.addTriangleSide e) := by
  obtain ⟨p₀, -, huniq⟩ := he
  -- two sides of the new triangle with the same label are equal
  have hnew : ∀ k l : Fin 3, newTriangleSide e k = newTriangleSide e l →
      ((none : Option (Shrink.{u} F)), k) = (none, l) := fun k l h =>
    Prod.ext rfl (newTriangleSide_injective e h)
  -- two sides of given faces on the edge `e` are equal
  have hold : ∀ (i j : Shrink.{u} F) (k l : Fin 3), lam.side ((equivShrink F).symm i) k = e →
      lam.side ((equivShrink F).symm j) l = e → (some i, k) = (some j, l) := by
    intro i j k l hi hj
    have h := (huniq ((equivShrink F).symm i, k) hi).trans
      (huniq ((equivShrink F).symm j, l) hj).symm
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (congrArg some ((equivShrink F).symm.injective h.1)) h.2
  rintro ⟨_ | i, k⟩ ⟨_ | j, l⟩ ⟨_ | m, n⟩ hpq hqr
  · exact Or.inl (hnew k l hpq)
  · exact Or.inl (hnew k l hpq)
  · exact Or.inr (Or.inr (hnew k n (hpq.trans hqr)))
  · exact Or.inr (Or.inl (hold j m l n (side_eq_of_addTriangleSide_eq e hpq.symm)
      (side_eq_of_addTriangleSide_eq e (hqr.symm.trans hpq.symm))))
  · exact Or.inr (Or.inl (hnew l n hqr))
  · exact Or.inr (Or.inr (hold i m k n (side_eq_of_addTriangleSide_eq e hpq)
      (side_eq_of_addTriangleSide_eq e hqr.symm)))
  · exact Or.inl (hold i j k l (side_eq_of_addTriangleSide_eq e (hpq.trans hqr))
      (side_eq_of_addTriangleSide_eq e hqr))
  · have h := lam.side_le_two ((equivShrink F).symm i, k) ((equivShrink F).symm j, l)
      ((equivShrink F).symm m, n) (Sum.inl_injective hpq) (Sum.inl_injective hqr)
    have key : ∀ (a b : Shrink.{u} F) (c d : Fin 3),
        (((equivShrink F).symm a, c) : F × Fin 3) = ((equivShrink F).symm b, d) →
        (some a, c) = (some b, d) := by
      intro a b c d hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (congrArg some ((equivShrink F).symm.injective hab.1)) hab.2
    rcases h with h | h | h
    · exact Or.inl (key _ _ _ _ h)
    · exact Or.inr (Or.inl (key _ _ _ _ h))
    · exact Or.inr (Or.inr (key _ _ _ _ h))

/-- The triangulated surface obtained by gluing one more triangle, along its side `0`, to the
boundary edge `e` of a triangulated surface, as a glued space of triangles in the universe of
the surface.  Its faces are the given faces and one more; its edges are the given edges and the
two other sides of the new triangle. -/
def addTriangle (he : lam.IsBoundaryEdge e) :
    IdealTriangulation (IdealRealization (lam.addTriangleSide e)) (Option F) (E ⊕ Bool) :=
  ofSideEquiv (lam.addTriangleSide e) (Equiv.optionCongr (equivShrink F))
    (have := lam.finite_faces; inferInstance)
    (by
      rintro (a | b)
      · obtain ⟨f, k, rfl⟩ := lam.side_surjective a
        exact ⟨some (equivShrink F f), k, lam.addTriangleSide_some e f k⟩
      · cases b
        · exact ⟨none, 2, rfl⟩
        · exact ⟨none, 1, rfl⟩)
    (sideLeTwo_addTriangleSide e he)

/-- The sides of a given face in the surface with one more triangle. -/
theorem addTriangle_side_some (he : lam.IsBoundaryEdge e) (f : F) (k : Fin 3) :
    (addTriangle e he).side (some f) k = Sum.inl (lam.side f k) :=
  lam.addTriangleSide_some e f k

/-- The sides of the new triangle. -/
theorem addTriangle_side_none (he : lam.IsBoundaryEdge e) (k : Fin 3) :
    (addTriangle e he).side none k = newTriangleSide e k :=
  rfl

/-- The faces of the surface with one more triangle are its own triangles. -/
theorem addTriangle_faceMap (he : lam.IsBoundaryEdge e) (f : Option F) (x : idealTriangle) :
    (addTriangle e he).faceMap f x =
      IdealRealization.mk (lam.addTriangleSide e) (Equiv.optionCongr (equivShrink F) f) x :=
  rfl

variable (lam) in
/-- The inclusion of a triangulated surface in the surface with one more triangle: a point of a
face goes to the point of the same face with the same barycentric coordinates. -/
def addTriangleMap (s : S) : IdealRealization (lam.addTriangleSide e) :=
  IdealRealization.map (side₁ := lam.side) (fun f => some (equivShrink F f))
    ((Option.some_injective _).comp (equivShrink F).injective) Sum.inl
    (fun f k => lam.addTriangleSide_some e f k) (lam.toHomeomorph.symm s)

/-- The inclusion of the surface carries every face onto the face with the same name. -/
theorem addTriangleMap_faceMap (f : F) (x : idealTriangle) :
    lam.addTriangleMap e (lam.faceMap f x) =
      IdealRealization.mk (lam.addTriangleSide e) (some (equivShrink F f)) x := by
  simp only [addTriangleMap, faceMap, Homeomorph.symm_apply_apply]
  rfl

variable (lam) in
/-- The inclusion of the model triangle in the surface with one more triangle, onto the new
triangle: a point goes to the point with the same barycentric coordinates. -/
def newTriangleMap : ModelTriangle.{u} → IdealRealization (lam.addTriangleSide e) :=
  IdealRealization.map (side₁ := modelTriangleSide.{u}) (fun _ => none)
    (fun _ _ _ => Subsingleton.elim _ _) (newTriangleSide e) fun _ _ => rfl

/-- The inclusion of the model triangle carries the triangle onto the new triangle. -/
theorem newTriangleMap_mk (x : idealTriangle) :
    lam.newTriangleMap e (IdealRealization.mk modelTriangleSide PUnit.unit x) =
      IdealRealization.mk (lam.addTriangleSide e) none x :=
  rfl

/-- **A triangle glued to an edge, as a gluing.**  Let `e` be a boundary edge of the
triangulation `lam`.  The surface with one more triangle glued along its side `0` to the edge
`e` is the gluing of `lam` and of the model triangle along `e` and the side `0`. -/
def addTriangleGluing (he : lam.IsBoundaryEdge e) :
    Gluing lam ModelTriangle.triangulationULift.{u, v, t} (addTriangle e he) where
  edge₁ := e
  edge₂ := ULift.up 0
  faceMap₁ := some
  faceMap₂ := fun _ => none
  edgeMap₁ := Sum.inl
  edgeMap₂ := fun b => newTriangleSide e b.down
  map₁ := lam.addTriangleMap e
  map₂ := lam.newTriangleMap e
  faceMap_bijective := (Equiv.optionEquivSumPUnit F).symm.bijective
  side_faceMap₁ := addTriangle_side_some e he
  side_faceMap₂ := fun _ k => addTriangle_side_none e he k
  edgeMap₁_injective := Sum.inl_injective
  edgeMap₂_injective := (newTriangleSide_injective e).comp ULift.down_injective
  edgeMap_eq_iff := by
    rintro a ⟨k⟩
    fin_cases k <;> simp [newTriangleSide, ULift.ext_iff]
  isBoundaryEdge₁ := he
  isBoundaryEdge₂ := ⟨(PUnit.unit, 0), rfl, fun _ hp => Prod.ext rfl (ULift.up_injective hp)⟩
  map₁_faceMap := lam.addTriangleMap_faceMap e
  map₂_faceMap := fun _ x => lam.newTriangleMap_mk e x

/-! ### Smoothness -/

/-- The surface with one more triangle is smoothly triangulated, for the orientation given by
its charts. -/
theorem isSmooth_addTriangle [Fact (SideLeTwo (lam.addTriangleSide e))]
    (he : lam.IsBoundaryEdge e) :
    (addTriangle e he).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  isSmooth_ofSideEquiv _ _

/-- The inclusion of the model triangle in the surface with one more triangle is smooth. -/
theorem contMDiff_newTriangleMap [Fact (SideLeTwo (lam.addTriangleSide e))] :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (lam.newTriangleMap e) :=
  IdealRealization.contMDiff_map _ _ _ _ _

/-- The inclusion of the model triangle in the surface with one more triangle preserves the
orientations. -/
theorem preserves_newTriangleMap [Fact (SideLeTwo (lam.addTriangleSide e))] :
    ModelTriangle.orientation.{u}.Preserves
      (IdealRealization.orientation (side := lam.addTriangleSide e)) (lam.newTriangleMap e) :=
  IdealRealization.preserves_map _ _ _ _

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The inclusion of a smooth triangulated surface without glued sides in the surface with one
more triangle is smooth. -/
theorem IsSmooth.contMDiff_addTriangleMap [Fact (SideLeTwo (lam.addTriangleSide e))]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (lam.addTriangleMap e) :=
  h.contMDiff_of_forall_faceMap (isSmooth_addTriangle e (isBoundaryEdge_of_injective hside e))
    hside some (lam.addTriangleMap_faceMap e)

/-- The inclusion of a smooth triangulated surface without glued sides in the surface with one
more triangle preserves the orientations. -/
theorem IsSmooth.preserves_addTriangleMap [Fact (SideLeTwo (lam.addTriangleSide e))]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    o.Preserves (IdealRealization.orientation (side := lam.addTriangleSide e))
      (lam.addTriangleMap e) :=
  h.preserves_of_forall_faceMap (isSmooth_addTriangle e (isBoundaryEdge_of_injective hside e))
    hside some (lam.addTriangleMap_faceMap e)

end IdealTriangulation

namespace IdealTriangulation

/-- **Gluing a triangle to an edge.**  A smooth triangulated surface `(S, lam)` none of whose
sides are glued, with an edge `e`, is one of the two pieces of a gluing whose other piece is the
model triangle, glued along its side `0` to `e`, and whose glued surface is a glued space of
triangles with its own charts and orientation, triangulated by its own triangles; the two maps
of the gluing are smooth and preserve the orientations. -/
theorem exists_gluing_modelTriangle {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
    {lam : IdealTriangulation S F E} (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (e : E) :
    ∃ (Fm : Type u) (sideQ : Fm → Fin 3 → E ⊕ Bool) (_ : Fact (SideLeTwo sideQ))
      (lamQ : IdealTriangulation (IdealRealization sideQ) (Option F) (E ⊕ Bool))
      (lam₂ : IdealTriangulation ModelTriangle.{u} PUnit.{v + 1} (ULift.{t} (Fin 3)))
      (G : Gluing lam lam₂ lamQ) (φ : Option F → Fm),
      Function.Injective φ ∧
      (∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x) ∧
      lamQ.IsSmooth (𝓡∂ 2) (IdealRealization.orientation (side := sideQ)) ∧
      lam₂.IsSmooth (𝓡∂ 2) ModelTriangle.orientation ∧
      (∀ k, lam₂.side PUnit.unit k = ULift.up k) ∧
      G.edge₁ = e ∧ G.edge₂ = ULift.up 0 ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁ ∧
      o.Preserves (IdealRealization.orientation (side := sideQ)) G.map₁ ∧
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂ ∧
      ModelTriangle.orientation.Preserves (IdealRealization.orientation (side := sideQ))
        G.map₂ := by
  have := lam.finite_faces
  have : Small.{u} F := Countable.toSmall F
  have he : lam.IsBoundaryEdge e := isBoundaryEdge_of_injective hside e
  have hs : Fact (SideLeTwo (lam.addTriangleSide e)) := ⟨sideLeTwo_addTriangleSide e he⟩
  exact ⟨Option (Shrink.{u} F), lam.addTriangleSide e, hs, addTriangle e he,
    ModelTriangle.triangulationULift, addTriangleGluing e he,
    Equiv.optionCongr (equivShrink F), (Equiv.optionCongr (equivShrink F)).injective,
    addTriangle_faceMap e he, isSmooth_addTriangle e he,
    ModelTriangle.isSmooth_triangulationULift, fun _ => rfl, rfl, rfl,
    h.contMDiff_addTriangleMap e hside, h.preserves_addTriangleMap e hside,
    contMDiff_newTriangleMap e, preserves_newTriangleMap e⟩

end IdealTriangulation

end Surface
