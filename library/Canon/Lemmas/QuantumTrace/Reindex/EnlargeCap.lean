/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.Enlarge

/-!
# Two triangulations of a surface, with two common boundary edges glued to each other

Let `T` and `T'` be two ideal triangulations of a surface `X`, and let two boundary sides of
`T'` be *the same parametrised arcs* as two boundary sides of `T`: a point has the same
parameter on a side of `T'` and on the corresponding side of `T`.  Gluing the two arcs to each
other gives a surface, which is built from `T` as a glued space of triangles
(`Surface.IdealTriangulation.shrinkGlued`).  This file triangulates that same surface by the
faces of `T'`.

## Main definitions and results

* `Surface.IdealTriangulation.capHomeomorph`: the homeomorphism from the glued surface built
  from `T'` onto the glued surface built from `T`, which commutes with the two gluing maps.
* `Surface.IdealTriangulation.capGlued`: the triangulation of the glued surface built from `T`
  by the faces of `T'`; `Surface.IdealTriangulation.capGluedSelfGluing`: it is a self-gluing of
  `T'`, with the same gluing map as for `T`.
* `Surface.IdealTriangulation.capGlued_side_add`: a correspondence of the sides of `T` and `T'`
  passes to the two triangulations of the glued surface, along
  `Surface.IdealTriangulation.glueEdgeEquiv`.
* `Surface.IdealTriangulation.isFlat_shrinkGlued`: the glued surface built from `T` is flat;
  `Surface.IdealTriangulation.IsFlat.contMDiff_shrinkGluedMap` and
  `Surface.IdealTriangulation.IsFlat.preserves_shrinkGluedMap`: the gluing map of a flat
  triangulation is smooth and preserves the orientations.
* `Surface.IdealTriangulation.isSmooth_capGlued`: if `T` is flat and `T'` smooth, the faces of
  `T'` form a smooth triangulation of the glued surface.
-/

open Set Topology Module
open scoped Manifold ContDiff

universe u v t v' t'

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {X : Type u} [TopologicalSpace X] {F : Type v} {E : Type t} {F' : Type v'}
  {E' : Type t'} {T : IdealTriangulation X F E} {T' : IdealTriangulation X F' E'}
  [Small.{u} F] [Small.{u} F'] {f₁ f₂ : F} {k₁ k₂ : Fin 3} {f₁' f₂' : F'} {k₁' k₂' : Fin 3}

omit [Small.{u} F'] in
/-- The map onto the surface with two boundary edges glued is continuous. -/
theorem continuous_shrinkGluedMap {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    Continuous (T.shrinkGluedMap hne) :=
  (IdealRealization.continuous_map _ _ _ _).comp T.toHomeomorph.symm.continuous

omit [Small.{u} F'] in
/-- Points of the two glued sides at the parameters `t` and `1 - t` have the same image in the
surface with the two sides glued. -/
theorem shrinkGluedMap_eq_of_isSidePoint (hne : T.side f₁ k₁ ≠ T.side f₂ k₂) {τ : ℝ} {s s' : X}
    (hs : T.IsSidePoint f₁ k₁ τ s) (hs' : T.IsSidePoint f₂ k₂ (1 - τ) s') :
    T.shrinkGluedMap hne s = T.shrinkGluedMap hne s' := by
  obtain ⟨z, hz2, hz1, rfl⟩ := hs
  obtain ⟨w, hw2, hw1, rfl⟩ := hs'
  have hsumz := idealTriangle_sum z.2 k₁
  have hsumw := idealTriangle_sum w.2 k₂
  rw [shrinkGluedMap_faceMap, shrinkGluedMap_faceMap]
  refine IdealRealization.mk_eq_mk_of_glued ⟨k₁, k₂, fun h => hne ?_, ?_, hz2, hw2, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [(equivShrink F).injective h1, h2]
  · simp only [shrinkGluedSide, Equiv.symm_apply_apply]
    exact (glueEdge_eq_iff hne _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · linarith
  · linarith

variable (T T') in
/-- The faces of the second triangulation, in the surface with two boundary edges glued which
is built from the first triangulation. -/
def capFace {e₁ e₂ : E} (hne : e₁ ≠ e₂) (i : Shrink.{u} F') (x : idealTriangle) :
    IdealRealization (T.shrinkGluedSide hne) :=
  T.shrinkGluedMap hne (T'.faceMap ((equivShrink F').symm i) x)

section Cap

variable (hne : T.side f₁ k₁ ≠ T.side f₂ k₂) (hne' : T'.side f₁' k₁' ≠ T'.side f₂' k₂')
  (h₁ : T.IsBoundaryEdge (T.side f₁ k₁)) (h₂ : T.IsBoundaryEdge (T.side f₂ k₂))
  (h₁' : T'.IsBoundaryEdge (T'.side f₁' k₁')) (h₂' : T'.IsBoundaryEdge (T'.side f₂' k₂'))
  (hp₁ : ∀ τ s, T'.IsSidePoint f₁' k₁' τ s ↔ T.IsSidePoint f₁ k₁ τ s)
  (hp₂ : ∀ τ s, T'.IsSidePoint f₂' k₂' τ s ↔ T.IsSidePoint f₂ k₂ τ s)

include h₁' h₂' hp₁ hp₂ in
/-- A point of the first glued side of the second triangulation and the point of its second
glued side to which it is glued have the same image in the glued surface built from the first
triangulation. -/
theorem capFace_eq_of_side {i j : Shrink.{u} F'} {k l : Fin 3} {x y : idealTriangle}
    (hi : T'.side ((equivShrink F').symm i) k = T'.side f₁' k₁')
    (hj : T'.side ((equivShrink F').symm j) l = T'.side f₂' k₂')
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (e2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k) :
    capFace T T' hne i x = capFace T T' hne j y := by
  obtain ⟨hi1, rfl⟩ := Prod.mk.inj
    (h₁'.unique (y₁ := ((equivShrink F').symm i, k)) (y₂ := (f₁', k₁')) hi rfl)
  obtain ⟨hj1, rfl⟩ := Prod.mk.inj
    (h₂'.unique (y₁ := ((equivShrink F').symm j, l)) (y₂ := (f₂', k₂')) hj rfl)
  have hsumx := idealTriangle_sum x.2 k
  have hpx : T'.IsSidePoint f₁' k ((x : Fin 3 → ℝ) (k + 1))
      (T'.faceMap ((equivShrink F').symm i) x) := ⟨x, hx, rfl, by rw [hi1]⟩
  have hpy : T'.IsSidePoint f₂' l (1 - (x : Fin 3 → ℝ) (k + 1))
      (T'.faceMap ((equivShrink F').symm j) y) := ⟨y, hy, by linarith, by rw [hj1]⟩
  exact shrinkGluedMap_eq_of_isSidePoint hne ((hp₁ _ _).1 hpx) ((hp₂ _ _).1 hpy)

include h₁' h₂' hp₁ hp₂ in
/-- Points which are glued in the glued surface built from the second triangulation have the
same image in the glued surface built from the first one. -/
theorem capFace_eq_of_sideGlued (p q : (_ : Shrink.{u} F') × idealTriangle)
    (h : SideGlued (T'.shrinkGluedSide hne') p q) :
    capFace T T' hne p.1 p.2 = capFace T T' hne q.1 q.2 := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, y⟩ := q
  obtain ⟨k, l, hkl, hs, hx, hy, e1, e2⟩ := h
  rcases (glueEdge_eq_iff hne' _ _).1 hs with a | ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
  · have hglued : SideGlued T'.side ⟨(equivShrink F').symm i, x⟩
        ⟨(equivShrink F').symm j, y⟩ := by
      refine ⟨k, l, fun h => hkl ?_, a, hx, hy, e1, e2⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [(equivShrink F').symm.injective h1, h2]
    exact congrArg (T.shrinkGluedMap hne) (T'.faceMap_eq_faceMap_iff.2 (Or.inr hglued))
  · exact capFace_eq_of_side hne h₁' h₂' hp₁ hp₂ a₁ a₂ hx hy e2
  · exact (capFace_eq_of_side hne h₁' h₂' hp₁ hp₂ a₂ a₁ hy hx e1.symm).symm

variable (T T') in
/-- The map from the surface with two boundary edges glued which is built from the second
triangulation to the one built from the first triangulation: the identity of the given
surface, passed to the quotients. -/
def capMap : IdealRealization (T'.shrinkGluedSide hne') →
    IdealRealization (T.shrinkGluedSide hne) :=
  IdealRealization.lift (capFace T T' hne) (capFace_eq_of_sideGlued hne hne' h₁' h₂' hp₁ hp₂)

/-- The map between the two glued surfaces is continuous. -/
theorem continuous_capMap : Continuous (capMap T T' hne hne' h₁' h₂' hp₁ hp₂) :=
  IdealRealization.continuous_lift _ fun _ =>
    (continuous_shrinkGluedMap hne).comp (T'.continuous_faceMap _)

/-- The map between the two glued surfaces commutes with the gluing maps. -/
theorem capMap_shrinkGluedMap (s : X) :
    capMap T T' hne hne' h₁' h₂' hp₁ hp₂ (T'.shrinkGluedMap hne' s) = T.shrinkGluedMap hne s := by
  obtain ⟨f', x, rfl⟩ := T'.exists_faceMap_eq s
  rw [shrinkGluedMap_faceMap]
  change T.shrinkGluedMap hne (T'.faceMap ((equivShrink F').symm (equivShrink F' f')) x) = _
  rw [Equiv.symm_apply_apply]

/-- The map between the two glued surfaces, on a face of the second triangulation. -/
theorem capMap_mk (f' : F') (x : idealTriangle) :
    capMap T T' hne hne' h₁' h₂' hp₁ hp₂ (IdealRealization.mk _ (equivShrink F' f') x) =
      T.shrinkGluedMap hne (T'.faceMap f' x) := by
  rw [← capMap_shrinkGluedMap hne hne' h₁' h₂' hp₁ hp₂, shrinkGluedMap_faceMap]

variable (T T') in
/-- **The two glued surfaces are the same.**  The surface obtained from `X` by gluing two
boundary arcs to each other, built from the second triangulation, is homeomorphic to the one
built from the first, compatibly with the gluing maps, when the two triangulations parametrise
the two arcs in the same way. -/
def capHomeomorph : IdealRealization (T'.shrinkGluedSide hne') ≃ₜ
    IdealRealization (T.shrinkGluedSide hne) where
  toFun := capMap T T' hne hne' h₁' h₂' hp₁ hp₂
  invFun := capMap T' T hne' hne h₁ h₂ (fun τ s => (hp₁ τ s).symm) (fun τ s => (hp₂ τ s).symm)
  left_inv z := by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    obtain ⟨f', rfl⟩ := (equivShrink F').surjective i
    rw [capMap_mk, capMap_shrinkGluedMap, shrinkGluedMap_faceMap]
  right_inv z := by
    obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    obtain ⟨f, rfl⟩ := (equivShrink F).surjective i
    rw [capMap_mk, capMap_shrinkGluedMap, shrinkGluedMap_faceMap]
  continuous_toFun := continuous_capMap hne hne' h₁' h₂' hp₁ hp₂
  continuous_invFun := continuous_capMap hne' hne h₁ h₂ _ _

variable (T T') in
/-- **The second triangulation of the glued surface.**  The triangulation of the surface with
two boundary arcs glued, built from the first triangulation `T`, by the faces of the second
triangulation `T'`. -/
def capGlued : IdealTriangulation (IdealRealization (T.shrinkGluedSide hne)) F'
    {a : E' // a ≠ T'.side f₂' k₂'} :=
  (T'.shrinkGlued hne' h₁' h₂').congr (capHomeomorph T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂)

/-- The sides of the second triangulation of the glued surface. -/
theorem capGlued_side (f' : F') (k : Fin 3) :
    (capGlued T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂).side f' k = glueEdge hne' (T'.side f' k) :=
  T'.shrinkGlued_side hne' h₁' h₂' f' k

/-- The faces of the second triangulation of the glued surface: the faces of the second
triangulation, followed by the gluing map of the first. -/
theorem capGlued_faceMap (f' : F') (x : idealTriangle) :
    (capGlued T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂).faceMap f' x =
      T.shrinkGluedMap hne (T'.faceMap f' x) :=
  capMap_mk hne hne' h₁' h₂' hp₁ hp₂ f' x

variable (T T') in
/-- **The second triangulation of the glued surface, as a self-gluing.**  The glued surface
built from the first triangulation, triangulated by the faces of the second one, is the second
triangulation with its two boundary arcs glued; the gluing map is the same as for the first
triangulation. -/
def capGluedSelfGluing : SelfGluing T' (capGlued T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂) where
  edge₁ := T'.side f₁' k₁'
  edge₂ := T'.side f₂' k₂'
  faceMap := id
  edgeMap := glueEdge hne'
  map := T.shrinkGluedMap hne
  edge_ne := hne'
  faceMap_bijective := Function.bijective_id
  side_faceMap := capGlued_side hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂
  edgeMap_eq_iff := glueEdge_eq_iff hne'
  isBoundaryEdge₁ := h₁'
  isBoundaryEdge₂ := h₂'
  map_faceMap := fun f' x => (capGlued_faceMap hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂ f' x).symm

/-! ### The labels of the glued surface -/

/-- The bijection between the edges of two surfaces with two boundary edges glued which is
induced by a bijection `σ` of the edges carrying the removed label to the removed label. -/
def glueEdgeEquiv (σ : E ≃ E') {e₂ : E} {e₂' : E'} (h₂ : σ e₂ = e₂') :
    {a : E // a ≠ e₂} ≃ {a : E' // a ≠ e₂'} :=
  σ.subtypeEquiv fun a => by rw [← h₂, Ne, Ne, σ.apply_eq_iff_eq]

omit [TopologicalSpace X] [Small.{u} F] [Small.{u} F'] in
/-- The bijection of the edges of the glued surfaces commutes with the identification of the
two glued edges. -/
theorem glueEdgeEquiv_glueEdge (σ : E ≃ E') {e₁ e₂ : E} {e₁' e₂' : E'} (hne : e₁ ≠ e₂)
    (hne' : e₁' ≠ e₂') (h₁ : σ e₁ = e₁') (h₂ : σ e₂ = e₂') (a : E) :
    glueEdgeEquiv σ h₂ (glueEdge hne a) = glueEdge hne' (σ a) := by
  by_cases ha : a = e₂
  · rw [ha, glueEdge_right, h₂, glueEdge_right]
    exact Subtype.ext h₁
  · have ha' : σ a ≠ e₂' := fun h => ha (σ.injective (h.trans h₂.symm))
    rw [glueEdge_of_ne hne ha, glueEdge_of_ne hne' ha']
    rfl

/-- The sides of the two triangulations of the glued surface correspond, when the sides of the
two given triangulations do: for bijections `σ` of the edges and `τ` of the faces and rotations
`r` such that the side `k + r f` of the face `τ f` of `T'` has the label `σ` of the side `k` of
the face `f` of `T`, the same holds for the glued triangulations, with the same `τ` and `r` and
the bijection of the remaining edges induced by `σ`. -/
theorem capGlued_side_add (σ : E ≃ E') (τ : F → F') (r : F → Fin 3)
    (hσ₁ : σ (T.side f₁ k₁) = T'.side f₁' k₁') (hσ₂ : σ (T.side f₂ k₂) = T'.side f₂' k₂')
    (hside : ∀ f k, T'.side (τ f) (k + r f) = σ (T.side f k)) (f : F) (k : Fin 3) :
    (capGlued T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂).side (τ f) (k + r f) =
      glueEdgeEquiv σ hσ₂ ((T.shrinkGlued hne h₁ h₂).side f k) := by
  rw [capGlued_side, shrinkGlued_side, glueEdgeEquiv_glueEdge σ hne hne' hσ₁ hσ₂, hside]

end Cap

/-! ### Smoothness -/

section Smooth

variable [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
  {o : Manifold.Orientation (𝓡∂ 2) X}

omit [Small.{u} F'] in
/-- The gluing map of two boundary edges of a flat triangulated surface is smooth. -/
theorem IsFlat.contMDiff_shrinkGluedMap (h : T.IsFlat o) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    [Fact (SideLeTwo (T.shrinkGluedSide hne))] :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (T.shrinkGluedMap hne) := by
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  exact (IdealRealization.contMDiff_map _ _ _ _ _).comp h.1

omit [Small.{u} F'] in
/-- The gluing map of two boundary edges of a flat triangulated surface preserves the
orientations. -/
theorem IsFlat.preserves_shrinkGluedMap (h : T.IsFlat o) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    [Fact (SideLeTwo (T.shrinkGluedSide hne))] :
    o.Preserves (IdealRealization.orientation (side := T.shrinkGluedSide hne))
      (T.shrinkGluedMap hne) := by
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have hm := IdealRealization.contMDiff_map (side₁ := T.side)
    (side := T.shrinkGluedSide hne) (equivShrink F) (equivShrink F).injective (glueEdge hne)
    (fun f k => by rw [shrinkGluedSide, Equiv.symm_apply_apply]) ∞
  exact (IdealRealization.preserves_map _ _ _ _).comp h.2 (hm.mdifferentiable (by simp))
    (h.1.mdifferentiable (by simp))

omit [Small.{u} F'] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] in
/-- The surface with two boundary edges glued, triangulated by the given faces, is flat. -/
theorem isFlat_shrinkGlued {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : T.IsBoundaryEdge e₁)
    (h₂ : T.IsBoundaryEdge e₂) [Fact (SideLeTwo (T.shrinkGluedSide hne))] :
    (T.shrinkGlued hne h₁ h₂).IsFlat IdealRealization.orientation :=
  isFlat_ofSideEquiv _ _

/-- **The second triangulation of the glued surface is smooth.**  If the first triangulation is
flat and the second one smooth, the faces of the second one form a smooth triangulation of the
surface with two boundary arcs glued which is built from the first. -/
theorem isSmooth_capGlued (hne : T.side f₁ k₁ ≠ T.side f₂ k₂)
    (hne' : T'.side f₁' k₁' ≠ T'.side f₂' k₂') (h₁ : T.IsBoundaryEdge (T.side f₁ k₁))
    (h₂ : T.IsBoundaryEdge (T.side f₂ k₂)) (h₁' : T'.IsBoundaryEdge (T'.side f₁' k₁'))
    (h₂' : T'.IsBoundaryEdge (T'.side f₂' k₂'))
    (hp₁ : ∀ τ s, T'.IsSidePoint f₁' k₁' τ s ↔ T.IsSidePoint f₁ k₁ τ s)
    (hp₂ : ∀ τ s, T'.IsSidePoint f₂' k₂' τ s ↔ T.IsSidePoint f₂ k₂ τ s)
    [Fact (SideLeTwo (T.shrinkGluedSide hne))] (hflat : T.IsFlat o)
    (hT' : T'.IsSmooth (𝓡∂ 2) o) :
    (capGlued T T' hne hne' h₁ h₂ h₁' h₂' hp₁ hp₂).IsSmooth (𝓡∂ 2)
      IdealRealization.orientation := by
  refine ⟨finrank_euclideanSpace_fin, fun f' => ?_⟩
  obtain ⟨g, hg, hsm, hbas⟩ := hT'.exists_planeMap_comp (hflat.contMDiff_shrinkGluedMap hne)
    (hflat.preserves_shrinkGluedMap hne) finrank_euclideanSpace_fin f'
  exact ⟨g, fun p hp => by rw [hg p hp, capGlued_faceMap], hsm, hbas⟩

end Smooth

end IdealTriangulation

end Surface
