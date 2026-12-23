/-
Gluing two sides of a disjoint union of triangles: the glued surface as a self-gluing and as a
gluing of two parts.
-/
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces
import Canon.Lemmas.Surface.IdealRealization.MapSmooth
import Canon.QuantumTrace.Gluing
import Mathlib.Logic.Small.Basic

/-!
# Gluing two sides of a disjoint union of triangles

Let `lam` be an ideal triangulation of a surface `S` and `e₁ ≠ e₂` two of its boundary edges.
The surface obtained by gluing `e₁` to `e₂` is built here in the universe of `S`, as a glued
space of triangles with its charts, so that `lam` is related to it by a self-gluing
(`Surface.IdealTriangulation.SelfGluing`).  When no two sides of `lam` carry the same label, the
glued surface is also the gluing (`Surface.IdealTriangulation.Gluing`) of the two parts of
`lam` spanned by a set of faces and by its complement, provided `e₁` is a side of the first
part and `e₂` of the second; all these maps are smooth and preserve the orientations when `lam`
is smooth.

## Main definitions

* `Surface.IdealTriangulation.ofSideEquiv`: the triangulation of a glued space of triangles by
  its own triangles, with the faces named through a bijection.
* `Surface.IdealTriangulation.shrinkGlued`, `shrinkGluedSelfGluing`: the surface with two
  boundary edges glued, in the universe of the surface, and the self-gluing onto it.
* `Surface.IdealTriangulation.part`, `partGluing`: the part of a triangulation spanned by a set
  of faces, and the gluing of two complementary parts into the glued surface.
* `Surface.IdealTriangulation.foldMap`: the map which folds a disjoint union of triangles onto
  one of them.
-/

open Set Topology Module
open scoped Manifold ContDiff

universe u v t

noncomputable section

namespace Surface

/-- The condition that no label is carried by three sides is kept when the triangles are renamed
through an injective map. -/
theorem SideLeTwo.comp_injective {ι F E : Type*} {side : F → Fin 3 → E} (h : SideLeTwo side)
    {ε : ι → F} (hε : Function.Injective ε) : SideLeTwo fun i k => side (ε i) k := by
  intro p q r hpq hqr
  have key : ∀ a b : ι × Fin 3, ((ε a.1, a.2) : F × Fin 3) = (ε b.1, b.2) → a = b := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hab
    simp only [Prod.mk.injEq] at hab
    rw [hε hab.1, hab.2]
  rcases h (ε p.1, p.2) (ε q.1, q.2) (ε r.1, r.2) hpq hqr with e | e | e
  · exact Or.inl (key _ _ e)
  · exact Or.inr (Or.inl (key _ _ e))
  · exact Or.inr (Or.inr (key _ _ e))

namespace IdealTriangulation

/-! ### A glued space of triangles with renamed faces -/

section OfSideEquiv

variable {ι F E : Type*} (side : ι → Fin 3 → E) (ε : F ≃ ι)

/-- The triangulation of a glued space of triangles by its own triangles, the faces being named
through a bijection `ε` with the index set of the triangles. -/
def ofSideEquiv (hfin : Finite F) (hsurj : ∀ e, ∃ i k, side i k = e) (hle : SideLeTwo side) :
    IdealTriangulation (IdealRealization side) F E where
  side f k := side (ε f) k
  finite_faces := hfin
  side_surjective e := by
    obtain ⟨i, k, h⟩ := hsurj e
    exact ⟨ε.symm i, k, by rw [Equiv.apply_symm_apply]; exact h⟩
  side_le_two := hle.comp_injective ε.injective
  toHomeomorph := IdealRealization.mapHomeomorph ε (Equiv.refl E) fun _ _ => rfl

variable {side ε}

/-- The sides of the triangulation of a glued space with renamed faces. -/
@[simp]
theorem ofSideEquiv_side (hfin : Finite F) (hsurj : ∀ e, ∃ i k, side i k = e)
    (hle : SideLeTwo side) (f : F) (k : Fin 3) :
    (ofSideEquiv side ε hfin hsurj hle).side f k = side (ε f) k :=
  rfl

/-- The faces of the triangulation of a glued space with renamed faces. -/
@[simp]
theorem ofSideEquiv_faceMap (hfin : Finite F) (hsurj : ∀ e, ∃ i k, side i k = e)
    (hle : SideLeTwo side) (f : F) (x : idealTriangle) :
    (ofSideEquiv side ε hfin hsurj hle).faceMap f x = IdealRealization.mk side (ε f) x :=
  rfl

/-- The triangulation of a glued space of triangles by its own triangles is smooth, for the
orientation given by the charts. -/
theorem isSmooth_ofSideEquiv [hs : Fact (SideLeTwo side)] (hfin : Finite F)
    (hsurj : ∀ e, ∃ i k, side i k = e) :
    (ofSideEquiv side ε hfin hsurj hs.out).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  ⟨finrank_euclideanSpace_fin, fun f =>
    ⟨IdealRealization.planeFace side (ε f),
      fun _ hp => IdealRealization.planeFace_of_mem (ε f) hp,
      IdealRealization.contMDiffOn_planeFace (ε f),
      fun _ hp => IdealRealization.exists_basis_mfderivWithin_planeFace (ε f) hp⟩⟩

end OfSideEquiv

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t}
  (lam : IdealTriangulation S F E) [Small.{u} F]

/-! ### Gluing two boundary edges, in the universe of the surface -/

section ShrinkGlued

variable {e₁ e₂ : E} (hne : e₁ ≠ e₂)

/-- The side labelling of the surface with the edge `e₂` glued to the edge `e₁`, the triangles
being indexed by the copy of the set of faces in the universe of the surface. -/
def shrinkGluedSide : Shrink.{u} F → Fin 3 → {a : E // a ≠ e₂} :=
  fun i k => glueEdge hne (lam.side ((equivShrink F).symm i) k)

/-- After two distinct boundary edges have been identified, no label is carried by three
sides. -/
theorem sideLeTwo_shrinkGluedSide (h₁ : lam.IsBoundaryEdge e₁) (h₂ : lam.IsBoundaryEdge e₂) :
    SideLeTwo (lam.shrinkGluedSide hne) :=
  (lam.sideLeTwo_glueEdge hne h₁ h₂).comp_injective (equivShrink F).symm.injective

/-- The triangulated surface obtained by gluing two distinct boundary edges `e₁` and `e₂` of a
triangulated surface to each other, as a glued space of triangles in the universe of the
surface, with the faces of the given triangulation. -/
def shrinkGlued (h₁ : lam.IsBoundaryEdge e₁) (h₂ : lam.IsBoundaryEdge e₂) :
    IdealTriangulation (IdealRealization (lam.shrinkGluedSide hne)) F {a : E // a ≠ e₂} :=
  ofSideEquiv (lam.shrinkGluedSide hne) (equivShrink F) lam.finite_faces
    (by
      rintro ⟨a, ha⟩
      obtain ⟨f, k, rfl⟩ := lam.side_surjective a
      refine ⟨equivShrink F f, k, ?_⟩
      rw [shrinkGluedSide, Equiv.symm_apply_apply]
      exact glueEdge_of_ne hne ha)
    (lam.sideLeTwo_shrinkGluedSide hne h₁ h₂)

/-- The sides of the surface with two boundary edges glued. -/
theorem shrinkGlued_side (h₁ : lam.IsBoundaryEdge e₁) (h₂ : lam.IsBoundaryEdge e₂) (f : F)
    (k : Fin 3) : (lam.shrinkGlued hne h₁ h₂).side f k = glueEdge hne (lam.side f k) := by
  rw [shrinkGlued, ofSideEquiv_side, shrinkGluedSide, Equiv.symm_apply_apply]

/-- The map from a triangulated surface onto the surface with two of its boundary edges glued:
a point of a face goes to the point of the same face with the same barycentric coordinates. -/
def shrinkGluedMap (s : S) : IdealRealization (lam.shrinkGluedSide hne) :=
  IdealRealization.map (side₁ := lam.side) (equivShrink F) (equivShrink F).injective
    (glueEdge hne) (fun f k => by rw [shrinkGluedSide, Equiv.symm_apply_apply])
    (lam.toHomeomorph.symm s)

/-- The gluing map carries every face onto the face with the same name. -/
theorem shrinkGluedMap_faceMap (f : F) (x : idealTriangle) :
    lam.shrinkGluedMap hne (lam.faceMap f x) =
      IdealRealization.mk (lam.shrinkGluedSide hne) (equivShrink F f) x := by
  simp only [shrinkGluedMap, faceMap, Homeomorph.symm_apply_apply]
  rfl

/-- The self-gluing of a triangulated surface onto the surface obtained by gluing two of its
boundary edges to each other. -/
def shrinkGluedSelfGluing (h₁ : lam.IsBoundaryEdge e₁) (h₂ : lam.IsBoundaryEdge e₂) :
    SelfGluing lam (lam.shrinkGlued hne h₁ h₂) where
  edge₁ := e₁
  edge₂ := e₂
  faceMap := id
  edgeMap := glueEdge hne
  map := lam.shrinkGluedMap hne
  edge_ne := hne
  faceMap_bijective := Function.bijective_id
  side_faceMap := lam.shrinkGlued_side hne h₁ h₂
  edgeMap_eq_iff := glueEdge_eq_iff hne
  isBoundaryEdge₁ := h₁
  isBoundaryEdge₂ := h₂
  map_faceMap := lam.shrinkGluedMap_faceMap hne

end ShrinkGlued

/-! ### The part of a triangulation spanned by a set of faces -/

section Part

variable (P : F → Prop)

/-- The side labelling of the part of a triangulation spanned by the faces with the property
`P`: the labels are the edges that are sides of these faces, and the triangles are indexed by
the copy of the set of these faces in the universe of the surface. -/
def partSide : Shrink.{u} {f : F // P f} → Fin 3 → {e : E // ∃ f, P f ∧ ∃ k, lam.side f k = e} :=
  fun i k => ⟨lam.side ((equivShrink {f : F // P f}).symm i).1 k,
    ((equivShrink {f : F // P f}).symm i).1, ((equivShrink {f : F // P f}).symm i).2, k, rfl⟩

/-- In a part of a triangulation no label is carried by three sides. -/
theorem sideLeTwo_partSide : SideLeTwo (lam.partSide P) := by
  intro p q r hpq hqr
  exact (lam.sideLeTwo.comp_injective (ε := fun i : Shrink.{u} {f : F // P f} =>
    ((equivShrink {f : F // P f}).symm i).1)
    (Subtype.val_injective.comp (equivShrink {f : F // P f}).symm.injective)) p q r
    (congrArg Subtype.val hpq) (congrArg Subtype.val hqr)

instance : Fact (SideLeTwo (lam.partSide P)) := ⟨lam.sideLeTwo_partSide P⟩

/-- The part of a triangulation spanned by the faces with the property `P`, as a glued space of
triangles in the universe of the surface: these faces, glued as they are in the surface. -/
def part : IdealTriangulation (IdealRealization (lam.partSide P)) {f : F // P f}
    {e : E // ∃ f, P f ∧ ∃ k, lam.side f k = e} :=
  ofSideEquiv (lam.partSide P) (equivShrink {f : F // P f})
    (have := lam.finite_faces; inferInstance)
    (by
      rintro ⟨e, f, hf, k, rfl⟩
      refine ⟨equivShrink {f : F // P f} ⟨f, hf⟩, k, Subtype.ext ?_⟩
      simp only [partSide, Equiv.symm_apply_apply])
    (lam.sideLeTwo_partSide P)

/-- The sides of a part of a triangulation. -/
theorem part_side (f : {f : F // P f}) (k : Fin 3) :
    ((lam.part P).side f k : E) = lam.side f.1 k := by
  simp only [part, ofSideEquiv_side, partSide, Equiv.symm_apply_apply]

/-- The faces of a part of a triangulation. -/
theorem part_faceMap (f : {f : F // P f}) (x : idealTriangle) :
    (lam.part P).faceMap f x =
      IdealRealization.mk (lam.partSide P) (equivShrink {f : F // P f} f) x :=
  rfl

/-- The part of a triangulation is smooth, for the orientation given by its charts. -/
theorem isSmooth_part : (lam.part P).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  isSmooth_ofSideEquiv _ _

variable {lam} in
/-- If no two sides of a triangulation carry the same label, the same holds in its parts. -/
theorem part_side_injective (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    Function.Injective fun p : {f : F // P f} × Fin 3 => (lam.part P).side p.1 p.2 := by
  rintro ⟨f, k⟩ ⟨g, l⟩ h
  have h' : lam.side f.1 k = lam.side g.1 l := by
    rw [← lam.part_side P f k, ← lam.part_side P g l]
    exact congrArg Subtype.val h
  have := hinj (a₁ := (f.1, k)) (a₂ := (g.1, l)) h'
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) this.2

end Part

/-! ### The glued surface as a gluing of two complementary parts -/

section PartGluing

variable {e₁ e₂ : E} (hne : e₁ ≠ e₂) (P : F → Prop)

/-- The inclusion of a part of a triangulated surface in the surface with two boundary edges
glued: a point of a face goes to the point of the same face with the same barycentric
coordinates. -/
def partMap : IdealRealization (lam.partSide P) → IdealRealization (lam.shrinkGluedSide hne) :=
  IdealRealization.map (fun i => equivShrink F ((equivShrink {f : F // P f}).symm i).1)
    ((equivShrink F).injective.comp
      (Subtype.val_injective.comp (equivShrink {f : F // P f}).symm.injective))
    (fun a => glueEdge hne a.1)
    (fun i k => show lam.shrinkGluedSide hne _ k = glueEdge hne (lam.partSide P i k).1 by
      simp only [shrinkGluedSide, partSide, Equiv.symm_apply_apply])

/-- The inclusion of a part carries every face onto the face with the same name. -/
theorem partMap_faceMap (f : {f : F // P f}) (x : idealTriangle) :
    lam.partMap hne P ((lam.part P).faceMap f x) =
      IdealRealization.mk (lam.shrinkGluedSide hne) (equivShrink F f.1) x := by
  rw [part_faceMap, partMap, IdealRealization.map_mk, Equiv.symm_apply_apply]

variable {lam}

omit [Small.{u} F] in
/-- When no two sides carry the same label, an edge of a part of the triangulation is not an
edge of the complementary part. -/
theorem part_edge_ne (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (a : {e : E // ∃ f, P f ∧ ∃ k, lam.side f k = e})
    (b : {e : E // ∃ f, ¬ P f ∧ ∃ k, lam.side f k = e}) : a.1 ≠ b.1 := by
  obtain ⟨_, f, hf, k, rfl⟩ := a
  obtain ⟨_, g, hg, l, rfl⟩ := b
  intro h
  have := hinj (a₁ := (f, k)) (a₂ := (g, l)) h
  simp only [Prod.mk.injEq] at this
  exact hg (this.1 ▸ hf)

/-- **The surface with two sides glued, as a gluing of two parts.**  Let no two sides of the
triangulation `lam` carry the same label, let `e₁` be an edge of a face with the property `P`
and `e₂` an edge of a face without it.  Then the surface obtained by gluing `e₁` to `e₂` is the
gluing of the part of `lam` spanned by the faces with the property `P` and of the part spanned
by the other faces, along `e₁` and `e₂`. -/
def partGluing (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (he₁ : ∃ f, P f ∧ ∃ k, lam.side f k = e₁) (he₂ : ∃ f, ¬ P f ∧ ∃ k, lam.side f k = e₂) :
    Gluing (lam.part P) (lam.part fun f => ¬ P f)
      (lam.shrinkGlued hne (isBoundaryEdge_of_injective hinj e₁)
        (isBoundaryEdge_of_injective hinj e₂)) where
  edge₁ := ⟨e₁, he₁⟩
  edge₂ := ⟨e₂, he₂⟩
  faceMap₁ := Subtype.val
  faceMap₂ := Subtype.val
  edgeMap₁ a := glueEdge hne a.1
  edgeMap₂ b := glueEdge hne b.1
  map₁ := lam.partMap hne P
  map₂ := lam.partMap hne fun f => ¬ P f
  faceMap_bijective := by
    classical
    exact (Equiv.sumCompl P).bijective
  side_faceMap₁ f k := by rw [shrinkGlued_side, part_side]
  side_faceMap₂ f k := by rw [shrinkGlued_side, part_side]
  edgeMap₁_injective a b h := by
    rcases (glueEdge_eq_iff hne _ _).1 h with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Subtype.ext h
    · exact absurd h (part_edge_ne P hinj b ⟨e₂, he₂⟩)
    · exact absurd h (part_edge_ne P hinj a ⟨e₂, he₂⟩)
  edgeMap₂_injective a b h := by
    rcases (glueEdge_eq_iff hne _ _).1 h with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact Subtype.ext h
    · exact absurd h.symm (part_edge_ne P hinj ⟨e₁, he₁⟩ a)
    · exact absurd h.symm (part_edge_ne P hinj ⟨e₁, he₁⟩ b)
  edgeMap_eq_iff a b := by
    constructor
    · intro h
      rcases (glueEdge_eq_iff hne _ _).1 h with h | ⟨h, h'⟩ | ⟨h, -⟩
      · exact absurd h (part_edge_ne P hinj a b)
      · exact ⟨Subtype.ext h, Subtype.ext h'⟩
      · exact absurd h (part_edge_ne P hinj a ⟨e₂, he₂⟩)
    · rintro ⟨rfl, rfl⟩
      exact (glueEdge_eq_iff hne _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  isBoundaryEdge₁ := isBoundaryEdge_of_injective (part_side_injective P hinj) _
  isBoundaryEdge₂ := isBoundaryEdge_of_injective (part_side_injective _ hinj) _
  map₁_faceMap := lam.partMap_faceMap hne P
  map₂_faceMap := lam.partMap_faceMap hne fun f => ¬ P f

end PartGluing

/-! ### Folding a disjoint union of triangles onto one of them -/

section Fold

variable {lam} (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F)

/-- The map which folds a triangulated surface without glued sides onto its face `f`, taken as
a part of the triangulation: a point of any face goes to the point of `f` with the same
barycentric coordinates. -/
def foldMap (s : S) : IdealRealization (lam.partSide (· = f)) :=
  IdealRealization.lift
    (fun _ x =>
      IdealRealization.mk (lam.partSide (· = f)) (equivShrink {g : F // g = f} ⟨f, rfl⟩) x)
    (fun p q hpq => (not_sideGlued_of_injective (fun _ _ h => hinj h) p q hpq).elim)
    (lam.toHomeomorph.symm s)

/-- The folding map carries every face onto the face `f`, keeping barycentric coordinates. -/
theorem foldMap_faceMap (g : F) (x : idealTriangle) :
    foldMap hinj f (lam.faceMap g x) = (lam.part (· = f)).faceMap ⟨f, rfl⟩ x := by
  simp only [foldMap, faceMap, Homeomorph.symm_apply_apply]
  rfl

end Fold

/-! ### Smoothness -/

section Smooth

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam} {e₁ e₂ : E} (hne : e₁ ≠ e₂)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The surface with two boundary edges glued is smoothly triangulated, for the orientation
given by its charts. -/
theorem isSmooth_shrinkGlued [Fact (SideLeTwo (lam.shrinkGluedSide hne))]
    (h₁ : lam.IsBoundaryEdge e₁) (h₂ : lam.IsBoundaryEdge e₂) :
    (lam.shrinkGlued hne h₁ h₂).IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
  isSmooth_ofSideEquiv _ _

/-- The gluing map of two sides of a smooth disjoint union of triangles is smooth. -/
theorem IsSmooth.contMDiff_shrinkGluedMap [Fact (SideLeTwo (lam.shrinkGluedSide hne))]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (lam.shrinkGluedMap hne) :=
  h.contMDiff_of_forall_faceMap
    (isSmooth_shrinkGlued hne (isBoundaryEdge_of_injective hinj e₁)
      (isBoundaryEdge_of_injective hinj e₂)) hinj id (lam.shrinkGluedMap_faceMap hne)

/-- The gluing map of two sides of a smooth disjoint union of triangles preserves the
orientations. -/
theorem IsSmooth.preserves_shrinkGluedMap [Fact (SideLeTwo (lam.shrinkGluedSide hne))]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) :
    o.Preserves IdealRealization.orientation (lam.shrinkGluedMap hne) :=
  h.preserves_of_forall_faceMap
    (isSmooth_shrinkGlued hne (isBoundaryEdge_of_injective hinj e₁)
      (isBoundaryEdge_of_injective hinj e₂)) hinj id (lam.shrinkGluedMap_faceMap hne)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inclusion of a part in the surface with two boundary edges glued is smooth. -/
theorem contMDiff_partMap [Fact (SideLeTwo (lam.shrinkGluedSide hne))] (P : F → Prop) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (lam.partMap hne P) :=
  IdealRealization.contMDiff_map _ _ _ _ _

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The inclusion of a part in the surface with two boundary edges glued preserves the
orientations. -/
theorem preserves_partMap [Fact (SideLeTwo (lam.shrinkGluedSide hne))] (P : F → Prop) :
    (IdealRealization.orientation (side := lam.partSide P)).Preserves
      (IdealRealization.orientation (side := lam.shrinkGluedSide hne)) (lam.partMap hne P) :=
  IdealRealization.preserves_map _ _ _ _

/-- The folding map of a smooth disjoint union of triangles onto one of them is smooth. -/
theorem IsSmooth.contMDiff_foldMap (h : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (foldMap hinj f) :=
  h.contMDiff_of_forall_faceMap (lam.isSmooth_part (· = f)) hinj
    (fun _ => (⟨f, rfl⟩ : {g : F // g = f})) (foldMap_faceMap hinj f)

/-- The folding map of a smooth disjoint union of triangles onto one of them preserves the
orientations. -/
theorem IsSmooth.preserves_foldMap (h : lam.IsSmooth (𝓡∂ 2) o)
    (hinj : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) (f : F) :
    o.Preserves IdealRealization.orientation (foldMap hinj f) :=
  h.preserves_of_forall_faceMap (lam.isSmooth_part (· = f)) hinj
    (fun _ => (⟨f, rfl⟩ : {g : F // g = f})) (foldMap_faceMap hinj f)

end Smooth

end IdealTriangulation

end Surface
