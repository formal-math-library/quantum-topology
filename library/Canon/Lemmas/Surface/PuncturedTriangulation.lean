/-
Closed triangles glued along their sides, and the restriction of an ideal triangulation given
on the closed surface to the surface without its punctures.
-/
import Canon.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The glued space of closed triangles

* `Surface.eq_triangleCorner`, `Surface.ClosedSideGlued.exists_eq_one_iff`: the corners of the
  closed triangle; the gluing relation relates corners to corners only.
* `Surface.ClosedRealization.mk_toSimplex_eq_iff`: two points of the triangles off the corners
  are identified in the glued space of the closed triangles exactly when they are identified in
  the glued space of the ideal triangles.
* `Surface.ClosedRealization.vertexSet`, `Surface.ClosedRealization.offVertices`: the vertices
  of the glued space, a closed set, and the homeomorphism from the glued space of the ideal
  triangles onto its complement.
* `Surface.PuncturedIdealTriangulation.toIdealTriangulation`: an ideal triangulation of a
  surface with punctures, given on the closed surface, restricts to an ideal triangulation of
  the complement of the punctures.
* `Surface.PuncturedIdealTriangulation.ofSide`: the glued space of a side labelling is
  triangulated by its triangles, with its vertices as punctures.
-/

open Topology

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### Corners -/

/-- The coordinates of a corner of the closed triangle. -/
theorem triangleCorner_apply (i j : Fin 3) :
    (triangleCorner i : Fin 3 → ℝ) j = if j = i then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = _
  rw [Pi.single_apply]

/-- A point of the closed triangle with a coordinate equal to `1` is a corner. -/
theorem eq_triangleCorner {x : stdSimplex ℝ (Fin 3)} {i : Fin 3}
    (h : (x : Fin 3 → ℝ) i = 1) : x = triangleCorner i := by
  obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
  refine DFunLike.ext _ _ fun j => ?_
  rw [triangleCorner_apply]
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith

/-- A point of the closed triangle is a point of the ideal triangle when no coordinate is `1`. -/
def ofSimplex (x : stdSimplex ℝ (Fin 3)) (h : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1) : idealTriangle :=
  ⟨x.1, x.2, fun i hi => h ⟨i, hi⟩⟩

@[simp]
theorem toSimplex_ofSimplex (x : stdSimplex ℝ (Fin 3)) (h : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1) :
    toSimplex (ofSimplex x h) = x :=
  rfl

/-- A point of the ideal triangle is not a corner. -/
theorem not_exists_toSimplex_eq_one (x : idealTriangle) :
    ¬ ∃ i, (toSimplex x : Fin 3 → ℝ) i = 1 := fun ⟨i, hi⟩ => x.2.2 i hi

/-- The corners form a closed subset of the closed triangle. -/
theorem isClosed_iUnion_triangleCorner :
    IsClosed (⋃ i : Fin 3, {triangleCorner i} : Set (stdSimplex ℝ (Fin 3))) :=
  isClosed_iUnion_of_finite fun _ => isClosed_singleton

/-- A point of the closed triangle is one of the corners exactly when a coordinate is `1`. -/
theorem mem_iUnion_triangleCorner_iff {x : stdSimplex ℝ (Fin 3)} :
    x ∈ (⋃ i : Fin 3, {triangleCorner i} : Set (stdSimplex ℝ (Fin 3))) ↔
      ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by rw [triangleCorner_apply, if_pos rfl]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, eq_triangleCorner hi⟩

/-- The ideal triangle is an open subset of the closed triangle. -/
theorem isOpenEmbedding_toSimplex :
    IsOpenEmbedding (toSimplex : idealTriangle → stdSimplex ℝ (Fin 3)) := by
  have hr : Set.range (toSimplex : idealTriangle → stdSimplex ℝ (Fin 3)) =
      (⋃ i : Fin 3, {triangleCorner i})ᶜ := by
    ext x
    rw [Set.mem_compl_iff, mem_iUnion_triangleCorner_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact not_exists_toSimplex_eq_one y
    · intro hx
      exact ⟨ofSimplex x hx, rfl⟩
  refine ⟨⟨⟨?_⟩, fun x y h => Subtype.ext
    (congrArg (fun z : stdSimplex ℝ (Fin 3) => (z : Fin 3 → ℝ)) h)⟩, ?_⟩
  · change instTopologicalSpaceSubtype =
      TopologicalSpace.induced toSimplex instTopologicalSpaceSubtype
    rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose]
    rfl
  · rw [hr]
    exact isClosed_iUnion_triangleCorner.isOpen_compl

/-! ### The gluing relation -/

/-- The gluing relation of the closed triangles relates corners to corners only. -/
theorem ClosedSideGlued.exists_eq_one_iff {p q : (_ : F) × stdSimplex ℝ (Fin 3)}
    (h : ClosedSideGlued side p q) :
    (∃ i, (p.2 : Fin 3 → ℝ) i = 1) ↔ ∃ i, (q.2 : Fin 3 → ℝ) i = 1 := by
  obtain ⟨k, l, -, -, hp, hq, h1, h2⟩ := h
  have sp : (p.2 : Fin 3 → ℝ) k + (p.2 : Fin 3 → ℝ) (k + 1) + (p.2 : Fin 3 → ℝ) (k + 2) = 1 := by
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords p.2
    fin_cases k <;> simp at hs ⊢ <;> linarith
  have sq : (q.2 : Fin 3 → ℝ) l + (q.2 : Fin 3 → ℝ) (l + 1) + (q.2 : Fin 3 → ℝ) (l + 2) = 1 := by
    obtain ⟨-, -, -, hs⟩ := stdSimplex_coords q.2
    fin_cases l <;> simp at hs ⊢ <;> linarith
  have cases3 : ∀ (k i : Fin 3), i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  constructor
  · rintro ⟨i, hi⟩
    rcases cases3 k i with rfl | rfl | rfl
    · exact ⟨l + 1, by rw [h2, hi]⟩
    · exact ⟨l, by rw [h1, hi]⟩
    · rw [hp] at hi
      exact absurd hi zero_ne_one
  · rintro ⟨i, hi⟩
    rcases cases3 l i with rfl | rfl | rfl
    · exact ⟨k + 1, by rw [← h1, hi]⟩
    · exact ⟨k, by rw [← h2, hi]⟩
    · rw [hq] at hi
      exact absurd hi zero_ne_one

/-- Off the corners the gluing relation of the closed triangles is that of the ideal
triangles. -/
theorem closedSideGlued_toSimplex_iff {p q : (_ : F) × idealTriangle} :
    ClosedSideGlued side ⟨p.1, toSimplex p.2⟩ ⟨q.1, toSimplex q.2⟩ ↔ SideGlued side p q :=
  Iff.rfl

/-- Points of the closed triangles in one gluing class are corners together, and off the corners
they are in one gluing class of the ideal triangles. -/
theorem eqvGen_closedSideGlued {a b : (_ : F) × stdSimplex ℝ (Fin 3)}
    (h : Relation.EqvGen (ClosedSideGlued side) a b) :
    ((∃ i, (a.2 : Fin 3 → ℝ) i = 1) ↔ ∃ i, (b.2 : Fin 3 → ℝ) i = 1) ∧
      ∀ (ha : ¬ ∃ i, (a.2 : Fin 3 → ℝ) i = 1) (hb : ¬ ∃ i, (b.2 : Fin 3 → ℝ) i = 1),
        Relation.EqvGen (SideGlued side) ⟨a.1, ofSimplex a.2 ha⟩ ⟨b.1, ofSimplex b.2 hb⟩ := by
  induction h with
  | rel x y hxy => exact ⟨hxy.exists_eq_one_iff, fun _ _ => Relation.EqvGen.rel _ _ hxy⟩
  | refl x => exact ⟨Iff.rfl, fun _ _ => Relation.EqvGen.refl _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun ha hb => (ih.2 hb ha).symm⟩
  | trans x y z _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun ha hc => ?_⟩
    have hb : ¬ ∃ i, (y.2 : Fin 3 → ℝ) i = 1 := fun h => ha (ih1.1.2 h)
    exact (ih1.2 ha hb).trans _ _ _ (ih2.2 hb hc)

namespace ClosedRealization

/-- The projection from the disjoint union of the closed triangles to the glued space is a
quotient map. -/
theorem isQuotientMap_mk :
    IsQuotientMap fun p : (_ : F) × stdSimplex ℝ (Fin 3) => mk side p.1 p.2 :=
  isQuotientMap_quot_mk (r := ClosedSideGlued side)

/-- The map from a closed triangle to the glued space is continuous. -/
theorem continuous_mk (side : F → Fin 3 → E) (f : F) : Continuous (mk side f) :=
  (continuous_quot_mk (r := ClosedSideGlued side)).comp (continuous_sigmaMk (i := f))

/-- Every point of the glued space comes from a point of a triangle. -/
theorem exists_rep (z : ClosedRealization side) :
    ∃ (f : F) (x : stdSimplex ℝ (Fin 3)), mk side f x = z := by
  induction z using Quot.ind with
  | mk p => exact ⟨p.1, p.2, rfl⟩

/-- Points of the triangles that are glued in one step give the same point of the glued
space. -/
theorem mk_eq_mk_of_glued {f g : F} {x y : stdSimplex ℝ (Fin 3)}
    (h : ClosedSideGlued side ⟨f, x⟩ ⟨g, y⟩) : mk side f x = mk side g y :=
  Quot.sound h

/-- The glued space of finitely many closed triangles is compact. -/
instance compactSpace [Finite F] : CompactSpace (ClosedRealization side) :=
  inferInstanceAs (CompactSpace (Quot (ClosedSideGlued side)))

/-- Two points identified in the glued space are corners together. -/
theorem exists_eq_one_iff_of_mk_eq {f g : F} {x y : stdSimplex ℝ (Fin 3)}
    (h : mk side f x = mk side g y) :
    (∃ i, (x : Fin 3 → ℝ) i = 1) ↔ ∃ i, (y : Fin 3 → ℝ) i = 1 :=
  (eqvGen_closedSideGlued (a := ⟨f, x⟩) (b := ⟨g, y⟩) (Quot.eqvGen_exact h)).1

/-- Two points of the triangles off the corners are identified in the glued space of the closed
triangles exactly when they are identified in the glued space of the ideal triangles. -/
theorem mk_toSimplex_eq_iff {f g : F} {x y : idealTriangle} :
    mk side f (toSimplex x) = mk side g (toSimplex y) ↔
      IdealRealization.mk side f x = IdealRealization.mk side g y := by
  constructor
  · intro h
    exact Quot.eqvGen_sound ((eqvGen_closedSideGlued (a := ⟨f, toSimplex x⟩)
      (b := ⟨g, toSimplex y⟩) (Quot.eqvGen_exact h)).2 (not_exists_toSimplex_eq_one x)
        (not_exists_toSimplex_eq_one y))
  · intro h
    have h' : Relation.EqvGen (SideGlued side) ⟨f, x⟩ ⟨g, y⟩ := Quot.eqvGen_exact h
    have key : ∀ p q : (_ : F) × idealTriangle, Relation.EqvGen (SideGlued side) p q →
        mk side p.1 (toSimplex p.2) = mk side q.1 (toSimplex q.2) := by
      intro p q hpq
      induction hpq with
      | rel a b hab => exact Quot.sound hab
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact key _ _ h'

variable (side) in
/-- The vertices of the glued space of closed triangles: the images of the corners. -/
def vertexSet : Set (ClosedRealization side) :=
  Set.range fun c : F × Fin 3 => mk side c.1 (triangleCorner c.2)

/-- A point of a triangle gives a vertex of the glued space exactly when it is a corner. -/
theorem mk_mem_vertexSet_iff {f : F} {x : stdSimplex ℝ (Fin 3)} :
    mk side f x ∈ vertexSet side ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine (exists_eq_one_iff_of_mk_eq hc).1 ⟨c.2, ?_⟩
    rw [triangleCorner_apply, if_pos rfl]
  · rintro ⟨i, hi⟩
    exact ⟨(f, i), by rw [eq_triangleCorner hi]⟩

/-- The set of the vertices of the glued space is closed. -/
theorem isClosed_vertexSet : IsClosed (vertexSet side) := by
  rw [← (isQuotientMap_mk (side := side)).isClosed_preimage, isClosed_sigma_iff]
  intro f
  have h : Sigma.mk f ⁻¹' ((fun p : (_ : F) × stdSimplex ℝ (Fin 3) => mk side p.1 p.2) ⁻¹'
      vertexSet side) = ⋃ i : Fin 3, {triangleCorner i} := by
    ext x
    rw [mem_iUnion_triangleCorner_iff]
    exact mk_mem_vertexSet_iff
  rw [h]
  exact isClosed_iUnion_triangleCorner

variable (side) in
/-- The map from the disjoint union of the ideal triangles to the complement of the vertices of
the glued space of the closed triangles. -/
def offVerticesMap (p : (_ : F) × idealTriangle) :
    ((vertexSet side)ᶜ : Set (ClosedRealization side)) :=
  ⟨mk side p.1 (toSimplex p.2), fun h =>
    not_exists_toSimplex_eq_one p.2 (mk_mem_vertexSet_iff.1 h)⟩

/-- The map from the ideal triangles onto the complement of the vertices is a quotient map. -/
theorem isQuotientMap_offVerticesMap : IsQuotientMap (offVerticesMap side) := by
  have h1 : Continuous fun p : (_ : F) × idealTriangle => mk side p.1 (toSimplex p.2) :=
    continuous_sigma fun f => (continuous_mk side f).comp continuous_toSimplex
  have hc : Continuous (offVerticesMap side) := Continuous.subtype_mk h1 _
  refine ⟨⟨le_antisymm (fun s hs => ?_) hc.coinduced_le⟩, ?_⟩
  · -- the image of `s` in the glued space is open: its trace on every closed triangle is the
    -- image of an open subset of the ideal triangle
    rw [isOpen_coinduced] at hs
    have hopen : IsOpen (Subtype.val '' s : Set (ClosedRealization side)) := by
      rw [← (isQuotientMap_mk (side := side)).isOpen_preimage, isOpen_sigma_iff]
      intro f
      rw [isOpen_sigma_iff] at hs
      have himg : Sigma.mk f ⁻¹' ((fun p : (_ : F) × stdSimplex ℝ (Fin 3) => mk side p.1 p.2) ⁻¹'
          (Subtype.val '' s)) = toSimplex ''
            ((fun x : idealTriangle => (⟨f, x⟩ : (_ : F) × idealTriangle)) ⁻¹'
              (offVerticesMap side ⁻¹' s)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨⟨z, hz⟩, hzs, hzx⟩
          have hzx' : z = mk side f x := hzx
          subst hzx'
          have hx : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1 := fun h => hz (mk_mem_vertexSet_iff.2 h)
          exact ⟨ofSimplex x hx, hzs, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨_, hy, rfl⟩
      rw [himg]
      exact isOpenEmbedding_toSimplex.isOpenMap _ (hs f)
    exact isOpen_induced_iff.2 ⟨_, hopen, Set.preimage_image_eq _ Subtype.val_injective⟩
  · rintro ⟨z, hz⟩
    obtain ⟨f, x, rfl⟩ := exists_rep z
    have hx : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1 := fun h => hz (mk_mem_vertexSet_iff.2 h)
    exact ⟨⟨f, ofSimplex x hx⟩, rfl⟩

variable (side) in
/-- The glued space of the ideal triangles is the glued space of the closed triangles without
its vertices, when no edge is a side three times. -/
noncomputable def offVertices (hs : SideLeTwo side) :
    IdealRealization side ≃ₜ ((vertexSet side)ᶜ : Set (ClosedRealization side)) :=
  IdealRealization.homeomorphOfIsQuotientMap (offVerticesMap side) isQuotientMap_offVerticesMap
    fun p q => by
      rw [← IdealRealization.quot_eq_iff hs]
      change (offVerticesMap side p = offVerticesMap side q) ↔
        IdealRealization.mk side p.1 p.2 = IdealRealization.mk side q.1 q.2
      rw [← mk_toSimplex_eq_iff, Subtype.ext_iff]
      rfl

/-- The point of the glued space of the closed triangles given by a point of the glued space of
the ideal triangles. -/
@[simp]
theorem offVertices_mk (hs : SideLeTwo side) (f : F) (x : idealTriangle) :
    (offVertices side hs (IdealRealization.mk side f x) : ClosedRealization side) =
      mk side f (toSimplex x) :=
  rfl

end ClosedRealization

/-! ### Ideal triangulations on the closed surface -/

namespace PuncturedIdealTriangulation

variable {Sbar : Type*} [TopologicalSpace Sbar] {P : Set Sbar}
  (T : PuncturedIdealTriangulation Sbar P F E)

/-- The characteristic map of the triangle `f`: the map from the closed triangle to `S̄` induced
by the inclusion of the `f`-th triangle. -/
def faceMap (f : F) (x : stdSimplex ℝ (Fin 3)) : Sbar :=
  T.toHomeomorph (ClosedRealization.mk T.side f x)

/-- The characteristic maps of the triangles are continuous. -/
theorem continuous_faceMap (f : F) : Continuous (T.faceMap f) :=
  T.toHomeomorph.continuous.comp (ClosedRealization.continuous_mk T.side f)

/-- The punctures are the image of the vertices of the glued space. -/
theorem image_vertexSet : T.toHomeomorph '' ClosedRealization.vertexSet T.side = P := by
  have h : T.toHomeomorph '' ClosedRealization.vertexSet T.side = Set.range fun c : F × Fin 3 =>
      T.toHomeomorph (ClosedRealization.mk T.side c.1 (triangleCorner c.2)) := by
    rw [ClosedRealization.vertexSet, ← Set.range_comp]
    rfl
  exact h.trans T.range_corner

/-- A point of the glued space goes to a puncture exactly when it is a vertex. -/
theorem toHomeomorph_mem_iff (z : ClosedRealization T.side) :
    T.toHomeomorph z ∈ P ↔ z ∈ ClosedRealization.vertexSet T.side :=
  (Set.ext_iff.1 T.image_vertexSet (T.toHomeomorph z)).symm.trans
    T.toHomeomorph.injective.mem_set_image

/-- A point of a triangle goes to a puncture exactly when it is a corner. -/
theorem faceMap_mem_iff (f : F) (x : stdSimplex ℝ (Fin 3)) :
    T.faceMap f x ∈ P ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 :=
  (T.toHomeomorph_mem_iff _).trans ClosedRealization.mk_mem_vertexSet_iff

/-- The surface of an ideal triangulation given on the closed surface is compact. -/
theorem compactSpace (T : PuncturedIdealTriangulation Sbar P F E) : CompactSpace Sbar :=
  have := T.finite_faces
  T.toHomeomorph.compactSpace

/-- The punctures are finitely many. -/
theorem finite_punctures (T : PuncturedIdealTriangulation Sbar P F E) : P.Finite := by
  have := T.finite_faces
  have h := Set.finite_range fun c : F × Fin 3 =>
    T.toHomeomorph (ClosedRealization.mk T.side c.1 (triangleCorner c.2))
  rwa [T.range_corner] at h

/-- The punctures form a closed set. -/
theorem isClosed_punctures (T : PuncturedIdealTriangulation Sbar P F E) : IsClosed P := by
  have h := T.toHomeomorph.isClosedMap _ (ClosedRealization.isClosed_vertexSet (side := T.side))
  rwa [T.image_vertexSet] at h

/-- **Restriction to the punctured surface.**  An ideal triangulation of the surface `S̄`
punctured at `P`, given by closed triangles glued onto `S̄`, gives an ideal triangulation of
`S = S̄ \ P` by ideal triangles: the same triangles without their corners, with the same
labelling of the sides. -/
noncomputable def toIdealTriangulation : IdealTriangulation (Pᶜ : Set Sbar) F E where
  side := T.side
  finite_faces := T.finite_faces
  side_surjective := T.side_surjective
  side_le_two := T.side_le_two
  toHomeomorph := (ClosedRealization.offVertices T.side T.side_le_two).trans
    (T.toHomeomorph.subtype fun z => by
      rw [Set.mem_compl_iff, Set.mem_compl_iff, T.toHomeomorph_mem_iff])

/-- The labelling of the sides is kept by the restriction. -/
@[simp]
theorem toIdealTriangulation_side : T.toIdealTriangulation.side = T.side :=
  rfl

/-- The characteristic maps of the restriction are those of the closed triangles. -/
@[simp]
theorem coe_toIdealTriangulation_faceMap (f : F) (x : idealTriangle) :
    ((T.toIdealTriangulation.faceMap f x : (Pᶜ : Set Sbar)) : Sbar) =
      T.faceMap f (toSimplex x) :=
  rfl

/-- The glued space of finitely many closed triangles, along a side labelling in which every
edge is one or two sides, is triangulated by these triangles, with its vertices as punctures. -/
def ofSide [Finite F] (side : F → Fin 3 → E) (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hle : SideLeTwo side) :
    PuncturedIdealTriangulation (ClosedRealization side) (ClosedRealization.vertexSet side)
      F E where
  side := side
  finite_faces := inferInstance
  side_surjective := hsurj
  side_le_two := hle
  toHomeomorph := Homeomorph.refl _
  range_corner := rfl

/-- The same triangulation, with the set of the punctures written in another way. -/
def copy (T : PuncturedIdealTriangulation Sbar P F E) (P' : Set Sbar) (h : P' = P) :
    PuncturedIdealTriangulation Sbar P' F E where
  side := T.side
  finite_faces := T.finite_faces
  side_surjective := T.side_surjective
  side_le_two := T.side_le_two
  toHomeomorph := T.toHomeomorph
  range_corner := T.range_corner.trans h.symm

/-- Finitely many closed triangles mapped continuously onto a Hausdorff space, in such a way that
two points of the triangles have the same image exactly when they are in one gluing class,
triangulate it, with the images of the corners as punctures. -/
noncomputable def ofFaceMaps [Finite F] [T2Space Sbar] (side : F → Fin 3 → E)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) (hle : SideLeTwo side)
    (φ : F → stdSimplex ℝ (Fin 3) → Sbar) (hφ : ∀ f, Continuous (φ f))
    (hcover : ∀ s, ∃ f x, φ f x = s)
    (hglue : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued side p q →
      φ p.1 p.2 = φ q.1 q.2)
    (hinj : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), φ p.1 p.2 = φ q.1 q.2 →
      Relation.EqvGen (ClosedSideGlued side) p q)
    (hP : (Set.range fun c : F × Fin 3 => φ c.1 (triangleCorner c.2)) = P) :
    PuncturedIdealTriangulation Sbar P F E where
  side := side
  finite_faces := inferInstance
  side_surjective := hsurj
  side_le_two := hle
  toHomeomorph :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (Quot.lift (fun p : (_ : F) × stdSimplex ℝ (Fin 3) => φ p.1 p.2) hglue :
          ClosedRealization side → Sbar)
        ⟨fun a b h => by
          induction a using Quot.ind with
          | mk p =>
            induction b using Quot.ind with
            | mk q => exact Quot.eqvGen_sound (hinj p q h),
          fun s => by
            obtain ⟨f, x, h⟩ := hcover s
            exact ⟨Quot.mk _ ⟨f, x⟩, h⟩⟩)
      (continuous_quot_lift _ (continuous_sigma hφ))
  range_corner := hP

/-- The characteristic maps of a triangulation built from maps of the triangles are these
maps. -/
@[simp]
theorem ofFaceMaps_toHomeomorph_mk [Finite F] [T2Space Sbar] (side : F → Fin 3 → E)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) (hle : SideLeTwo side)
    (φ : F → stdSimplex ℝ (Fin 3) → Sbar) (hφ : ∀ f, Continuous (φ f))
    (hcover : ∀ s, ∃ f x, φ f x = s)
    (hglue : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued side p q →
      φ p.1 p.2 = φ q.1 q.2)
    (hinj : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), φ p.1 p.2 = φ q.1 q.2 →
      Relation.EqvGen (ClosedSideGlued side) p q)
    (hP : (Set.range fun c : F × Fin 3 => φ c.1 (triangleCorner c.2)) = P) (f : F)
    (x : stdSimplex ℝ (Fin 3)) :
    (ofFaceMaps side hsurj hle φ hφ hcover hglue hinj hP).toHomeomorph
      (ClosedRealization.mk side f x) = φ f x :=
  rfl

end PuncturedIdealTriangulation

end Surface
