/-
A complex of tetrahedra with a cone on each component of its boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.VertexCones
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# Capping the boundary of a complex of sets of labels

For a piecewise linear 3-manifold spanned on unit vectors, each class of boundary triangles joined
at vertices gets a further unit vector, the apex of a cone on it.

## Main definitions

* `NormalSurfaces.Haken.Capping.lowMap`, `NormalSurfaces.Haken.Capping.apexMap`: the coordinates
  of the old vertices and the apexes over them.
* `NormalSurfaces.Haken.Capping.capComplex`, `NormalSurfaces.Haken.Capping.apexes`.
-/

open Set Geometry Canon Canon.TriangleSurface

namespace NormalSurfaces.Haken.Capping

noncomputable section

open scoped Classical

variable {N : ℕ}

/-- Coordinates followed by zeros. -/
def lowMap (N : ℕ) : (Fin N → ℝ) →L[ℝ] Fin (N + N) → ℝ :=
  ContinuousLinearMap.pi (Fin.addCases (fun a => ContinuousLinearMap.proj a) fun _ => 0)

/-- The first half of the coordinates. -/
def lowPart (N : ℕ) : (Fin (N + N) → ℝ) →L[ℝ] Fin N → ℝ :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Fin.castAdd N a)

/-- The sum of the second half of the coordinates. -/
def height (N : ℕ) : (Fin (N + N) → ℝ) →L[ℝ] ℝ :=
  ∑ a, ContinuousLinearMap.proj (Fin.natAdd N a)

/-- The height is the sum of the last coordinates. -/
theorem height_apply (x : Fin (N + N) → ℝ) : height N x = ∑ a, x (Fin.natAdd N a) := by
  simp [height]

/-- The first half of a point put low is the point. -/
theorem lowPart_lowMap (x : Fin N → ℝ) : lowPart N (lowMap N x) = x := by
  ext a
  simp [lowPart, lowMap]

/-- A point put low has height zero. -/
theorem height_lowMap (x : Fin N → ℝ) : height N (lowMap N x) = 0 := by
  simp [height_apply, lowMap, -Fin.natAdd_eq_addNat]

/-- Putting low is injective. -/
theorem lowMap_injective : Function.Injective (lowMap N) :=
  Function.LeftInverse.injective lowPart_lowMap

/-- A unit vector put low is one. -/
theorem lowMap_unitVertex (a : Fin N) :
    lowMap N (unitVertex a) = unitVertex (Fin.castAdd N a) := by
  ext i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · simp [lowMap, unitVertex_apply]
  · have : (Fin.natAdd N b) ≠ Fin.castAdd N a := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    simp [lowMap, unitVertex_apply, this, -Fin.natAdd_eq_addNat]

variable (F : Set (Finset (Fin N)))

/-- The boundary triangles. -/
def sides : Finset (Finset (Fin N → ℝ)) :=
  boundaryTriangles (topFaces (finite_faces_spanComplex (F := F)) 3)

/-- Being joined by boundary triangles at vertices. -/
def sideRel : Setoid (Fin N → ℝ) :=
  Relation.EqvGen.setoid fun v w => ∃ t ∈ sides F, v ∈ t ∧ w ∈ t

variable [NeZero N]

/-- One label for each class of boundary triangles joined at vertices. -/
def capLabel (v : Fin N → ℝ) : Fin N :=
  Function.invFun (fun a => Quotient.mk (sideRel F) (unitVertex a)) (Quotient.mk (sideRel F) v)

/-- The apex over a boundary vertex. -/
def apex (v : Fin N → ℝ) : Fin (N + N) → ℝ :=
  unitVertex (Fin.natAdd N (capLabel F v))

/-- The linear map that takes each old vertex to the apex over it. -/
def apexMap : (Fin N → ℝ) →L[ℝ] Fin (N + N) → ℝ :=
  ∑ a, (ContinuousLinearMap.proj a).smulRight (apex F (unitVertex a))

variable {F}

/-- Values of the map to the apexes. -/
theorem apexMap_apply (b : Fin N → ℝ) : apexMap F b = ∑ a, b a • apex F (unitVertex a) := by
  simp [apexMap]

/-- An old vertex goes to its apex. -/
theorem apexMap_unitVertex (a : Fin N) : apexMap F (unitVertex a) = apex F (unitVertex a) := by
  simp [apexMap_apply, unitVertex_apply, ite_smul]

/-- An apex has height one. -/
theorem height_apex (v : Fin N → ℝ) : height N (apex F v) = 1 := by
  simp [height_apply, apex, unitVertex_apply]

/-- An apex has nothing in the first half. -/
theorem lowPart_apex (v : Fin N → ℝ) : lowPart N (apex F v) = 0 := by
  ext a
  have : Fin.castAdd N a ≠ Fin.natAdd N (capLabel F v) := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp [lowPart, apex, unitVertex_apply, this, -Fin.natAdd_eq_addNat]

/-- The vertices of one boundary triangle have one apex. -/
theorem apex_eq {t : Finset (Fin N → ℝ)} (ht : t ∈ sides F) {v w : Fin N → ℝ} (hv : v ∈ t)
    (hw : w ∈ t) : apex F v = apex F w := by
  rw [apex, apex, capLabel, capLabel, Quotient.sound
    (s := sideRel F) (Relation.EqvGen.rel v w ⟨t, ht, hv, hw⟩)]

variable (F)

/-- The apexes. -/
def apexes : Finset (Fin (N + N) → ℝ) :=
  (vertices (sides F)).image (apex F)

/-- The sets of labels of the tetrahedra put low and of the cones on the boundary triangles. -/
def capMembers : Set (Finset (Fin (N + N))) :=
  {s | (∃ q ∈ topFaces (finite_faces_spanComplex (F := F)) 3,
      s.map unitVertex = q.image (lowMap N)) ∨
    ∃ t ∈ sides F, s.map unitVertex = t.image (lowMap N) ∪ t.image (apex F)}

/-- The capped complex. -/
def capComplex : SimplicialComplex ℝ (Fin (N + N) → ℝ) := spanComplex (capMembers F)

/-- Being one of the tetrahedra of the capped complex. -/
def IsCapTet (T : Finset (Fin (N + N) → ℝ)) : Prop :=
  (∃ q ∈ topFaces (finite_faces_spanComplex (F := F)) 3, T = q.image (lowMap N)) ∨
    ∃ t ∈ sides F, T = t.image (lowMap N) ∪ t.image (apex F)

/-- The capped complex is finite. -/
theorem finite_faces_capComplex : (capComplex F).faces.Finite :=
  finite_faces_spanComplex

variable {F}

omit [NeZero N] in
/-- A tetrahedron is on unit vectors. -/
theorem exists_eq_unitVertex {q : Finset (Fin N → ℝ)} {v : Fin N → ℝ}
    (hq : q ∈ (spanComplex F).faces) (hv : v ∈ q) : ∃ a, v = unitVertex a := by
  obtain ⟨s, -, rfl⟩ := hq
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
  exact ⟨a, rfl⟩

omit [NeZero N] in
/-- A boundary triangle lies in a tetrahedron. -/
theorem exists_tet_of_mem_sides {t : Finset (Fin N → ℝ)} (ht : t ∈ sides F) :
    ∃ q ∈ topFaces (finite_faces_spanComplex (F := F)) 3, t ⊆ q := by
  obtain ⟨q, hq⟩ := Finset.card_pos.1
    (show 0 < ((topFaces (finite_faces_spanComplex (F := F)) 3).filter (t ⊆ ·)).card by
      rw [← degree, (mem_boundaryTriangles.1 ht).2]; exact one_pos)
  exact ⟨q, (Finset.mem_filter.1 hq).1, (Finset.mem_filter.1 hq).2⟩

/-- The elements of the cone on a boundary triangle. -/
theorem mem_cap_iff {t : Finset (Fin N → ℝ)} (ht : t ∈ sides F) {v : Fin N → ℝ} (hv : v ∈ t)
    {x : Fin (N + N) → ℝ} :
    x ∈ t.image (lowMap N) ∪ t.image (apex F) ↔ (∃ w ∈ t, lowMap N w = x) ∨ x = apex F v := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨v, hv, h.symm⟩⟩
  rintro ⟨w, hw, rfl⟩
  exact apex_eq ht hw hv

/-- A tetrahedron of the capped complex is on unit vectors. -/
theorem IsCapTet.exists_map {T : Finset (Fin (N + N) → ℝ)} (hT : IsCapTet F T) :
    ∃ s : Finset (Fin (N + N)), s.map unitVertex = T := by
  have hrange : (T : Set (Fin (N + N) → ℝ)) ⊆ range unitVertex := by
    intro x hx
    rcases hT with ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨a, rfl⟩ := exists_eq_unitVertex ((mem_topFaces _).1 hq).1 hv
      exact ⟨_, (lowMap_unitVertex a).symm⟩
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨q, hq, htq⟩ := exists_tet_of_mem_sides ht
        obtain ⟨a, rfl⟩ := exists_eq_unitVertex ((mem_topFaces _).1 hq).1 (htq hv)
        exact ⟨_, (lowMap_unitVertex a).symm⟩
      · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
        exact ⟨_, rfl⟩
  refine ⟨Finset.univ.filter fun a => unitVertex a ∈ T, Finset.ext fun x => ?_⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun hx => ?_⟩
  obtain ⟨a, rfl⟩ := hrange hx
  exact ⟨a, hx, rfl⟩

/-- The faces are the nonempty parts of the tetrahedra. -/
theorem mem_faces_capComplex {s : Finset (Fin (N + N) → ℝ)} :
    s ∈ (capComplex F).faces ↔ s.Nonempty ∧ ∃ T, IsCapTet F T ∧ s ⊆ T := by
  constructor
  · rintro ⟨u, ⟨hu, w, hw, huw⟩, rfl⟩
    exact ⟨hu.map, w.map unitVertex, hw, Finset.map_subset_map.2 huw⟩
  · rintro ⟨hs, T, hT, hsT⟩
    obtain ⟨w, rfl⟩ := hT.exists_map
    obtain ⟨u, huw, rfl⟩ := Finset.subset_map_iff.1 hsT
    exact ⟨u, ⟨Finset.map_nonempty.1 hs, w, hT, huw⟩, rfl⟩

/-- A tetrahedron of the capped complex has four vertices. -/
theorem IsCapTet.card_eq {T : Finset (Fin (N + N) → ℝ)} (hT : IsCapTet F T) : T.card = 4 := by
  rcases hT with ⟨q, hq, rfl⟩ | ⟨t, ht, rfl⟩
  · rw [Finset.card_image_of_injective _ lowMap_injective, ((mem_topFaces _).1 hq).2]
  · have h3 := (mem_boundaryTriangles.1 ht).1
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < t.card by omega)
    have : t.image (lowMap N) ∪ t.image (apex F) = insert (apex F v) (t.image (lowMap N)) := by
      ext x
      rw [mem_cap_iff ht hv, Finset.mem_insert, Finset.mem_image, or_comm]
    rw [this, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ lowMap_injective, h3]
    simp only [Finset.mem_image, not_exists, not_and]
    intro w _ h
    simpa [height_apex, height_lowMap] using congrArg (height N) h

/-- The largest faces of the capped complex are its tetrahedra. -/
theorem mem_topFaces_capComplex {T : Finset (Fin (N + N) → ℝ)} :
    T ∈ topFaces (finite_faces_capComplex F) 3 ↔ IsCapTet F T := by
  rw [mem_topFaces, mem_faces_capComplex]
  refine ⟨fun ⟨⟨_, T', hT', hsub⟩, hc⟩ => ?_,
    fun h => ⟨⟨Finset.card_pos.1 (by rw [h.card_eq]; norm_num), T, h, subset_rfl⟩, h.card_eq⟩⟩
  rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hT'.card_eq, hc])]

/-- Points of height zero in a tetrahedron of the capped complex come from below. -/
theorem image_lowPart_eq {T s : Finset (Fin (N + N) → ℝ)} (hT : IsCapTet F T) (hs : s ⊆ T)
    (h0 : ∀ x ∈ s, height N x ≠ 1) : (s.image (lowPart N)).image (lowMap N) = s := by
  ext x
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  have key : ∀ y ∈ s, lowMap N (lowPart N y) = y := fun y hy => by
    rcases hT with ⟨q, -, rfl⟩ | ⟨t, -, rfl⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (hs hy)
      rw [lowPart_lowMap]
    · rcases Finset.mem_union.1 (hs hy) with h | h
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
        rw [lowPart_lowMap]
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
        exact absurd (height_apex w) (h0 _ hy)
  refine ⟨?_, fun hx => ⟨x, hx, key x hx⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [key y hy]

/-- The low vertices of a cone are those of its triangle. -/
theorem subset_of_image_subset_cap {t c : Finset (Fin N → ℝ)}
    (h : c.image (lowMap N) ⊆ t.image (lowMap N) ∪ t.image (apex F)) : c ⊆ t := by
  intro v hv
  rcases Finset.mem_union.1 (h (Finset.mem_image_of_mem _ hv)) with h' | h'
  · exact lowMap_injective.mem_finset_image.1 h'
  · obtain ⟨w, -, e⟩ := Finset.mem_image.1 h'
    simpa [height_apex, height_lowMap] using congrArg (height N) e

/-- A tetrahedron with an apex is a cone on a boundary triangle under it. -/
theorem exists_side_of_height {T : Finset (Fin (N + N) → ℝ)} (hT : IsCapTet F T)
    {α : Fin (N + N) → ℝ} (hα : α ∈ T) (h1 : height N α = 1) :
    ∃ t ∈ sides F, T = t.image (lowMap N) ∪ t.image (apex F) ∧ ∀ v ∈ t, apex F v = α := by
  rcases hT with ⟨q, -, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hα
    simp [height_lowMap] at h1
  · refine ⟨t, ht, rfl, fun v hv => ?_⟩
    rcases (mem_cap_iff ht hv).1 hα with ⟨w, -, rfl⟩ | rfl
    · simp [height_lowMap] at h1
    · rfl

end

end NormalSurfaces.Haken.Capping
