/-
The Euler characteristic of a surface with an ideal triangulation: edges minus twice the faces.
-/
import Canon.Lemmas.SingularHomology.EulerCover
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic of a triangulated surface

A space with an ideal triangulation is covered by the interiors of its faces and by neighbourhoods
of its edges.  These are two families of disjoint contractible open sets, and the part covered
twice consists of one contractible piece for each side of each face.  The Mayer–Vietoris sequence
then gives the Euler characteristic: the number of edges minus twice the number of faces.

## Main results

* `Surface.IdealTriangulation.eulerCharacteristic_eq`: `χ(S) = |E| - 2 |F|`.
* `Surface.IdealTriangulation.card_edges_eq`, `card_faces_eq`: with `d` boundary edges there are
  `-3 χ(S) + 2 d` edges and `-2 χ(S) + d` faces.
* `Surface.IdealTriangulation.card_edges_eq_card_edges`, `card_faces_eq_card_faces`: all ideal
  triangulations of one surface have the same numbers of edges and of faces.
-/

universe u

open Topology Set
open scoped Manifold

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### Contractible chart domains -/

/-- A nonempty subset of the source of a chart of the glued space is contractible when its image
in the plane is convex. -/
theorem contractibleSpace_of_convex_image
    (c : OpenPartialHomeomorph (IdealRealization side) (EuclideanHalfSpace 2))
    {s : Set (IdealRealization side)} (hs : s ⊆ c.source) (hne : s.Nonempty)
    (hconv : Convex ℝ (Subtype.val '' (c '' s))) : ContractibleSpace s :=
  have : ContractibleSpace (Subtype.val '' (c '' s)) :=
    hconv.contractibleSpace ((hne.image c).image _)
  ((c.homeomorphOfImageSubsetSource hs rfl).trans
    (IsEmbedding.subtypeVal.homeomorphImage (c '' s))).contractibleSpace

/-- The part of a convex set of the plane that lies in the half-plane is convex. -/
theorem convex_coe_image_halfSpace {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : Convex ℝ A) :
    Convex ℝ (Subtype.val '' {y : EuclideanHalfSpace 2 | y.1 ∈ A}) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ a b ha hb hab
  refine ⟨⟨a • y.1 + b • y'.1, ?_⟩, hA hy hy' ha hb hab, rfl⟩
  have h := y.2
  have h' := y'.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

/-- The region `Surface.IdealRealization.faceRegion` is convex. -/
theorem convex_faceRegion : Convex ℝ faceRegion := by
  rw [convex_iff_forall_pos]
  rintro v ⟨h1, h2, h3⟩ w ⟨h1', h2', h3'⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · nlinarith [mul_pos ha h1, mul_pos hb h1']
  · nlinarith [mul_pos ha (neg_pos.2 h2), mul_pos hb (neg_pos.2 h2')]
  · nlinarith [mul_pos ha (sub_pos.2 h3), mul_pos hb (sub_pos.2 h3')]

/-- The region `Surface.edgeRegion` is convex. -/
theorem convex_edgeRegion : Convex ℝ edgeRegion := by
  rw [convex_iff_forall_pos]
  rintro v ⟨h1, h2, h3, h4⟩ w ⟨h1', h2', h3', h4'⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · nlinarith [mul_pos ha (sub_pos.2 h1), mul_pos hb (sub_pos.2 h1')]
  · nlinarith [mul_pos ha (sub_pos.2 h2), mul_pos hb (sub_pos.2 h2')]
  · nlinarith [mul_pos ha (sub_pos.2 h3), mul_pos hb (sub_pos.2 h3')]
  · nlinarith [mul_pos ha (sub_pos.2 h4), mul_pos hb (sub_pos.2 h4')]

/-! ### The pieces of the cover -/

/-- The points of the interior of the face `p.1` that are near its side `p.2`. -/
def sideNhd (side : F → Fin 3 → E) (p : F × Fin 3) : Set (IdealRealization side) :=
  {z | ∃ x : idealTriangle, mk side p.1 x = z ∧ (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ NearSide x p.2}

/-- The trace on the triangle `g` of the points of the interior of a face near one of its
sides. -/
theorem mk_mem_sideNhd_iff (hs : SideLeTwo side) {p : F × Fin 3} {g : F} {x : idealTriangle} :
    mk side g x ∈ sideNhd side p ↔
      g = p.1 ∧ (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ NearSide x p.2 := by
  constructor
  · rintro ⟨y, hy, hpos, hnear⟩
    rcases (mk_eq_mk_iff hs).1 hy with ⟨rfl, rfl⟩ | h
    · exact ⟨rfl, hpos, hnear⟩
    · exact absurd h (not_sideGlued_of_pos (p := ⟨p.1, y⟩) hpos)
  · rintro ⟨rfl, hpos, hnear⟩
    exact ⟨x, rfl, hpos, hnear⟩

/-- The set of points of the interior of a face near one of its sides is open. -/
theorem isOpen_sideNhd (hs : SideLeTwo side) (p : F × Fin 3) : IsOpen (sideNhd side p) := by
  rw [isOpen_iff]
  intro g
  have h : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  by_cases hg : g = p.1
  · have : {x : idealTriangle | mk side g x ∈ sideNhd side p}
        = (⋂ i : Fin 3, {x : idealTriangle | 0 < (x : Fin 3 → ℝ) i}) ∩
          {x : idealTriangle | NearSide x p.2} := by
      ext x
      simp [mk_mem_sideNhd_iff hs, hg]
    rw [this]
    exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (h i)).inter
      (isOpen_nearSide p.2)
  · have : {x : idealTriangle | mk side g x ∈ sideNhd side p} = ∅ := by
      ext x
      simp [mk_mem_sideNhd_iff hs, hg]
    rw [this]
    exact isOpen_empty

/-- The interiors of two different faces are disjoint. -/
theorem faceNhd_disjoint (hs : SideLeTwo side) {f f' : F} {z : IdealRealization side}
    (h : z ∈ faceNhd side f) (h' : z ∈ faceNhd side f') : f = f' := by
  obtain ⟨x, rfl, -⟩ := h
  exact eq_of_mk_mem_faceNhd hs h'

/-- The pieces of the interiors of the faces near two different sides are disjoint. -/
theorem sideNhd_disjoint (hs : SideLeTwo side) {p p' : F × Fin 3} {z : IdealRealization side}
    (h : z ∈ sideNhd side p) (h' : z ∈ sideNhd side p') : p = p' := by
  obtain ⟨x, rfl, -, hnear⟩ := h
  obtain ⟨h1, -, hnear'⟩ := (mk_mem_sideNhd_iff hs).1 h'
  exact Prod.ext h1 (hnear.unique hnear')

/-- The interiors of the faces and the neighbourhoods of the edges cover the glued space. -/
theorem iUnion_faceNhd_union_iUnion_edgeNhd (hs : SideLeTwo side) :
    (⋃ f, faceNhd side f) ∪ ⋃ e, edgeNhd side e = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨c, hc | hc, hz⟩ := exists_chart hs z
  · obtain ⟨f, rfl⟩ := hc
    exact Or.inl (mem_iUnion.2 ⟨f, hz⟩)
  · obtain ⟨f, k, rfl⟩ := hc
    exact Or.inr (mem_iUnion.2 ⟨side f k, hz⟩)

/-- The interiors of the faces meet the neighbourhoods of the edges in the pieces near the sides
of the faces. -/
theorem iUnion_faceNhd_inter_iUnion_edgeNhd (hs : SideLeTwo side) :
    (⋃ f, faceNhd side f) ∩ ⋃ e, edgeNhd side e = ⋃ p, sideNhd side p := by
  ext z
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨f, x, rfl, hpos⟩, e, he⟩
    obtain ⟨j, hj, -⟩ := (mk_mem_edgeNhd_iff hs).1 he
    exact ⟨(f, j), x, rfl, hpos, hj⟩
  · rintro ⟨p, x, rfl, hpos, hj⟩
    exact ⟨⟨p.1, x, rfl, hpos⟩, side p.1 p.2, p.1, x, p.2, rfl, hj, rfl⟩

/-! ### The pieces are contractible -/

/-- The chart of the interior of a face at an interior point of that face: the coordinates adapted
to the side `0`. -/
theorem coe_faceChart_mk (hs : SideLeTwo side) {f : F} {x : idealTriangle}
    (hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i) :
    (faceChart hs f (mk side f x)).1 = sideCoord 0 x := by
  have h := sideCoord_mem_faceRegion x.2 hpos
  change ((𝓡∂ 2).symm (faceChartMap side f (mk side f x))).1 = _
  rw [faceChartMap_mk, faceChartFun_of_pos hpos, coe_modelSymm h.1.le]

/-- A point of the ideal triangle near its side `k`, with positive coordinates. -/
theorem exists_pos_nearSide (k : Fin 3) :
    ∃ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ NearSide x k := by
  have hv : (!₂[1 / 4, -(3 / 8)] : EuclideanSpace ℝ (Fin 2)) ∈ edgeRegion := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  obtain ⟨hmem, hnear⟩ := sidePoint_mem_idealTriangle hv (by norm_num) k
  refine ⟨⟨_, hmem⟩, fun i => ?_, hnear⟩
  have key : i = k ∨ i = k + 1 ∨ i = k + 2 := by
    fin_cases i <;> fin_cases k <;> simp
  rcases key with rfl | rfl | rfl
  · change 0 < sidePoint i _ i
    rw [sidePoint_self]
    norm_num
  · change 0 < sidePoint k _ (k + 1)
    rw [sidePoint_add_one]
    norm_num
  · change 0 < sidePoint k _ (k + 2)
    rw [sidePoint_add_two]
    norm_num

/-- The interior of a face is contractible. -/
theorem contractibleSpace_faceNhd (hs : SideLeTwo side) (f : F) :
    ContractibleSpace (faceNhd side f) := by
  obtain ⟨x, hpos, -⟩ := exists_pos_nearSide 0
  refine contractibleSpace_of_convex_image (faceChart hs f) subset_rfl ⟨_, x, rfl, hpos⟩ ?_
  have h : faceChart hs f '' faceNhd side f = {y | y.1 ∈ faceRegion} :=
    (faceChart hs f).image_source_eq_target
  rw [h]
  exact convex_coe_image_halfSpace convex_faceRegion

/-- The neighbourhood of an edge that is a side of a face is contractible. -/
theorem contractibleSpace_edgeNhd (hs : SideLeTwo side) (f : F) (k : Fin 3) :
    ContractibleSpace (edgeNhd side (side f k)) := by
  obtain ⟨x, -, hnear⟩ := exists_pos_nearSide k
  refine contractibleSpace_of_convex_image (edgeChart hs f k) subset_rfl
    ⟨_, f, x, k, rfl, hnear, rfl⟩ ?_
  have h : edgeChart hs f k '' edgeNhd side (side f k)
      = {y | y.1 - edgeShift side f k ∈ edgeRegion} :=
    (edgeChart hs f k).image_source_eq_target
  rw [h]
  refine convex_coe_image_halfSpace (A := {v | v - edgeShift side f k ∈ edgeRegion}) ?_
  have h' : {v : EuclideanSpace ℝ (Fin 2) | v - edgeShift side f k ∈ edgeRegion}
      = (fun v => v + -edgeShift side f k) ⁻¹' edgeRegion := by
    ext v
    simp [sub_eq_add_neg]
  rw [h']
  exact convex_edgeRegion.translate_preimage_left _

/-- The piece of the interior of a face near one of its sides is contractible. -/
theorem contractibleSpace_sideNhd (hs : SideLeTwo side) (p : F × Fin 3) :
    ContractibleSpace (sideNhd side p) := by
  obtain ⟨x, hpos, hnear⟩ := exists_pos_nearSide p.2
  refine contractibleSpace_of_convex_image (faceChart hs p.1)
    (fun z hz => ?_) ⟨_, x, rfl, hpos, hnear⟩ ?_
  · obtain ⟨y, rfl, hy, -⟩ := hz
    exact ⟨y, rfl, hy⟩
  · rw [convex_iff_forall_pos]
    rintro _ ⟨_, ⟨_, ⟨x, rfl, hx, hxj⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨y, rfl, hy, hyj⟩, rfl⟩, rfl⟩
      a b ha hb hab
    have hmem : a • (x : Fin 3 → ℝ) + b • (y : Fin 3 → ℝ) ∈ idealTriangle :=
      convex_idealTriangle x.2 y.2 ha.le hb.le hab
    have hzpos : ∀ i, 0 < (a • (x : Fin 3 → ℝ) + b • (y : Fin 3 → ℝ)) i := fun i => by
      have h1 := mul_pos ha (hx i)
      have h2 := mul_pos hb (hy i)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hznear : NearSide (a • (x : Fin 3 → ℝ) + b • (y : Fin 3 → ℝ)) p.2 := by
      constructor <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · nlinarith [mul_pos ha (sub_pos.2 hxj.1), mul_pos hb (sub_pos.2 hyj.1)]
      · nlinarith [mul_pos ha (sub_pos.2 hxj.2), mul_pos hb (sub_pos.2 hyj.2)]
    refine ⟨faceChart hs p.1 (mk side p.1 ⟨_, hmem⟩),
      ⟨_, ⟨⟨_, hmem⟩, rfl, hzpos, hznear⟩, rfl⟩, ?_⟩
    rw [coe_faceChart_mk hs hzpos, coe_faceChart_mk hs hx, coe_faceChart_mk hs hy]
    ext i
    fin_cases i <;> simp [sideCoord]
    ring

end IdealRealization

namespace IdealTriangulation

open AlgebraicTopology IdealRealization

variable {S : Type u} [TopologicalSpace S] {F E : Type*}

/-- The **Euler characteristic** of a space with an ideal triangulation is the number of edges
minus twice the number of faces. -/
theorem eulerCharacteristic_eq (T : IdealTriangulation S F E) :
    eulerCharacteristic S = (Nat.card E : ℤ) - 2 * Nat.card F := by
  have := T.finite_faces
  have := T.finite_edges
  have hs := T.sideLeTwo
  have : ∀ f, ContractibleSpace (faceNhd T.side f) := contractibleSpace_faceNhd hs
  have : ∀ e, ContractibleSpace (edgeNhd T.side e) := fun e => by
    obtain ⟨f, k, rfl⟩ := T.side_surjective e
    exact contractibleSpace_edgeNhd hs f k
  have : ∀ p, ContractibleSpace (sideNhd T.side p) := contractibleSpace_sideNhd hs
  rw [eulerCharacteristic_eq_of_homeomorph_of_contractible_cover T.toHomeomorph
    (faceNhd T.side) (edgeNhd T.side) (sideNhd T.side) (isOpen_faceNhd hs) (isOpen_edgeNhd hs)
    (isOpen_sideNhd hs) (fun _ _ _ => faceNhd_disjoint hs) (fun _ _ _ => edgeNhd_disjoint hs)
    (fun _ _ _ => sideNhd_disjoint hs) (iUnion_faceNhd_union_iUnion_edgeNhd hs)
    (iUnion_faceNhd_inter_iUnion_edgeNhd hs), Nat.card_prod, Nat.card_fin]
  push_cast
  ring

/-- The number of edges of an ideal triangulation is the number of its interior edges plus the
number of its boundary edges. -/
theorem card_edges_eq_add (T : IdealTriangulation S F E) :
    Nat.card E =
      Nat.card {e : E // ¬ T.IsBoundaryEdge e} + Nat.card {e : E // T.IsBoundaryEdge e} := by
  classical
  have := T.finite_edges
  rw [add_comm]
  exact Nat.card_congr (Equiv.sumCompl fun e => T.IsBoundaryEdge e).symm |>.trans Nat.card_sum

/-- An ideal triangulation of a space `S` with `d` boundary edges has `-3 χ(S) + 2 d` edges. -/
theorem card_edges_eq (T : IdealTriangulation S F E) :
    (Nat.card E : ℤ) =
      -3 * eulerCharacteristic S + 2 * Nat.card {e : E // T.IsBoundaryEdge e} := by
  have h1 := T.eulerCharacteristic_eq
  have h2 := T.three_mul_card_faces
  have h3 := T.card_edges_eq_add
  omega

/-- An ideal triangulation of a space `S` with `d` boundary edges has `-2 χ(S) + d` faces. -/
theorem card_faces_eq (T : IdealTriangulation S F E) :
    (Nat.card F : ℤ) = -2 * eulerCharacteristic S + Nat.card {e : E // T.IsBoundaryEdge e} := by
  have h1 := T.eulerCharacteristic_eq
  have h2 := T.three_mul_card_faces
  have h3 := T.card_edges_eq_add
  omega

/-- Two ideal triangulations of the same surface have the same number of edges: that number is
`-3 χ(S) + 2 d`, with `d` the number of components of the boundary of `S`. -/
theorem card_edges_eq_card_edges {F' E' : Type*} (T : IdealTriangulation S F E)
    (T' : IdealTriangulation S F' E') : Nat.card E = Nat.card E' := by
  have h := T.card_edges_eq
  have h' := T'.card_edges_eq
  rw [← T.card_connectedComponents_boundary] at h
  rw [← T'.card_connectedComponents_boundary] at h'
  omega

/-- Two ideal triangulations of the same surface have the same number of faces: that number is
`-2 χ(S) + d`, with `d` the number of components of the boundary of `S`. -/
theorem card_faces_eq_card_faces {F' E' : Type*} (T : IdealTriangulation S F E)
    (T' : IdealTriangulation S F' E') : Nat.card F = Nat.card F' := by
  have h := T.card_faces_eq
  have h' := T'.card_faces_eq
  rw [← T.card_connectedComponents_boundary] at h
  rw [← T'.card_connectedComponents_boundary] at h'
  omega

end IdealTriangulation

end Surface
