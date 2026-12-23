/-
Charts of the glued space of ideal triangles: around the faces and around the edges.
-/
import Canon.Lemmas.Surface.IdealRealization.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts of the glued space of ideal triangles

For a labelling `side : F → Fin 3 → E` in which no edge is a side three times, the glued space
`Surface.IdealRealization side` is covered by two kinds of charts with values in the half-plane
`EuclideanHalfSpace 2`:

* `Surface.IdealRealization.faceChart`: on the interior of a face, the adapted coordinates of the
  side `0`;
* `Surface.IdealRealization.edgeChart`: on the points near the one or two sides carrying a given
  label, the adapted coordinates of one of these sides, continued across the edge by the half-turn
  `Surface.edgeFlip`.  For an edge with two sides the picture is moved by one unit into the open
  half-plane; for an edge with one side, the edge itself goes to the boundary of the half-plane.
-/

open Topology
open scoped Manifold

noncomputable section

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The neighbourhoods -/

/-- The interior of the face `f` in the glued space. -/
def faceNhd (side : F → Fin 3 → E) (f : F) : Set (IdealRealization side) :=
  {z | ∃ x : idealTriangle, mk side f x = z ∧ ∀ i, 0 < (x : Fin 3 → ℝ) i}

/-- The points of the glued space that are near a side labelled `e`. -/
def edgeNhd (side : F → Fin 3 → E) (e : E) : Set (IdealRealization side) :=
  {z | ∃ (g : F) (x : idealTriangle) (j : Fin 3),
    mk side g x = z ∧ NearSide x j ∧ side g j = e}

/-- A point of the interior of a triangle is glued to no other point. -/
theorem not_sideGlued_of_pos {p q : (_ : F) × idealTriangle}
    (hp : ∀ i, 0 < (p.2 : Fin 3 → ℝ) i) : ¬ SideGlued side p q := by
  rintro ⟨k, l, -, -, h, -⟩
  exact (hp (k + 2)).ne' h

/-- The trace of the interior of the face `f` on the triangle `g`. -/
theorem mk_mem_faceNhd_iff (hs : SideLeTwo side) {f g : F} {x : idealTriangle} :
    mk side g x ∈ faceNhd side f ↔ g = f ∧ ∀ i, 0 < (x : Fin 3 → ℝ) i := by
  constructor
  · rintro ⟨y, hy, hpos⟩
    rcases (mk_eq_mk_iff hs).1 hy with ⟨rfl, rfl⟩ | h
    · exact ⟨rfl, hpos⟩
    · exact absurd h (not_sideGlued_of_pos (p := ⟨f, y⟩) hpos)
  · rintro ⟨rfl, hpos⟩
    exact ⟨x, rfl, hpos⟩

/-- The trace of the neighbourhood of the edge `e` on the triangle `g`. -/
theorem mk_mem_edgeNhd_iff (hs : SideLeTwo side) {e : E} {g : F} {x : idealTriangle} :
    mk side g x ∈ edgeNhd side e ↔ ∃ j, NearSide x j ∧ side g j = e := by
  constructor
  · rintro ⟨g', y, j, hy, hj, he⟩
    rcases (mk_eq_mk_iff hs).1 hy with ⟨rfl, rfl⟩ | h
    · exact ⟨j, hj, he⟩
    · obtain ⟨k, l, -, hkl, hk, hl, -, -⟩ := h
      have : k = j := (nearSide_of_side y.2 hk).unique hj
      subst this
      exact ⟨l, nearSide_of_side x.2 hl, by rw [← hkl]; exact he⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨g, x, j, rfl, hj, he⟩

/-- The set of points of the ideal triangle near a given side is open. -/
theorem isOpen_nearSide (j : Fin 3) : IsOpen {x : idealTriangle | NearSide x j} := by
  have h : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  exact (isOpen_lt (h _) (h _)).inter (isOpen_lt (h _) (h _))

/-- The interior of a face is open in the glued space. -/
theorem isOpen_faceNhd (hs : SideLeTwo side) (f : F) : IsOpen (faceNhd side f) := by
  rw [isOpen_iff]
  intro g
  have h : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  by_cases hg : g = f
  · have : {x : idealTriangle | mk side g x ∈ faceNhd side f}
        = ⋂ i : Fin 3, {x : idealTriangle | 0 < (x : Fin 3 → ℝ) i} := by
      ext x
      simp [mk_mem_faceNhd_iff hs, hg]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (h i)
  · have : {x : idealTriangle | mk side g x ∈ faceNhd side f} = ∅ := by
      ext x
      simp [mk_mem_faceNhd_iff hs, hg]
    rw [this]
    exact isOpen_empty

/-- The neighbourhood of an edge is open in the glued space. -/
theorem isOpen_edgeNhd (hs : SideLeTwo side) (e : E) : IsOpen (edgeNhd side e) := by
  rw [isOpen_iff]
  intro g
  have : {x : idealTriangle | mk side g x ∈ edgeNhd side e}
      = ⋃ j : Fin 3, ⋃ _ : side g j = e, {x : idealTriangle | NearSide x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, mk_mem_edgeNhd_iff hs, Set.mem_iUnion, exists_prop]
    exact exists_congr fun j => and_comm
  rw [this]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_nearSide j

/-- The neighbourhoods of two different edges are disjoint. -/
theorem edgeNhd_disjoint (hs : SideLeTwo side) {e e' : E} {z : IdealRealization side}
    (h : z ∈ edgeNhd side e) (h' : z ∈ edgeNhd side e') : e = e' := by
  obtain ⟨g, x, rfl⟩ := exists_rep z
  obtain ⟨j, hj, he⟩ := (mk_mem_edgeNhd_iff hs).1 h
  obtain ⟨j', hj', he'⟩ := (mk_mem_edgeNhd_iff hs).1 h'
  obtain rfl := hj.unique hj'
  rw [← he, ← he']

/-- A point of the interior of a face is represented by a point of that face only. -/
theorem eq_of_mk_mem_faceNhd (hs : SideLeTwo side) {f g : F} {x : idealTriangle}
    (h : mk side g x ∈ faceNhd side f) : g = f :=
  ((mk_mem_faceNhd_iff hs).1 h).1

/-! ### Sides with or without a partner -/

/-- The side `k` of the face `f` is glued to no other side: its edge is a boundary edge. -/
def IsBoundarySide (side : F → Fin 3 → E) (f : F) (k : Fin 3) : Prop :=
  ∀ p : F × Fin 3, side p.1 p.2 = side f k → p = (f, k)

open Classical in
/-- The other side carrying the same label as the side `k` of the face `f`, if there is one, and
that side itself otherwise. -/
def partner (side : F → Fin 3 → E) (f : F) (k : Fin 3) : F × Fin 3 :=
  if h : ∃ p : F × Fin 3, p ≠ (f, k) ∧ side p.1 p.2 = side f k then h.choose else (f, k)

theorem partner_spec {f : F} {k : Fin 3} (h : ¬ IsBoundarySide side f k) :
    partner side f k ≠ (f, k) ∧
      side (partner side f k).1 (partner side f k).2 = side f k := by
  have h' : ∃ p : F × Fin 3, p ≠ (f, k) ∧ side p.1 p.2 = side f k := by
    unfold IsBoundarySide at h
    push Not at h
    obtain ⟨p, hp, hne⟩ := h
    exact ⟨p, hne, hp⟩
  unfold partner
  rw [dif_pos h']
  exact h'.choose_spec

/-- Another side with the same label is the partner. -/
theorem eq_partner (hs : SideLeTwo side) {f g : F} {k j : Fin 3} (hne : (g, j) ≠ (f, k))
    (he : side g j = side f k) : (g, j) = partner side f k := by
  have hb : ¬ IsBoundarySide side f k := fun hb => hne (hb (g, j) he)
  obtain ⟨h1, h2⟩ := partner_spec hb
  rcases hs (g, j) (f, k) (partner side f k) he h2.symm with h | h | h
  · exact absurd h hne
  · exact absurd h.symm h1
  · exact h

open Classical in
/-- The translation applied to the chart around the side `k` of the face `f`: none for a
boundary side, one unit into the half-plane otherwise. -/
def edgeShift (side : F → Fin 3 → E) (f : F) (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if IsBoundarySide side f k then 0 else !₂[1, 0]

theorem edgeShift_of_boundary {f : F} {k : Fin 3} (h : IsBoundarySide side f k) :
    edgeShift side f k = 0 := by
  unfold edgeShift
  rw [if_pos h]

theorem edgeShift_of_not_boundary {f : F} {k : Fin 3} (h : ¬ IsBoundarySide side f k) :
    edgeShift side f k = !₂[1, 0] := by
  unfold edgeShift
  rw [if_neg h]

theorem edgeShift_of_ne {f g : F} {k j : Fin 3} (hne : (g, j) ≠ (f, k))
    (he : side g j = side f k) : edgeShift side f k = !₂[1, 0] :=
  edgeShift_of_not_boundary fun hb => hne (hb (g, j) he)

theorem edgeShift_zero_nonneg (f : F) (k : Fin 3) : 0 ≤ edgeShift side f k 0 := by
  unfold edgeShift
  split_ifs <;> simp

/-! ### The chart maps on the triangles -/

open Classical in
/-- The chart around the side `k` of the face `f`, read on the triangle `g`: near a side `j` of
`g` with the same label it is the adapted coordinate of that side, turned by `Surface.edgeFlip`
when that side is not the side `k` of `f` itself, and moved by `edgeShift`; elsewhere it is `0`. -/
def edgeChartFun (side : F → Fin 3 → E) (f : F) (k : Fin 3) (g : F) (x : idealTriangle) :
    EuclideanSpace ℝ (Fin 2) :=
  if h : ∃ j, NearSide x j ∧ side g j = side f k then
    (if (g, h.choose) = (f, k) then sideCoord h.choose x else edgeFlip (sideCoord h.choose x))
      + edgeShift side f k
  else 0

open Classical in
theorem edgeChartFun_of_nearSide {f g : F} {k j : Fin 3} {x : idealTriangle}
    (hj : NearSide x j) (he : side g j = side f k) :
    edgeChartFun side f k g x =
      (if (g, j) = (f, k) then sideCoord j x else edgeFlip (sideCoord j x))
        + edgeShift side f k := by
  have h : ∃ j, NearSide x j ∧ side g j = side f k := ⟨j, hj, he⟩
  have hc : h.choose = j := h.choose_spec.1.unique hj
  unfold edgeChartFun
  rw [dif_pos h, hc]

theorem edgeChartFun_self {f : F} {k : Fin 3} {x : idealTriangle} (hj : NearSide x k) :
    edgeChartFun side f k f x = sideCoord k x + edgeShift side f k := by
  rw [edgeChartFun_of_nearSide hj rfl, if_pos rfl]

theorem edgeChartFun_of_ne {f g : F} {k j : Fin 3} {x : idealTriangle}
    (hj : NearSide x j) (he : side g j = side f k) (hne : (g, j) ≠ (f, k)) :
    edgeChartFun side f k g x = edgeFlip (sideCoord j x) + !₂[1, 0] := by
  rw [edgeChartFun_of_nearSide hj he, if_neg hne, edgeShift_of_ne hne he]

theorem edgeChartFun_of_not {f g : F} {k : Fin 3} {x : idealTriangle}
    (h : ¬ ∃ j, NearSide x j ∧ side g j = side f k) : edgeChartFun side f k g x = 0 := by
  unfold edgeChartFun
  rw [dif_neg h]

/-- The chart maps around a side agree on glued points. -/
theorem edgeChartFun_glued (hs : SideLeTwo side) (f : F) (k : Fin 3)
    (p q : (_ : F) × idealTriangle) (h : SideGlued side p q) :
    edgeChartFun side f k p.1 p.2 = edgeChartFun side f k q.1 q.2 := by
  obtain ⟨i, l, hne, hil, hp, hq, h1, h2⟩ := h
  have hpi : NearSide p.2 i := nearSide_of_side p.2.2 hp
  have hql : NearSide q.2 l := nearSide_of_side q.2.2 hq
  by_cases he : side p.1 i = side f k
  · have he' : side q.1 l = side f k := by rw [← hil]; exact he
    rcases hs (f, k) (p.1, i) (q.1, l) he.symm hil with h | h | h
    · have hne' : (q.1, l) ≠ (f, k) := fun h' => hne (h.symm.trans h'.symm)
      rw [edgeChartFun_of_nearSide hpi he, if_pos h.symm, edgeChartFun_of_ne hql he' hne',
        edgeShift_of_ne hne' he', sideCoord_eq_edgeFlip p.2.2 hp hq h2]
    · exact absurd h hne
    · have hne' : (p.1, i) ≠ (f, k) := fun h' => hne (h'.trans h)
      rw [edgeChartFun_of_nearSide hql he', if_pos h.symm, edgeChartFun_of_ne hpi he hne',
        edgeShift_of_ne hne' he, sideCoord_eq_edgeFlip q.2.2 hq hp h1.symm]
  · have he' : ¬ side q.1 l = side f k := by rw [← hil]; exact he
    rw [edgeChartFun_of_not, edgeChartFun_of_not]
    · rintro ⟨j, hj, hje⟩
      obtain rfl := hj.unique hql
      exact he' hje
    · rintro ⟨j, hj, hje⟩
      obtain rfl := hj.unique hpi
      exact he hje

/-- The chart around the side `k` of the face `f`, as a map from the glued space to the plane. -/
def edgeChartMap (hs : SideLeTwo side) (f : F) (k : Fin 3) :
    IdealRealization side → EuclideanSpace ℝ (Fin 2) :=
  lift (edgeChartFun side f k) (edgeChartFun_glued hs f k)

@[simp] theorem edgeChartMap_mk (hs : SideLeTwo side) (f : F) (k : Fin 3) (g : F)
    (x : idealTriangle) : edgeChartMap hs f k (mk side g x) = edgeChartFun side f k g x :=
  rfl

open Classical in
/-- The chart of the interior of the face `f`, read on the triangle `g`: the adapted coordinates
of the side `0` at the interior points of `f`, and `0` elsewhere. -/
def faceChartFun (f : F) (g : F) (x : idealTriangle) : EuclideanSpace ℝ (Fin 2) :=
  if g = f ∧ ∀ i, 0 < (x : Fin 3 → ℝ) i then sideCoord 0 x else 0

theorem faceChartFun_glued (side : F → Fin 3 → E) (f : F) (p q : (_ : F) × idealTriangle)
    (h : SideGlued side p q) : faceChartFun f p.1 p.2 = faceChartFun f q.1 q.2 := by
  have hp : ¬ (p.1 = f ∧ ∀ i, 0 < (p.2 : Fin 3 → ℝ) i) := fun hp =>
    not_sideGlued_of_pos hp.2 h
  have hq : ¬ (q.1 = f ∧ ∀ i, 0 < (q.2 : Fin 3 → ℝ) i) := fun hq =>
    not_sideGlued_of_pos hq.2 h.symm
  unfold faceChartFun
  rw [if_neg hp, if_neg hq]

/-- The chart of the interior of the face `f`, as a map from the glued space to the plane. -/
def faceChartMap (side : F → Fin 3 → E) (f : F) :
    IdealRealization side → EuclideanSpace ℝ (Fin 2) :=
  lift (faceChartFun f) (faceChartFun_glued side f)

@[simp] theorem faceChartMap_mk (f : F) (g : F) (x : idealTriangle) :
    faceChartMap side f (mk side g x) = faceChartFun f g x :=
  rfl

/-! ### The inverse maps -/

/-- The centre of the ideal triangle. -/
def centre : idealTriangle :=
  ⟨fun _ => 1 / 3, ⟨⟨fun _ => by norm_num, by simp⟩, fun _ => by norm_num⟩⟩

open Classical in
/-- The point of the glued space given by a point of the plane of the triangle `g`; the centre of
`g` when that point is not in the ideal triangle. -/
def mkOfPlane (side : F → Fin 3 → E) (g : F) (x : Fin 3 → ℝ) : IdealRealization side :=
  if h : x ∈ idealTriangle then mk side g ⟨x, h⟩ else mk side g centre

theorem mkOfPlane_of_mem (g : F) {x : Fin 3 → ℝ} (h : x ∈ idealTriangle) :
    mkOfPlane side g x = mk side g ⟨x, h⟩ := by
  unfold mkOfPlane
  rw [dif_pos h]

@[simp] theorem mkOfPlane_coe (g : F) (x : idealTriangle) :
    mkOfPlane side g (x : Fin 3 → ℝ) = mk side g x :=
  mkOfPlane_of_mem g x.2

/-- On the ideal triangle, `mkOfPlane` is continuous. -/
theorem continuousOn_mkOfPlane (side : F → Fin 3 → E) (g : F) :
    ContinuousOn (mkOfPlane side g) idealTriangle := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : idealTriangle.domRestrict (mkOfPlane side g) = mk side g := by
    funext x
    exact mkOfPlane_coe g x
  rw [this]
  exact continuous_mk side g

open Classical in
/-- The inverse of the chart around the side `k` of the face `f`: above the edge, or for a
boundary side, a point of the face `f`; below the edge, a point of the face of the partner. -/
def edgeChartInv (side : F → Fin 3 → E) (f : F) (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) :
    IdealRealization side :=
  if IsBoundarySide side f k ∨ edgeShift side f k 0 ≤ v 0 then
    mkOfPlane side f (sidePoint k (v - edgeShift side f k))
  else
    mkOfPlane side (partner side f k).1
      (sidePoint (partner side f k).2 (edgeFlip (v - edgeShift side f k)))

end IdealRealization

end Surface
