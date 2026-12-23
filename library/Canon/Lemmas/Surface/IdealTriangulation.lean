/-
Lemmas on ideal triangulations: faces, edges, constructors.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

/-!
# Lemmas on ideal triangulations

* `Surface.IdealTriangulation.faceMap_eq_faceMap_iff`: two points of the faces have the same
  image exactly when they are equal or glued.
* `Surface.IdealTriangulation.iUnion_faceSet`, `edgeSet_disjoint`, `edgeSet_nonempty`: the faces
  cover the surface, different edges are disjoint arcs.
* `Surface.IdealTriangulation.not_compactSpace`: a space with an ideal triangulation with at
  least one face is not compact.
* `Surface.IdealTriangulation.IsSidePoint.opposite`, `IsSidePoint.param_eq`: the parameter along
  a side, and its reversal across an interior edge.
* `Surface.IdealTriangulation.three_mul_card_faces`, `isBoundaryEdge_iff_existsUnique`,
  `preimage_le_two`: the count of sides; boundary edges are the edges whose points have one
  preimage in the triangles; no point has three.
* `Surface.IdealTriangulation.ofClosed`: an ideal triangulation of the complement of `V` in a
  Hausdorff space `X` from maps of the closed triangle into `X` whose vertices, and only they, go
  into `V` (a triangulation of `X` with vertex set `V`).
* `Surface.IdealTriangulation.ofSide`: the glued space of a side labelling is triangulated by
  its own triangles; `Surface.IdealTriangulation.congr`: transport along a homeomorphism.
* `Surface.IdealTriangulation.relabel`: the same triangulation with its edges renamed through a
  bijection of the labels.
* `Surface.IdealTriangulation.mirrored`: the mirror image of a triangulation, every face being
  parametrised through the reflection `Surface.IdealTriangulation.mirror` of the triangle; it
  has the same edges, and the sides of every face in the opposite order.
* `Surface.IdealTriangulation.sum`: the disjoint union of two triangulated surfaces, triangulated
  by the faces of both.
* `Surface.IdealTriangulation.glued`, `gluedMap`: the triangulated surface obtained by gluing two
  distinct boundary edges to each other, with the map onto it.
-/

open Topology

namespace Surface

/-! ### Points of a side -/

/-- The point of the side `k` of the triangle at the parameter `t`: barycentric coordinates
`1 - t` at the vertex `k`, `t` at the vertex `k + 1` and `0` at the vertex `k + 2`. -/
def sideAt (k : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  fun i => if i = k + 2 then 0 else if i = k + 1 then t else 1 - t

/-- The coordinate of a point of the side `k` at the vertex opposite to that side. -/
@[simp]
theorem sideAt_add_two (k : Fin 3) (t : ℝ) : sideAt k t (k + 2) = 0 := by
  simp [sideAt]

/-- The coordinate of the point of the side `k` at the parameter `t`, at the vertex `k + 1`. -/
@[simp]
theorem sideAt_add_one (k : Fin 3) (t : ℝ) : sideAt k t (k + 1) = t := by
  have : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  simp [sideAt, this]

/-- The coordinate of the point of the side `k` at the parameter `t`, at the vertex `k`. -/
@[simp]
theorem sideAt_self (k : Fin 3) (t : ℝ) : sideAt k t k = 1 - t := by
  have h1 : k ≠ k + 2 := by fin_cases k <;> decide
  have h2 : k ≠ k + 1 := by fin_cases k <;> decide
  simp [sideAt, h1, h2]

/-- For `0 < t < 1` the point of the side `k` at the parameter `t` lies in the ideal triangle. -/
theorem sideAt_mem (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : sideAt k t ∈ idealTriangle := by
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · unfold sideAt
    split_ifs <;> linarith
  · fin_cases k <;> simp [sideAt]
  · unfold sideAt
    split_ifs <;> linarith

/-- A point of the side `k` of the ideal triangle is the point of that side at the parameter
given by its coordinate at the vertex `k + 1`. -/
theorem eq_sideAt {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {k : Fin 3} (h : x (k + 2) = 0) :
    x = sideAt k (x (k + 1)) := by
  have hs := idealTriangle_sum hx k
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [sideAt_self]; linarith
  · rw [sideAt_add_one]
  · rw [sideAt_add_two, h]

namespace IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The characteristic map of a face is continuous. -/
theorem continuous_faceMap (f : F) : Continuous (T.faceMap f) :=
  T.toHomeomorph.continuous.comp (IdealRealization.continuous_mk T.side f)

/-- A subset of a triangulated surface is open exactly when its trace on every face is open. -/
theorem isOpen_iff_faceMap {s : Set S} :
    IsOpen s ↔ ∀ f, IsOpen {x : idealTriangle | T.faceMap f x ∈ s} := by
  rw [← T.toHomeomorph.isOpen_preimage, IdealRealization.isOpen_iff]
  rfl

/-- Two points of the faces have the same image in the surface exactly when they are the same
point of the same face or are glued. -/
theorem faceMap_eq_faceMap_iff {f f' : F} {x x' : idealTriangle} :
    T.faceMap f x = T.faceMap f' x' ↔ (f = f' ∧ x = x') ∨ SideGlued T.side ⟨f, x⟩ ⟨f', x'⟩ := by
  unfold faceMap
  rw [T.toHomeomorph.injective.eq_iff]
  exact IdealRealization.mk_eq_mk_iff T.sideLeTwo

/-- Every point of the surface lies in some face. -/
theorem exists_faceMap_eq (s : S) : ∃ f x, T.faceMap f x = s := by
  obtain ⟨f, x, h⟩ := IdealRealization.exists_rep (T.toHomeomorph.symm s)
  exact ⟨f, x, by simp [faceMap, h]⟩

/-- The faces cover the surface. -/
theorem iUnion_faceSet : ⋃ f, T.faceSet f = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ?_
  obtain ⟨f, x, h⟩ := T.exists_faceMap_eq s
  exact Set.mem_iUnion.2 ⟨f, x, h⟩

/-- A point in the interior of a face (all barycentric coordinates positive) is the image of no
other point of the faces. -/
theorem eq_of_faceMap_eq_of_pos {f f' : F} {x x' : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) (h : T.faceMap f x = T.faceMap f' x') :
    f = f' ∧ x = x' := by
  rcases T.faceMap_eq_faceMap_iff.1 h with h | ⟨k, -, -, -, h0, -⟩
  · exact h
  · exact absurd h0 (hx (k + 2)).ne'

/-- The characteristic map of a face is injective exactly when the face is not folded: its three
sides lie on three different edges.  If two sides of a face are glued to each other, their
midpoints have the same image. -/
theorem faceMap_injective_iff (f : F) :
    Function.Injective (T.faceMap f) ↔ Function.Injective (T.side f) := by
  constructor
  · intro hinj k l hkl
    by_contra hne
    have hmk := sideAt_mem k (t := 1 / 2) (by norm_num) (by norm_num)
    have hml := sideAt_mem l (t := 1 / 2) (by norm_num) (by norm_num)
    have h : T.faceMap f ⟨sideAt k (1 / 2), hmk⟩ = T.faceMap f ⟨sideAt l (1 / 2), hml⟩ := by
      refine T.faceMap_eq_faceMap_iff.2
        (Or.inr ⟨k, l, ?_, hkl, sideAt_add_two k _, sideAt_add_two l _, ?_, ?_⟩)
      · simpa using hne
      · show sideAt l (1 / 2) l = sideAt k (1 / 2) (k + 1)
        rw [sideAt_self, sideAt_add_one]; norm_num
      · show sideAt l (1 / 2) (l + 1) = sideAt k (1 / 2) k
        rw [sideAt_self, sideAt_add_one]; norm_num
    have h2 : sideAt k (1 / 2) = sideAt l (1 / 2) := congrArg Subtype.val (hinj h)
    exact hne (side_unique hmk (sideAt_add_two k _) (h2 ▸ sideAt_add_two l _))
  · intro hinj x y hxy
    rcases T.faceMap_eq_faceMap_iff.1 hxy with ⟨-, h⟩ | ⟨k, l, hne, hs, -⟩
    · exact h
    · exact absurd (by rw [hinj hs]) hne

/-- A point of the side `k` of the face `f` lies on the edge `T.side f k`. -/
theorem faceMap_mem_edgeSet {f : F} {k : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) : T.faceMap f x ∈ T.edgeSet (T.side f k) :=
  ⟨f, k, x, rfl, hx, rfl⟩

/-- Every edge is a non-empty subset of the surface. -/
theorem edgeSet_nonempty (e : E) : (T.edgeSet e).Nonempty := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  have hmem : (fun i : Fin 3 => if i = k + 2 then (0 : ℝ) else 1 / 2) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => by split_ifs <;> norm_num, ?_, fun i => by split_ifs <;> norm_num⟩
    fin_cases k <;> simp <;> norm_num
  exact ⟨_, T.faceMap_mem_edgeSet (f := f) (k := k) (x := ⟨_, hmem⟩) (by simp)⟩

/-- Different edges are disjoint subsets of the surface. -/
theorem edgeSet_disjoint {e e' : E} (h : e ≠ e') : Disjoint (T.edgeSet e) (T.edgeSet e') := by
  rw [Set.disjoint_left]
  rintro s ⟨f, k, x, rfl, hx, rfl⟩ ⟨f', k', x', rfl, hx', hs⟩
  apply h
  rcases T.faceMap_eq_faceMap_iff.1 hs.symm with ⟨rfl, rfl⟩ | ⟨l, l', -, hside, hl, hl', -, -⟩
  · rw [side_unique x.2 hx hx']
  · rw [side_unique x.2 hx hl, side_unique x'.2 hx' hl']
    exact hside

/-- A point of the surface on an edge is the image of a point of a side with that label; a
point in the interior of a face lies on no edge. -/
theorem faceMap_notMem_edgeSet_of_pos {f : F} {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) (e : E) : T.faceMap f x ∉ T.edgeSet e := by
  rintro ⟨f', k, x', -, hx', hs⟩
  obtain ⟨-, rfl⟩ := T.eq_of_faceMap_eq_of_pos hx hs.symm
  exact (hx (k + 2)).ne' hx'

/-- A space with an ideal triangulation that has at least one face is not compact. -/
theorem not_compactSpace (T : IdealTriangulation S F E) [Nonempty F] : ¬ CompactSpace S :=
  fun _ => IdealRealization.not_compactSpace (side := T.side) T.toHomeomorph.symm.compactSpace

/-! ### The parameter along a side -/

/-- The point of the side `k` of the face `f` at the parameter `t`, for `0 < t < 1`. -/
theorem isSidePoint_faceMap_sideAt (f : F) (k : Fin 3) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    T.IsSidePoint f k t (T.faceMap f ⟨sideAt k t, sideAt_mem k h0 h1⟩) :=
  ⟨⟨sideAt k t, sideAt_mem k h0 h1⟩, sideAt_add_two k t, sideAt_add_one k t, rfl⟩

variable {T}

/-- The parameter of a point of a side lies strictly between `0` and `1`. -/
theorem IsSidePoint.pos_lt_one {f : F} {k : Fin 3} {t : ℝ} {s : S} (h : T.IsSidePoint f k t s) :
    0 < t ∧ t < 1 := by
  obtain ⟨x, hx0, rfl, -⟩ := h
  exact ⟨(idealTriangle_pos_of_side x.2 hx0).2, idealTriangle_lt_one x.2 _⟩

/-- The point of a side at a given parameter is unique. -/
theorem IsSidePoint.eq {f : F} {k : Fin 3} {t : ℝ} {s s' : S} (h : T.IsSidePoint f k t s)
    (h' : T.IsSidePoint f k t s') : s = s' := by
  obtain ⟨x, hx0, hx1, rfl⟩ := h
  obtain ⟨y, hy0, hy1, rfl⟩ := h'
  have : x = y := Subtype.ext <| by
    rw [eq_sideAt x.2 hx0, eq_sideAt y.2 hy0, hx1, hy1]
  rw [this]

/-- A point of a side of a face has only one parameter on that side. -/
theorem IsSidePoint.param_eq {f : F} {k : Fin 3} {t t' : ℝ} {s : S} (h : T.IsSidePoint f k t s)
    (h' : T.IsSidePoint f k t' s) : t = t' := by
  obtain ⟨x, hx0, rfl, rfl⟩ := h
  obtain ⟨y, hy0, rfl, hs⟩ := h'
  rcases T.faceMap_eq_faceMap_iff.1 hs with ⟨-, rfl⟩ | ⟨k', l', hne, -, hy, hx, -, -⟩
  · rfl
  · rw [side_unique y.2 hy hy0, side_unique x.2 hx hx0] at hne
    exact absurd rfl hne

/-- The two sides of an interior edge are glued with opposite directions: a point at the
parameter `t` on one of them is at the parameter `1 - t` on the other. -/
theorem IsSidePoint.opposite {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : T.side f k = T.side f' l) {t : ℝ} {s : S} (h : T.IsSidePoint f k t s) :
    T.IsSidePoint f' l (1 - t) s := by
  obtain ⟨ht0, ht1⟩ := h.pos_lt_one
  obtain ⟨x, hx0, hx1, rfl⟩ := h
  have hmem := sideAt_mem l (t := 1 - t) (by linarith) (by linarith)
  refine ⟨⟨sideAt l (1 - t), hmem⟩, sideAt_add_two l _, sideAt_add_one l _, ?_⟩
  refine (T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hne, hs, hx0, sideAt_add_two l _, ?_, ?_⟩)).symm
  · show sideAt l (1 - t) l = (x : Fin 3 → ℝ) (k + 1)
    rw [sideAt_self, hx1]; ring
  · show sideAt l (1 - t) (l + 1) = (x : Fin 3 → ℝ) k
    have := idealTriangle_sum x.2 k
    rw [sideAt_add_one]; linarith

/-- The edge `e` is the set of the points of the sides labelled `e`. -/
theorem mem_edgeSet_iff_isSidePoint {e : E} {s : S} :
    s ∈ T.edgeSet e ↔ ∃ f k t, T.side f k = e ∧ T.IsSidePoint f k t s := by
  constructor
  · rintro ⟨f, k, x, he, hx, hs⟩
    exact ⟨f, k, _, he, x, hx, rfl, hs⟩
  · rintro ⟨f, k, t, he, x, hx, -, hs⟩
    exact ⟨f, k, x, he, hx, hs⟩

variable (T)

/-- An ideal triangulation has finitely many edges. -/
theorem finite_edges (T : IdealTriangulation S F E) : Finite E :=
  haveI := T.finite_faces
  Finite.of_surjective (fun p : F × Fin 3 => T.side p.1 p.2) fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨(f, k), h⟩

/-- A point of the surface is the image of at most two points of the triangles. -/
theorem preimage_le_two {p q r : (_ : F) × idealTriangle}
    (hpq : T.faceMap p.1 p.2 = T.faceMap q.1 q.2) (hqr : T.faceMap q.1 q.2 = T.faceMap r.1 r.2) :
    p = q ∨ q = r ∨ p = r := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain ⟨h, z⟩ := r
  rcases T.faceMap_eq_faceMap_iff.1 hpq with ⟨rfl, rfl⟩ | h1
  · exact Or.inl rfl
  · rcases T.faceMap_eq_faceMap_iff.1 hqr with ⟨rfl, rfl⟩ | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (h1.eq_of_glued T.sideLeTwo h2))

/-- An edge is a boundary edge exactly when each of its points is the image of only one point of
the triangles: the points of an interior edge have two preimages. -/
theorem isBoundaryEdge_iff_existsUnique (e : E) :
    T.IsBoundaryEdge e ↔
      ∀ s ∈ T.edgeSet e, ∃! p : (_ : F) × idealTriangle, T.faceMap p.1 p.2 = s := by
  constructor
  · rintro ⟨p₀, -, huniq⟩ s ⟨f, k, x, he, hx, rfl⟩
    refine ⟨⟨f, x⟩, rfl, ?_⟩
    rintro ⟨f', x'⟩ h
    rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨k', l', hne, hs, -, hx', -, -⟩
    · rfl
    · exfalso
      obtain rfl := side_unique x.2 hx' hx
      have h1 := huniq (f, l') he
      have h2 := huniq (f', k') (hs.trans he)
      exact hne (h2.trans h1.symm)
  · intro h
    obtain ⟨f, k, he⟩ := T.side_surjective e
    refine ⟨(f, k), he, ?_⟩
    rintro ⟨f', l⟩ he'
    by_contra hne
    have hm : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hx := isSidePoint_faceMap_sideAt T f k hm.1 hm.2
    have hy := hx.opposite (f' := f') (l := l) (fun h => hne h.symm) (he.trans he'.symm)
    obtain ⟨y, hy0, hy1, hys⟩ := hy
    have hmem : T.faceMap f ⟨sideAt k (1 / 2), sideAt_mem k hm.1 hm.2⟩ ∈ T.edgeSet e :=
      ⟨f, k, _, he, sideAt_add_two k _, rfl⟩
    obtain ⟨p, -, hp⟩ := h _ hmem
    have e1 := hp ⟨f, ⟨sideAt k (1 / 2), sideAt_mem k hm.1 hm.2⟩⟩ rfl
    have e2 := hp ⟨f', y⟩ hys
    have e3 := e2.trans e1.symm
    rw [Sigma.mk.injEq] at e3
    obtain ⟨rfl, e4⟩ := e3
    obtain rfl := eq_of_heq e4
    exact hne (Prod.ext rfl (side_unique (sideAt_mem k hm.1 hm.2) hy0 (sideAt_add_two k _)))

/-! ### Counting -/

/-- Counting the sides of the faces: three times the number of faces is twice the number of
interior edges plus the number of boundary edges. -/
theorem three_mul_card_faces (T : IdealTriangulation S F E) :
    3 * Nat.card F =
      2 * Nat.card {e : E // ¬ T.IsBoundaryEdge e} + Nat.card {e : E // T.IsBoundaryEdge e} := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  let σ : F × Fin 3 → E := fun p => T.side p.1 p.2
  have h1 : Nat.card (F × Fin 3) = 3 * Nat.card F := by
    rw [Nat.card_prod, Nat.card_fin, mul_comm]
  have h2 : Nat.card (F × Fin 3) = ∑ e : E, Nat.card {p : F × Fin 3 // σ p = e} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv σ).symm
  have h3 : ∀ e : E,
      Nat.card {p : F × Fin 3 // σ p = e} = if T.IsBoundaryEdge e then 1 else 2 := by
    intro e
    obtain ⟨f, k, he⟩ := T.side_surjective e
    split_ifs with hb
    · obtain ⟨p₀, hp₀, huniq⟩ := hb
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((huniq a.1 a.2).trans (huniq b.1 b.2).symm)⟩, ⟨⟨p₀, hp₀⟩⟩⟩
    · have hle : Nat.card {p : F × Fin 3 // σ p = e} ≤ 2 := by
        by_contra hcon
        push Not at hcon
        rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff] at hcon
        obtain ⟨a, b, c, hab, hac, hbc⟩ := hcon
        rcases T.side_le_two a.1 b.1 c.1 (a.2.trans b.2.symm) (b.2.trans c.2.symm) with h | h | h
        · exact hab (Subtype.ext h)
        · exact hbc (Subtype.ext h)
        · exact hac (Subtype.ext h)
      have hpos : 0 < Nat.card {p : F × Fin 3 // σ p = e} :=
        Nat.card_pos_iff.2 ⟨⟨⟨(f, k), he⟩⟩, inferInstance⟩
      have hne : Nat.card {p : F × Fin 3 // σ p = e} ≠ 1 := by
        intro h1
        rw [Nat.card_eq_one_iff_unique] at h1
        obtain ⟨hsub, -⟩ := h1
        exact hb ⟨(f, k), he, fun q hq =>
          congrArg Subtype.val (hsub.elim ⟨q, hq⟩ ⟨(f, k), he⟩)⟩
      omega
  rw [← h1, h2]
  simp_rw [h3]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  omega

/-! ### Constructions -/

/-- Transport of an ideal triangulation along a homeomorphism. -/
def congr {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S') : IdealTriangulation S' F E where
  side := T.side
  finite_faces := T.finite_faces
  side_surjective := T.side_surjective
  side_le_two := T.side_le_two
  toHomeomorph := T.toHomeomorph.trans h

/-- The face maps of a transported ideal triangulation. -/
@[simp]
theorem congr_faceMap {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S') (f : F)
    (x : idealTriangle) : (T.congr h).faceMap f x = h (T.faceMap f x) :=
  rfl

/-- The sides of a transported ideal triangulation. -/
@[simp]
theorem congr_side {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S') : (T.congr h).side = T.side :=
  rfl

/-- The edges of a transported ideal triangulation are the images of the edges. -/
theorem congr_edgeSet {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S') (e : E) :
    (T.congr h).edgeSet e = h '' T.edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, x, he, hx, rfl⟩
    exact ⟨T.faceMap f x, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, k, x, he, hx, rfl⟩, rfl⟩
    exact ⟨f, k, x, he, hx, rfl⟩

/-- A bijection `φ` of faces which is compatible with two side labellings, through a bijection
`ψ` of the labels, induces a homeomorphism between the glued spaces: the point of the triangle
`f` with given barycentric coordinates goes to the point of the triangle `φ f` with the same
coordinates. -/
def _root_.Surface.IdealRealization.mapHomeomorph {F₁ E₁ : Type*} {side₁ : F₁ → Fin 3 → E₁}
    {side : F → Fin 3 → E} (φ : F₁ ≃ F) (ψ : E₁ ≃ E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) : IdealRealization side₁ ≃ₜ IdealRealization side where
  toFun := IdealRealization.map φ φ.injective ψ h
  invFun := IdealRealization.map φ.symm φ.symm.injective ψ.symm fun f k => by
    rw [Equiv.eq_symm_apply, ← h, Equiv.apply_symm_apply]
  left_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk side₁ (φ.symm (φ f)) x = IdealRealization.mk side₁ f x
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk side (φ (φ.symm f)) x = IdealRealization.mk side f x
    rw [Equiv.apply_symm_apply]
  continuous_toFun := IdealRealization.continuous_map _ _ _ _
  continuous_invFun := IdealRealization.continuous_map _ _ _ _

/-- The homeomorphism induced by a bijection of faces, on a point of a triangle. -/
@[simp]
theorem _root_.Surface.IdealRealization.mapHomeomorph_mk {F₁ E₁ : Type*}
    {side₁ : F₁ → Fin 3 → E₁} {side : F → Fin 3 → E} (φ : F₁ ≃ F) (ψ : E₁ ≃ E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) (f : F₁) (x : idealTriangle) :
    IdealRealization.mapHomeomorph φ ψ h (IdealRealization.mk side₁ f x)
      = IdealRealization.mk side (φ f) x :=
  rfl

/-- No two points are glued when no two sides carry the same label. -/
theorem _root_.Surface.not_sideGlued_of_injective {side : F → Fin 3 → E}
    (hinj : ∀ p q : F × Fin 3, side p.1 p.2 = side q.1 q.2 → p = q)
    (p q : (_ : F) × idealTriangle) : ¬ SideGlued side p q := by
  rintro ⟨k, l, hne, hs, -⟩
  exact hne (hinj (p.1, k) (q.1, l) hs)

/-- The index of the triangle which contains a point of a glued space in which points of
different triangles are never glued. -/
def _root_.Surface.IdealRealization.faceIndex (side : F → Fin 3 → E)
    (h : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → p.1 = q.1) :
    IdealRealization side → F :=
  IdealRealization.lift (fun f _ => f) h

/-- The index of a point of the triangle `f` is `f`. -/
@[simp]
theorem _root_.Surface.IdealRealization.faceIndex_mk (side : F → Fin 3 → E)
    (h : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → p.1 = q.1) (f : F)
    (x : idealTriangle) :
    IdealRealization.faceIndex side h (IdealRealization.mk side f x) = f :=
  rfl

/-- The index of the triangle is locally constant: it is continuous for every topology on the
set of faces. -/
theorem _root_.Surface.IdealRealization.continuous_faceIndex [TopologicalSpace F]
    (side : F → Fin 3 → E)
    (h : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → p.1 = q.1) :
    Continuous (IdealRealization.faceIndex side h) :=
  IdealRealization.continuous_lift _ fun _ => continuous_const

/-- Renaming the edges of a side labelling through a bijection does not change the glued
space. -/
def _root_.Surface.IdealRealization.relabelHomeomorph {E' : Type*} (side : F → Fin 3 → E)
    (σ : E ≃ E') : IdealRealization (fun f k => σ (side f k)) ≃ₜ IdealRealization side where
  toFun := IdealRealization.map id Function.injective_id σ.symm fun f k => by simp
  invFun := IdealRealization.map id Function.injective_id σ fun _ _ => rfl
  left_inv := by
    rintro ⟨p⟩
    rfl
  right_inv := by
    rintro ⟨p⟩
    rfl
  continuous_toFun := IdealRealization.continuous_map _ _ _ _
  continuous_invFun := IdealRealization.continuous_map _ _ _ _

/-- The ideal triangulation with the same faces whose edges are renamed through a bijection
`σ` of the labels: the edge `e` becomes the edge `σ e`. -/
def relabel {E' : Type*} (σ : E ≃ E') : IdealTriangulation S F E' where
  side f k := σ (T.side f k)
  finite_faces := T.finite_faces
  side_surjective e := by
    obtain ⟨f, k, h⟩ := T.side_surjective (σ.symm e)
    exact ⟨f, k, by rw [h, Equiv.apply_symm_apply]⟩
  side_le_two p q r hpq hqr := T.side_le_two p q r (σ.injective hpq) (σ.injective hqr)
  toHomeomorph := (IdealRealization.relabelHomeomorph T.side σ).trans T.toHomeomorph

/-- The sides of a triangulation with renamed edges. -/
@[simp]
theorem relabel_side {E' : Type*} (σ : E ≃ E') (f : F) (k : Fin 3) :
    (T.relabel σ).side f k = σ (T.side f k) :=
  rfl

/-- Renaming the edges does not change the face maps. -/
@[simp]
theorem relabel_faceMap {E' : Type*} (σ : E ≃ E') (f : F) (x : idealTriangle) :
    (T.relabel σ).faceMap f x = T.faceMap f x :=
  rfl

/-- The edge `σ e` of the triangulation with renamed edges is the edge `e`. -/
theorem relabel_edgeSet {E' : Type*} (σ : E ≃ E') (e : E) :
    (T.relabel σ).edgeSet (σ e) = T.edgeSet e := by
  ext s
  constructor
  · rintro ⟨f, k, x, he, hx, rfl⟩
    exact ⟨f, k, x, σ.injective he, hx, rfl⟩
  · rintro ⟨f, k, x, he, hx, rfl⟩
    exact ⟨f, k, x, congrArg σ he, hx, rfl⟩

/-- The side labelling of a single triangle with three distinct edges. -/
def triangleSide : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- Nothing is glued in a single triangle with three distinct edges. -/
theorem not_sideGlued_triangleSide (p q : (_ : Unit) × idealTriangle) :
    ¬ SideGlued triangleSide p q := by
  rintro ⟨k, l, hne, hs, -⟩
  exact hne (Prod.ext rfl hs)

/-- The space obtained by gluing finitely many ideal triangles along a side labelling in which
every edge is one or two sides is triangulated by these triangles. -/
def ofSide [Finite F] (side : F → Fin 3 → E) (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hle : SideLeTwo side) : IdealTriangulation (IdealRealization side) F E where
  side := side
  finite_faces := inferInstance
  side_surjective := hsurj
  side_le_two := hle
  toHomeomorph := Homeomorph.refl _

/-- A triangulation of a Hausdorff space `X` with vertex set `V`, in the form of finitely many
continuous maps `φ f` of the closed triangle into `X` which cover the complement of `V`, send the
vertices and only them into `V`, and identify two points off the vertices exactly when these are
equal or glued according to the side labelling, gives an ideal triangulation of the complement
of `V`. -/
noncomputable def ofClosed {X : Type*} [TopologicalSpace X] [T2Space X] [Finite F]
    (V : Set X) (side : F → Fin 3 → E) (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hle : SideLeTwo side)
    (φ : F → stdSimplex ℝ (Fin 3) → X) (hφ : ∀ f, Continuous (φ f))
    (hcover : ∀ y, y ∉ V → ∃ f x, φ f x = y)
    (hV : ∀ f x, φ f x ∈ V ↔ ∃ i, (x : Fin 3 → ℝ) i = 1)
    (hglue : ∀ p q : (_ : F) × idealTriangle,
      φ p.1 (toSimplex p.2) = φ q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q) :
    IdealTriangulation (Vᶜ : Set X) F E where
  side := side
  finite_faces := inferInstance
  side_surjective := hsurj
  side_le_two := hle
  toHomeomorph :=
    IdealRealization.homeomorphOfIsQuotientMap
      (fun p => ⟨φ p.1 (toSimplex p.2), fun h => by
        obtain ⟨i, hi⟩ := (hV _ _).1 h
        exact p.2.2.2 i hi⟩)
      (isQuotientMap_of_closed V φ hφ hcover hV _ fun _ => rfl)
      (fun p q => by rw [Subtype.mk.injEq]; exact hglue p q)

/-- The face maps of the ideal triangulation given by maps of the closed triangle. -/
@[simp]
theorem ofClosed_faceMap_coe {X : Type*} [TopologicalSpace X] [T2Space X] [Finite F]
    (V : Set X) (side : F → Fin 3 → E) (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (hle : SideLeTwo side)
    (φ : F → stdSimplex ℝ (Fin 3) → X) (hφ : ∀ f, Continuous (φ f))
    (hcover : ∀ y, y ∉ V → ∃ f x, φ f x = y)
    (hV : ∀ f x, φ f x ∈ V ↔ ∃ i, (x : Fin 3 → ℝ) i = 1)
    (hglue : ∀ p q : (_ : F) × idealTriangle,
      φ p.1 (toSimplex p.2) = φ q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q)
    (f : F) (x : idealTriangle) :
    (((ofClosed V side hsurj hle φ hφ hcover hV hglue).faceMap f x : (Vᶜ : Set X)) : X) =
      φ f (toSimplex x) :=
  rfl

/-! ### Mirror images -/

/-- The reflection of the ideal triangle which exchanges the vertices `0` and `1`. -/
def mirror : idealTriangle ≃ₜ idealTriangle where
  toFun x := ⟨fun i => (x : Fin 3 → ℝ) (Equiv.swap 0 1 i), by
    obtain ⟨⟨h0, hs⟩, h1⟩ := x.2
    refine ⟨⟨fun i => h0 _, ?_⟩, fun i => h1 _⟩
    rw [← hs]
    exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1) (x : Fin 3 → ℝ)⟩
  invFun x := ⟨fun i => (x : Fin 3 → ℝ) (Equiv.swap 0 1 i), by
    obtain ⟨⟨h0, hs⟩, h1⟩ := x.2
    refine ⟨⟨fun i => h0 _, ?_⟩, fun i => h1 _⟩
    rw [← hs]
    exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) 1) (x : Fin 3 → ℝ)⟩
  left_inv x := by
    ext i
    simp
  right_inv x := by
    ext i
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val

/-- The coordinates of the mirror image of a point. -/
@[simp]
theorem mirror_apply (x : idealTriangle) (i : Fin 3) :
    (mirror x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (Equiv.swap 0 1 i) :=
  rfl

/-- The reflection of the ideal triangle is an involution. -/
@[simp]
theorem mirror_mirror (x : idealTriangle) : mirror (mirror x) = x := by
  ext i
  simp

/-- Points glued for the labelling with the sides of every triangle read in the opposite order
are the mirror images of points glued for the labelling itself. -/
theorem _root_.Surface.SideGlued.mirrorImage {side : F → Fin 3 → E} {p q : (_ : F) × idealTriangle}
    (h : SideGlued (fun f k => side f (-k)) p q) :
    SideGlued side ⟨p.1, mirror p.2⟩ ⟨q.1, mirror q.2⟩ := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  have e1 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 2) = k + 2 := by decide
  have e2 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 := by decide
  have e3 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide
  refine ⟨-k, -l, fun e => hne ?_, hs, ?_, ?_, ?_, ?_⟩
  · simp only [Prod.mk.injEq, neg_inj] at e ⊢
    exact e
  · show (mirror p.2 : Fin 3 → ℝ) (-k + 2) = 0
    rw [mirror_apply, e1]
    exact hp
  · show (mirror q.2 : Fin 3 → ℝ) (-l + 2) = 0
    rw [mirror_apply, e1]
    exact hq
  · show (mirror q.2 : Fin 3 → ℝ) (-l) = (mirror p.2 : Fin 3 → ℝ) (-k + 1)
    rw [mirror_apply, mirror_apply, e2, e3]
    exact h2
  · show (mirror q.2 : Fin 3 → ℝ) (-l + 1) = (mirror p.2 : Fin 3 → ℝ) (-k)
    rw [mirror_apply, mirror_apply, e3, e2]
    exact h1

/-- Reading the sides of every triangle in the opposite order does not change the glued space:
the point `x` of the triangle `f` goes to the mirror image of `x` in the triangle `f`. -/
def _root_.Surface.IdealRealization.mirrorHomeomorph (side : F → Fin 3 → E) :
    IdealRealization (fun f k => side f (-k)) ≃ₜ IdealRealization side where
  toFun := IdealRealization.lift (fun f x => IdealRealization.mk side f (mirror x))
    fun _ _ h => Quot.sound h.mirrorImage
  invFun := IdealRealization.lift
    (fun f x => IdealRealization.mk (fun f k => side f (-k)) f (mirror x))
    fun p q h => Quot.sound (SideGlued.mirrorImage (side := fun f k => side f (-k)) (by
      simpa only [neg_neg] using h))
  left_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk _ f (mirror (mirror x)) = IdealRealization.mk _ f x
    rw [mirror_mirror]
  right_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk _ f (mirror (mirror x)) = IdealRealization.mk _ f x
    rw [mirror_mirror]
  continuous_toFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk side f).comp mirror.continuous
  continuous_invFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk _ f).comp mirror.continuous

/-- The mirror image of an ideal triangulation: every face is parametrised through the
reflection of the triangle, so that its sides are read in the opposite order.  The edges are the
same subsets of the surface. -/
def mirrored : IdealTriangulation S F E where
  side f k := T.side f (-k)
  finite_faces := T.finite_faces
  side_surjective e := by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨f, -k, by rw [neg_neg]; exact h⟩
  side_le_two p q r hpq hqr := by
    have key : ∀ a b : F × Fin 3, ((a.1, -a.2) : F × Fin 3) = (b.1, -b.2) → a = b := by
      intro a b hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      exact Prod.ext h1 (neg_injective h2)
    exact (T.side_le_two (p.1, -p.2) (q.1, -q.2) (r.1, -r.2) hpq hqr).imp (key p q)
      (Or.imp (key q r) (key p r))
  toHomeomorph := (IdealRealization.mirrorHomeomorph T.side).trans T.toHomeomorph

/-- The sides of the mirror image. -/
@[simp]
theorem mirrored_side (f : F) (k : Fin 3) : T.mirrored.side f k = T.side f (-k) :=
  rfl

/-- The face maps of the mirror image. -/
@[simp]
theorem mirrored_faceMap (f : F) (x : idealTriangle) :
    T.mirrored.faceMap f x = T.faceMap f (mirror x) :=
  rfl

/-- The mirror image has the same edges, as subsets of the surface. -/
theorem mirrored_edgeSet (e : E) : T.mirrored.edgeSet e = T.edgeSet e := by
  have e1 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 2) = k + 2 := by decide
  ext s
  constructor
  · rintro ⟨f, k, x, he, hx, rfl⟩
    exact ⟨f, -k, mirror x, he, by rw [mirror_apply, e1]; exact hx, rfl⟩
  · rintro ⟨f, k, x, he, hx, rfl⟩
    refine ⟨f, -k, mirror x, by rw [mirrored_side, neg_neg]; exact he, ?_, ?_⟩
    · rw [mirror_apply, e1]
      exact hx
    · rw [mirrored_faceMap, mirror_mirror]

/-! ### Disjoint unions -/

section Sum

variable {S₁ S₂ : Type*} [TopologicalSpace S₁] [TopologicalSpace S₂] {F₁ F₂ E₁ E₂ : Type*}

/-- The side labelling of the disjoint union of two families of triangles: the sides of the
triangles of each family keep their labels, and no label is common to the two families. -/
def sumSide (side₁ : F₁ → Fin 3 → E₁) (side₂ : F₂ → Fin 3 → E₂) : F₁ ⊕ F₂ → Fin 3 → E₁ ⊕ E₂ :=
  Sum.elim (fun f k => Sum.inl (side₁ f k)) fun f k => Sum.inr (side₂ f k)

/-- Two points of triangles of the first family are glued in the disjoint union exactly when
they are glued in the first family. -/
theorem sideGlued_sumSide_inl {side₁ : F₁ → Fin 3 → E₁} {side₂ : F₂ → Fin 3 → E₂} {f f' : F₁}
    {x x' : idealTriangle} :
    SideGlued (sumSide side₁ side₂) ⟨Sum.inl f, x⟩ ⟨Sum.inl f', x'⟩ ↔
      SideGlued side₁ ⟨f, x⟩ ⟨f', x'⟩ := by
  simp only [SideGlued, sumSide, Sum.elim_inl, ne_eq, Prod.mk.injEq, Sum.inl.injEq]

/-- Two points of triangles of the second family are glued in the disjoint union exactly when
they are glued in the second family. -/
theorem sideGlued_sumSide_inr {side₁ : F₁ → Fin 3 → E₁} {side₂ : F₂ → Fin 3 → E₂} {f f' : F₂}
    {x x' : idealTriangle} :
    SideGlued (sumSide side₁ side₂) ⟨Sum.inr f, x⟩ ⟨Sum.inr f', x'⟩ ↔
      SideGlued side₂ ⟨f, x⟩ ⟨f', x'⟩ := by
  simp only [SideGlued, sumSide, Sum.elim_inr, ne_eq, Prod.mk.injEq, Sum.inr.injEq]

/-- A point of a triangle of the first family is glued to no point of the second family. -/
theorem not_sideGlued_sumSide_inl_inr {side₁ : F₁ → Fin 3 → E₁} {side₂ : F₂ → Fin 3 → E₂}
    {f : F₁} {f' : F₂} {x x' : idealTriangle} :
    ¬ SideGlued (sumSide side₁ side₂) ⟨Sum.inl f, x⟩ ⟨Sum.inr f', x'⟩ := by
  rintro ⟨k, l, -, h, -⟩
  exact Sum.inl_ne_inr h

/-- A point of a triangle of the second family is glued to no point of the first family. -/
theorem not_sideGlued_sumSide_inr_inl {side₁ : F₁ → Fin 3 → E₁} {side₂ : F₂ → Fin 3 → E₂}
    {f : F₂} {f' : F₁} {x x' : idealTriangle} :
    ¬ SideGlued (sumSide side₁ side₂) ⟨Sum.inr f, x⟩ ⟨Sum.inl f', x'⟩ := by
  rintro ⟨k, l, -, h, -⟩
  exact Sum.inr_ne_inl h

/-- In a disjoint union every label is carried by at most two sides, as in the two families. -/
theorem sideLeTwo_sumSide {side₁ : F₁ → Fin 3 → E₁} {side₂ : F₂ → Fin 3 → E₂}
    (h₁ : SideLeTwo side₁) (h₂ : SideLeTwo side₂) : SideLeTwo (sumSide side₁ side₂) := by
  rintro ⟨f | f, k⟩ ⟨g | g, l⟩ ⟨h | h, m⟩ hpq hqr <;>
    simp only [sumSide, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
      at hpq hqr
  · simpa using h₁ (f, k) (g, l) (h, m) hpq hqr
  · simpa using h₂ (f, k) (g, l) (h, m) hpq hqr

variable (T₁ : IdealTriangulation S₁ F₁ E₁) (T₂ : IdealTriangulation S₂ F₂ E₂)

/-- The characteristic maps of the faces of two triangulated surfaces, as one map from the
disjoint union of all the triangles to the disjoint union of the surfaces. -/
def sumFaceMap : (_ : F₁ ⊕ F₂) × idealTriangle → S₁ ⊕ S₂
  | ⟨Sum.inl f, x⟩ => Sum.inl (T₁.faceMap f x)
  | ⟨Sum.inr f, x⟩ => Sum.inr (T₂.faceMap f x)

/-- The disjoint union of two triangulated surfaces carries the quotient topology of the disjoint
union of all their triangles. -/
theorem isQuotientMap_sumFaceMap : IsQuotientMap (sumFaceMap T₁ T₂) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_, ?_⟩
  · rw [isOpen_sum_iff, isOpen_sigma_iff, T₁.isOpen_iff_faceMap, T₂.isOpen_iff_faceMap,
      Sum.forall]
    rfl
  · rintro (s | s)
    · obtain ⟨f, x, rfl⟩ := T₁.exists_faceMap_eq s
      exact ⟨⟨Sum.inl f, x⟩, rfl⟩
    · obtain ⟨f, x, rfl⟩ := T₂.exists_faceMap_eq s
      exact ⟨⟨Sum.inr f, x⟩, rfl⟩

/-- Two points of the triangles of two triangulated surfaces have the same image in the disjoint
union of the surfaces exactly when they are equal or glued. -/
theorem sumFaceMap_eq_iff (p q : (_ : F₁ ⊕ F₂) × idealTriangle) :
    sumFaceMap T₁ T₂ p = sumFaceMap T₁ T₂ q ↔ p = q ∨ SideGlued (sumSide T₁.side T₂.side) p q := by
  obtain ⟨f | f, x⟩ := p <;> obtain ⟨g | g, y⟩ := q
  · simp only [sumFaceMap, Sum.inl.injEq, T₁.faceMap_eq_faceMap_iff, sideGlued_sumSide_inl,
      Sigma.mk.injEq, heq_eq_eq]
  · simp [sumFaceMap, not_sideGlued_sumSide_inl_inr]
  · simp [sumFaceMap, not_sideGlued_sumSide_inr_inl]
  · simp only [sumFaceMap, Sum.inr.injEq, T₂.faceMap_eq_faceMap_iff, sideGlued_sumSide_inr,
      Sigma.mk.injEq, heq_eq_eq]

/-- The disjoint union of two triangulated surfaces, triangulated by the faces of both: the
faces and the edges of the first surface come first, and no edge of one surface is an edge of
the other. -/
noncomputable def sum : IdealTriangulation (S₁ ⊕ S₂) (F₁ ⊕ F₂) (E₁ ⊕ E₂) where
  side := sumSide T₁.side T₂.side
  finite_faces := by
    have := T₁.finite_faces
    have := T₂.finite_faces
    infer_instance
  side_surjective := by
    rintro (e | e)
    · obtain ⟨f, k, rfl⟩ := T₁.side_surjective e
      exact ⟨Sum.inl f, k, rfl⟩
    · obtain ⟨f, k, rfl⟩ := T₂.side_surjective e
      exact ⟨Sum.inr f, k, rfl⟩
  side_le_two := sideLeTwo_sumSide T₁.sideLeTwo T₂.sideLeTwo
  toHomeomorph := IdealRealization.homeomorphOfIsQuotientMap (sumFaceMap T₁ T₂)
    (isQuotientMap_sumFaceMap T₁ T₂) (sumFaceMap_eq_iff T₁ T₂)

/-- The sides of a face of the first surface keep their labels in the disjoint union. -/
@[simp]
theorem sum_side_inl (f : F₁) (k : Fin 3) :
    (T₁.sum T₂).side (Sum.inl f) k = Sum.inl (T₁.side f k) :=
  rfl

/-- The sides of a face of the second surface keep their labels in the disjoint union. -/
@[simp]
theorem sum_side_inr (f : F₂) (k : Fin 3) :
    (T₁.sum T₂).side (Sum.inr f) k = Sum.inr (T₂.side f k) :=
  rfl

/-- The characteristic map of a face of the first surface in the disjoint union. -/
@[simp]
theorem sum_faceMap_inl (f : F₁) (x : idealTriangle) :
    (T₁.sum T₂).faceMap (Sum.inl f) x = Sum.inl (T₁.faceMap f x) :=
  rfl

/-- The characteristic map of a face of the second surface in the disjoint union. -/
@[simp]
theorem sum_faceMap_inr (f : F₂) (x : idealTriangle) :
    (T₁.sum T₂).faceMap (Sum.inr f) x = Sum.inr (T₂.faceMap f x) :=
  rfl

/-- An edge of the first surface is a boundary edge of the disjoint union exactly when it is a
boundary edge of the first surface. -/
theorem sum_isBoundaryEdge_inl {e : E₁} :
    (T₁.sum T₂).IsBoundaryEdge (Sum.inl e) ↔ T₁.IsBoundaryEdge e := by
  constructor
  · rintro ⟨⟨f | f, k⟩, h, huniq⟩
    · refine ⟨(f, k), Sum.inl_injective h, fun q hq => ?_⟩
      have := huniq (Sum.inl q.1, q.2) (congrArg Sum.inl hq)
      simpa [Prod.ext_iff] using this
    · exact (Sum.inr_ne_inl h).elim
  · rintro ⟨⟨f, k⟩, h, huniq⟩
    refine ⟨(Sum.inl f, k), congrArg Sum.inl h, ?_⟩
    rintro ⟨g | g, l⟩ hq
    · have := huniq (g, l) (Sum.inl_injective hq)
      simpa [Prod.ext_iff] using this
    · exact (Sum.inr_ne_inl hq).elim

/-- An edge of the second surface is a boundary edge of the disjoint union exactly when it is a
boundary edge of the second surface. -/
theorem sum_isBoundaryEdge_inr {e : E₂} :
    (T₁.sum T₂).IsBoundaryEdge (Sum.inr e) ↔ T₂.IsBoundaryEdge e := by
  constructor
  · rintro ⟨⟨f | f, k⟩, h, huniq⟩
    · exact (Sum.inl_ne_inr h).elim
    · refine ⟨(f, k), Sum.inr_injective h, fun q hq => ?_⟩
      have := huniq (Sum.inr q.1, q.2) (congrArg Sum.inr hq)
      simpa [Prod.ext_iff] using this
  · rintro ⟨⟨f, k⟩, h, huniq⟩
    refine ⟨(Sum.inr f, k), congrArg Sum.inr h, ?_⟩
    rintro ⟨g | g, l⟩ hq
    · exact (Sum.inl_ne_inr hq).elim
    · have := huniq (g, l) (Sum.inr_injective hq)
      simpa [Prod.ext_iff] using this

end Sum

/-! ### Gluing two boundary edges -/

section Glue

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

open Classical in
/-- The map of edges which identifies the edge `e₂` with the edge `e₁` and keeps the other edges
apart: the edge `e₂` goes to `e₁`, every other edge to itself. -/
noncomputable def glueEdge {e₁ e₂ : E} (hne : e₁ ≠ e₂) (a : E) : {a : E // a ≠ e₂} :=
  if h : a = e₂ then ⟨e₁, hne⟩ else ⟨a, h⟩

/-- The edge `e₂` is identified with `e₁`. -/
theorem glueEdge_right {e₁ e₂ : E} (hne : e₁ ≠ e₂) : glueEdge hne e₂ = ⟨e₁, hne⟩ :=
  dif_pos rfl

/-- An edge other than `e₂` is kept. -/
theorem glueEdge_of_ne {e₁ e₂ : E} (hne : e₁ ≠ e₂) {a : E} (h : a ≠ e₂) :
    glueEdge hne a = ⟨a, h⟩ :=
  dif_neg h

/-- Two edges are identified exactly when they are equal or are the two glued edges. -/
theorem glueEdge_eq_iff {e₁ e₂ : E} (hne : e₁ ≠ e₂) (a b : E) :
    glueEdge hne a = glueEdge hne b ↔ a = b ∨ (a = e₁ ∧ b = e₂) ∨ (a = e₂ ∧ b = e₁) := by
  by_cases ha : a = e₂ <;> by_cases hb : b = e₂
  · simp [ha, hb]
  · rw [ha, glueEdge_right, glueEdge_of_ne hne hb, Subtype.mk.injEq]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
    · rintro (h | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h.symm hb
      · exact absurd h.symm hne
      · exact h.symm
  · rw [hb, glueEdge_right, glueEdge_of_ne hne ha, Subtype.mk.injEq]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨h, rfl⟩)
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h ha
      · exact h
      · exact absurd h ha
  · rw [glueEdge_of_ne hne ha, glueEdge_of_ne hne hb, Subtype.mk.injEq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hb
      · exact absurd h ha

variable (T : IdealTriangulation S F E)

/-- After two distinct boundary edges have been identified, every edge is still a side at most
twice: the new edge is a side exactly twice. -/
theorem sideLeTwo_glueEdge {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : T.IsBoundaryEdge e₁)
    (h₂ : T.IsBoundaryEdge e₂) : SideLeTwo fun f k => glueEdge hne (T.side f k) := by
  intro p q r hpq hqr
  rcases (glueEdge_eq_iff hne _ _).1 hpq with a | ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
    rcases (glueEdge_eq_iff hne _ _).1 hqr with b | ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩
  · exact T.side_le_two p q r a b
  · exact Or.inl (h₁.unique (a.trans b₁) b₁)
  · exact Or.inl (h₂.unique (a.trans b₁) b₁)
  · exact Or.inr (Or.inl (h₂.unique a₂ (b ▸ a₂)))
  · exact absurd (b₁.symm.trans a₂) hne
  · exact Or.inr (Or.inr (h₁.unique a₁ b₂))
  · exact Or.inr (Or.inl (h₁.unique a₂ (b ▸ a₂)))
  · exact Or.inr (Or.inr (h₂.unique a₁ b₂))
  · exact absurd (a₂.symm.trans b₁) hne

/-- The triangulated surface obtained by gluing two distinct boundary edges `e₁` and `e₂` of a
triangulated surface to each other: the same triangles, the sides labelled `e₂` now carrying the
label `e₁`, and the space obtained by gluing the triangles along the new labels. -/
noncomputable def glued {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : T.IsBoundaryEdge e₁)
    (h₂ : T.IsBoundaryEdge e₂) :
    IdealTriangulation (IdealRealization fun f k => glueEdge hne (T.side f k)) F
      {a : E // a ≠ e₂} :=
  have := T.finite_faces
  ofSide (fun f k => glueEdge hne (T.side f k))
    (by
      rintro ⟨a, ha⟩
      obtain ⟨f, k, rfl⟩ := T.side_surjective a
      exact ⟨f, k, glueEdge_of_ne hne ha⟩)
    (T.sideLeTwo_glueEdge hne h₁ h₂)

/-- The map from a triangulated surface onto the surface obtained by gluing two of its boundary
edges: a point of a face goes to the point of the same face with the same barycentric
coordinates. -/
noncomputable def gluedMap {e₁ e₂ : E} (hne : e₁ ≠ e₂) (s : S) :
    IdealRealization fun f k => glueEdge hne (T.side f k) :=
  IdealRealization.map (side₁ := T.side) id Function.injective_id (glueEdge hne) (fun _ _ => rfl)
    (T.toHomeomorph.symm s)

/-- The sides of the surface with two boundary edges glued. -/
@[simp]
theorem glued_side {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : T.IsBoundaryEdge e₁)
    (h₂ : T.IsBoundaryEdge e₂) (f : F) (k : Fin 3) :
    (T.glued hne h₁ h₂).side f k = glueEdge hne (T.side f k) :=
  rfl

/-- The gluing map carries every face onto the face with the same index. -/
theorem gluedMap_faceMap {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : T.IsBoundaryEdge e₁)
    (h₂ : T.IsBoundaryEdge e₂) (f : F) (x : idealTriangle) :
    T.gluedMap hne (T.faceMap f x) = (T.glued hne h₁ h₂).faceMap f x := by
  simp only [gluedMap, faceMap, Homeomorph.symm_apply_apply]
  rfl

end Glue

end IdealTriangulation

end Surface
