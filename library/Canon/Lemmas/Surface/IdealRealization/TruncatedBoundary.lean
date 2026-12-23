/-
The boundary circles of the truncated surface of a glued space of ideal triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.Truncated
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Topology.FinitePieces
import Canon.Surface.IdealTriangulation.Vertex

/-!
# The boundary circles of the truncated surface

Let `side : F → Fin 3 → E` label the sides of finitely many ideal triangles, every label being
used exactly twice, so that the glued space `Surface.IdealRealization side` is a surface without
boundary.  The points of its truncated surface at which the truncated surface is not planar are
the points with a barycentric coordinate equal to `3 / 4`
(`Surface.IdealRealization.not_isPlanarAt_truncated_iff`): they lie on the segments that cut off
the corners of the triangles (`Surface.IdealRealization.cutArc`).  The segments of the corners
around one ideal vertex follow each other and form a connected closed set
(`Surface.IdealRealization.cornerSet`), and the sets of different ideal vertices are disjoint.
So the non-planar points of the truncated surface have one connected component for every ideal
vertex (`Surface.IdealRealization.card_connectedComponents_not_isPlanarAt_truncated`).
-/

open Set Function Topology

open scoped Manifold

namespace Surface

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-! ### The segments that cut off the corners -/

/-- The segment that cuts off the vertex `i` of the face `f`: the points of the triangle with
the coordinate `3 / 4` at that vertex, from the side that ends at the vertex to the side that
starts there. -/
noncomputable def cutArc (side : F → Fin 3 → E) (f : F) (i : Fin 3) :
    C(unitInterval, IdealRealization side) where
  toFun t := mk side f ⟨cycPoint i (3 / 4) (t / 4) ((1 - t) / 4),
    cycPoint_mem_idealTriangle i (by norm_num) (by linarith [t.2.1]) (by linarith [t.2.2])
      (by norm_num) (by linarith [t.2.2]) (by linarith [t.2.1]) (by ring)⟩
  continuous_toFun := (continuous_mk side f).comp <| Continuous.subtype_mk
    (continuous_pi fun j => by
      unfold cycPoint
      split_ifs <;> fun_prop) _

/-- The point of the segment that cuts off a vertex, in barycentric coordinates. -/
theorem cutArc_apply (f : F) (i : Fin 3) (t : unitInterval) :
    cutArc side f i t = mk side f ⟨cycPoint i (3 / 4) (t / 4) ((1 - t) / 4),
      cycPoint_mem_idealTriangle i (by norm_num) (by linarith [t.2.1]) (by linarith [t.2.2])
        (by norm_num) (by linarith [t.2.2]) (by linarith [t.2.1]) (by ring)⟩ :=
  rfl

/-- A point of a triangle with the coordinate `3 / 4` at the vertex `i` lies on the segment that
cuts off that vertex. -/
theorem mk_mem_range_cutArc (f : F) {x : idealTriangle} {i : Fin 3}
    (hi : (x : Fin 3 → ℝ) i = 3 / 4) : mk side f x ∈ range (cutArc side f i) := by
  have hsum := idealTriangle_sum x.2 i
  have h1 := idealTriangle_nonneg x.2 (i + 1)
  have h2 := idealTriangle_nonneg x.2 (i + 2)
  refine ⟨⟨4 * (x : Fin 3 → ℝ) (i + 1), by constructor <;> linarith⟩,
    congrArg (mk side f) (Subtype.ext ?_)⟩
  refine fin3_ext_cyclic i ?_ ?_ ?_
  · simp [hi]
  · simp
  · simp only [cycPoint_add_two]
    linarith

/-- Only one coordinate of a point of the ideal triangle can be `3 / 4`. -/
theorem eq_of_apply_eq_three_quarters {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) {i j : Fin 3}
    (hi : x i = 3 / 4) (hj : x j = 3 / 4) : i = j := by
  have hsum := idealTriangle_sum hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  rcases fin3_eq_or i j with rfl | rfl | rfl
  · rfl
  · linarith
  · linarith

/-- The frontier of the truncated surface is the union of the segments that cut off the
corners. -/
theorem truncated_diff_truncatedInterior (hs : SideLeTwo side) :
    truncated side \ truncatedInterior side = ⋃ p : F × Fin 3, range (cutArc side p.1 p.2) := by
  ext z
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [mem_sdiff, mk_mem_truncated_iff hs, mk_mem_truncatedInterior_iff hs, mem_iUnion]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h2
    obtain ⟨i, hi⟩ := h2
    exact ⟨(f, i), mk_mem_range_cutArc f (le_antisymm (h1 i) hi)⟩
  · rintro ⟨p, t, ht⟩
    have hP := forall_coord_iff_of_mk_eq hs ht
    constructor
    · refine (hP fun u => u ≤ 3 / 4).1 ?_
      rw [forall_fin3_iff p.2]
      simp only [cycPoint_self, cycPoint_add_one, cycPoint_add_two]
      refine ⟨le_rfl, ?_, ?_⟩ <;> linarith [t.2.1, t.2.2]
    · intro h
      have h' := (hP fun u => u < 3 / 4).2 h p.2
      simp at h'

/-- The segment of a corner ends where the segment of the next corner around the same ideal
vertex begins. -/
theorem cutArc_one_eq_cutArc_zero {p q : F × Fin 3} (h : CornerGlued side p q) :
    cutArc side p.1 p.2 1 = cutArc side q.1 q.2 0 := by
  obtain ⟨hne, hside⟩ := h
  refine mk_eq_mk_of_glued ⟨p.2, q.2 + 2, hne, hside, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [fin3_add_two_add_two]
    simp
  · simp
  · rw [fin3_add_two_add_one]
    simp

/-- Two corners whose segments meet are corners at the same ideal vertex. -/
theorem quot_mk_eq_of_cutArc_eq (hs : SideLeTwo side) {p q : F × Fin 3} {t t' : unitInterval}
    (h : cutArc side p.1 p.2 t = cutArc side q.1 q.2 t') :
    Quot.mk (CornerGlued side) p = Quot.mk (CornerGlued side) q := by
  obtain ⟨f, i⟩ := p
  obtain ⟨g, j⟩ := q
  simp only [cutArc_apply] at h
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, hxy⟩ | ⟨k, l, hne, hside, hk, hl, h1, h2⟩
  · have h3 : cycPoint j (3 / 4) ((t' : ℝ) / 4) ((1 - t') / 4) i = 3 / 4 := by
      have e : cycPoint i (3 / 4) ((t : ℝ) / 4) ((1 - t) / 4) i =
          cycPoint j (3 / 4) ((t' : ℝ) / 4) ((1 - t') / 4) i :=
        congrFun (congrArg Subtype.val hxy) i
      rw [cycPoint_self] at e
      exact e.symm
    have hm := cycPoint_mem_idealTriangle j (a := 3 / 4) (b := (t' : ℝ) / 4)
      (c := (1 - t') / 4) (by norm_num) (by linarith [t'.2.1]) (by linarith [t'.2.2])
      (by norm_num) (by linarith [t'.2.2]) (by linarith [t'.2.1]) (by ring)
    rw [eq_of_apply_eq_three_quarters hm h3 (cycPoint_self _ _ _ _)]
  · simp only at hk hl h1 h2
    have hx : ∀ m, cycPoint i (3 / 4) ((t : ℝ) / 4) ((1 - t) / 4) m = 3 / 4 → m = i := by
      intro m hm
      exact eq_of_apply_eq_three_quarters (cycPoint_mem_idealTriangle i (by norm_num)
        (by linarith [t.2.1]) (by linarith [t.2.2]) (by norm_num) (by linarith [t.2.2])
        (by linarith [t.2.1]) (by ring)) hm (cycPoint_self _ _ _ _)
    have hy : ∀ m, cycPoint j (3 / 4) ((t' : ℝ) / 4) ((1 - t') / 4) m = 3 / 4 → m = j := by
      intro m hm
      exact eq_of_apply_eq_three_quarters (cycPoint_mem_idealTriangle j (by norm_num)
        (by linarith [t'.2.1]) (by linarith [t'.2.2]) (by norm_num) (by linarith [t'.2.2])
        (by linarith [t'.2.1]) (by ring)) hm (cycPoint_self _ _ _ _)
    rcases fin3_eq_or k i with rfl | rfl | rfl
    · -- the corner of `f` is the start of the glued side
      rw [cycPoint_self] at h2
      obtain rfl : l + 1 = j := hy _ h2
      refine Quot.sound ⟨?_, ?_⟩
      · rw [fin3_add_one_add_two]
        exact hne
      · rw [fin3_add_one_add_two]
        exact hside
    · -- the corner of `f` is the end of the glued side
      rw [cycPoint_self] at h1
      obtain rfl : l = j := hy _ h1
      refine (Quot.sound ⟨?_, ?_⟩).symm
      · rw [fin3_add_one_add_two]
        exact fun e => hne e.symm
      · rw [fin3_add_one_add_two]
        exact hside.symm
    · rw [cycPoint_self] at hk
      norm_num at hk

/-! ### The boundary circles -/

/-- The union of the segments that cut off the corners at one ideal vertex. -/
def cornerSet (side : F → Fin 3 → E) (v : Quot (CornerGlued side)) :
    Set (IdealRealization side) :=
  ⋃ p ∈ {p : F × Fin 3 | Quot.mk (CornerGlued side) p = v}, range (cutArc side p.1 p.2)

/-- The sets of the ideal vertices cover the segments that cut off the corners. -/
theorem iUnion_cornerSet :
    ⋃ v, cornerSet side v = ⋃ p : F × Fin 3, range (cutArc side p.1 p.2) := by
  ext z
  simp only [cornerSet, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨-, p, -, hz⟩
    exact ⟨p, hz⟩
  · rintro ⟨p, hz⟩
    exact ⟨_, p, rfl, hz⟩

/-- The segments that cut off the corners at one ideal vertex form a connected set. -/
theorem isConnected_cornerSet (v : Quot (CornerGlued side)) : IsConnected (cornerSet side v) := by
  constructor
  · induction v using Quot.ind with
    | mk p => exact ⟨cutArc side p.1 p.2 0, mem_biUnion (show _ = _ from rfl) ⟨0, rfl⟩⟩
  · refine IsPreconnected.biUnion_of_reflTransGen
      (fun p _ => (isConnected_range (cutArc side p.1 p.2).continuous).isPreconnected) ?_
    set t : Set (F × Fin 3) := {p | Quot.mk (CornerGlued side) p = v} with ht
    set r : F × Fin 3 → F × Fin 3 → Prop := fun a b =>
      (range (cutArc side a.1 a.2) ∩ range (cutArc side b.1 b.2)).Nonempty ∧ a ∈ t with hr
    have key : ∀ a b, Relation.EqvGen (CornerGlued side) a b → a ∈ t →
        Relation.ReflTransGen r a b ∧ Relation.ReflTransGen r b a := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        intro ha
        have hb : b ∈ t := (Quot.sound hab).symm.trans ha
        have hne : (range (cutArc side a.1 a.2) ∩ range (cutArc side b.1 b.2)).Nonempty :=
          ⟨_, ⟨1, rfl⟩, ⟨0, (cutArc_one_eq_cutArc_zero hab).symm⟩⟩
        exact ⟨Relation.ReflTransGen.single ⟨hne, ha⟩,
          Relation.ReflTransGen.single ⟨by rwa [inter_comm], hb⟩⟩
      | refl a => exact fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | symm a b hab ih =>
        intro hb
        have ha : a ∈ t := (Quot.eqvGen_sound hab).trans hb
        exact (ih ha).symm
      | trans a b c hab _ ih1 ih2 =>
        intro ha
        have hb : b ∈ t := (Quot.eqvGen_sound hab).symm.trans ha
        exact ⟨(ih1 ha).1.trans (ih2 hb).1, (ih2 hb).2.trans (ih1 ha).2⟩
    intro p hp q hq
    exact (key p q (Quot.eqvGen_exact (hp.trans hq.symm)) hp).1

/-- The segments that cut off the corners at one ideal vertex form a closed set. -/
theorem isClosed_cornerSet [Finite F] [T2Space (IdealRealization side)]
    (v : Quot (CornerGlued side)) : IsClosed (cornerSet side v) :=
  (Set.toFinite _).isClosed_biUnion fun p _ =>
    (isCompact_range (cutArc side p.1 p.2).continuous).isClosed

/-- The segments that cut off the corners at two different ideal vertices do not meet. -/
theorem disjoint_cornerSet (hs : SideLeTwo side) {v w : Quot (CornerGlued side)} (hvw : v ≠ w) :
    Disjoint (cornerSet side v) (cornerSet side w) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨p, hp, t, rfl⟩ := mem_iUnion₂.1 hz
  obtain ⟨q, hq, t', ht'⟩ := mem_iUnion₂.1 hz'
  exact hvw (hp.symm.trans ((quot_mk_eq_of_cutArc_eq hs ht'.symm).trans hq))

/-! ### The points at which the truncated surface is not planar -/

/-- A glued space of ideal triangles without boundary side is planar at every point. -/
theorem isPlanarAt_of_forall_exists_ne (hs : SideLeTwo side)
    (hclosed : ∀ p : F × Fin 3, ∃ q, q ≠ p ∧ side q.1 q.2 = side p.1 p.2)
    (z : IdealRealization side) : IsPlanarAt z := by
  have : Fact (SideLeTwo side) := ⟨hs⟩
  refine isPlanarAt_of_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin ?_
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  obtain ⟨g, x, rfl⟩ := exists_rep z
  obtain ⟨j, -, hj⟩ := (mk_mem_boundary_iff g x).1 hb
  obtain ⟨q, hq, hside⟩ := hclosed (g, j)
  exact hq (hj q hside)

/-- The truncated surface of a glued space without boundary side is not planar exactly at the
points with a coordinate equal to `3 / 4`. -/
theorem not_isPlanarAt_truncated_iff (hs : SideLeTwo side)
    (hclosed : ∀ p : F × Fin 3, ∃ q, q ≠ p ∧ side q.1 q.2 = side p.1 p.2)
    (a : ↥(truncated side)) :
    ¬ IsPlanarAt a ↔ (a : IdealRealization side) ∉ truncatedInterior side := by
  constructor
  · intro h ha
    exact h (IsPlanarAt.of_mem_interior (truncatedInterior_subset_interior hs ha)
      (isPlanarAt_of_forall_exists_ne hs hclosed _))
  · intro h
    obtain ⟨z, hz⟩ := a
    have hz' : z ∈ truncated side \ truncatedInterior side := ⟨hz, h⟩
    rw [truncated_diff_truncatedInterior hs] at hz'
    obtain ⟨p, t, rfl⟩ := mem_iUnion.1 hz'
    refine not_isPlanarAt_of_mem_closure_compl hz
      (isPlanarAt_of_forall_exists_ne hs hclosed _) ?_
    exact mk_mem_closure_compl_truncated hs p.1 (i := p.2) (by simp)

/-- **The boundary circles of the truncated surface.**  The points at which the truncated
surface of a glued space of finitely many ideal triangles without boundary side is not planar
have one connected component for every ideal vertex. -/
theorem card_connectedComponents_not_isPlanarAt_truncated [Finite F]
    [T2Space (IdealRealization side)] (hs : SideLeTwo side)
    (hclosed : ∀ p : F × Fin 3, ∃ q, q ≠ p ∧ side q.1 q.2 = side p.1 p.2) :
    Nat.card (ConnectedComponents {a : ↥(truncated side) // ¬ IsPlanarAt a}) =
      Nat.card (Quot (CornerGlued side)) := by
  have hU : (⋃ v, cornerSet side v) = truncated side \ truncatedInterior side := by
    rw [iUnion_cornerSet, truncated_diff_truncatedInterior hs]
  let e : {a : ↥(truncated side) // ¬ IsPlanarAt a} ≃ₜ ↥(⋃ v, cornerSet side v) :=
    { toFun := fun a => ⟨a.1.1, by
        rw [hU]
        exact ⟨a.1.2, (not_isPlanarAt_truncated_iff hs hclosed a.1).1 a.2⟩⟩
      invFun := fun z => ⟨⟨z.1, (hU ▸ z.2 : z.1 ∈ truncated side \ truncatedInterior side).1⟩,
        (not_isPlanarAt_truncated_iff hs hclosed _).2
          (hU ▸ z.2 : z.1 ∈ truncated side \ truncatedInterior side).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rw [FinitePieces.card_connectedComponents_congr e]
  exact FinitePieces.card_connectedComponents (fun v => isConnected_cornerSet v)
    (fun v => isClosed_cornerSet v) fun v w hvw => disjoint_cornerSet hs hvw

end IdealRealization

end Surface
