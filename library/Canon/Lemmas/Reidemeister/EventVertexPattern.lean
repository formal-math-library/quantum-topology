/-
The vertex events of a moving polygon as changes of its crossing pattern.
-/
import Canon.Lemmas.Reidemeister.EventVertexNear
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# Vertex events as changes of the crossing pattern

When a projected vertex of a moving polygon passes through a projected edge `h`, the crossing
pattern (`Reidemeister.Pattern`) of the polygon changes in one of two ways, according to the
position of the two neighbours of the vertex:

* `Reidemeister.VertexNear.poke`: if they project to the same side of the line of `h`, the
  pattern with the vertex beyond the line is the pattern with the vertex before the line with two
  crossings added (`Reidemeister.Pattern.Poke`);
* `Reidemeister.VertexNear.migrate`: if they project to opposite sides, one crossing passes from
  the edge arriving at the vertex to the edge leaving it (`Reidemeister.Pattern.Migrate`).

Both are stated for two configurations in `ℝ³` that are near the configuration of the event in
the sense of `Reidemeister.VertexNear`, and then for a family of configurations depending
continuously on a real parameter (`Reidemeister.exists_poke_of_vertex_event`,
`Reidemeister.exists_migrate_of_vertex_event`), in the form used by the induction over the
events of a slide.
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι : Type*}

variable {next : ι → ι}

/-- The crossing pattern of a configuration in `ℝ³`, written with the crossing data of the
vertical projection and the third coordinate. -/
theorem pattern_eq_mk (v : ι → EuclideanSpace ℝ (Fin 3)) :
    pattern next v =
      { cross := Crosses shadowL next v
        before := fun a b c => xParam shadowL next v a b < xParam shadowL next v a c
        over := fun a b => 0 < gap shadowL heightL next v a b
        left := fun a b => 0 < planeDet (pdir shadowL next v a) (pdir shadowL next v b) } := by
  have h1 : Cross next v = Crosses shadowL next v := by
    funext a b
    exact propext cross_iff_crosses
  have h2 : (fun a b c => crossParam next v a b < crossParam next v a c) =
      fun a b c => xParam shadowL next v a b < xParam shadowL next v a c := by
    funext a b c
    rw [crossParam_eq_xParam, crossParam_eq_xParam]
  have h3 : IsOver next v = fun a b => 0 < gap shadowL heightL next v a b := by
    funext a b
    exact propext isOver_iff_gap_pos
  have h4 : IsLeft next v =
      fun a b => 0 < planeDet (pdir shadowL next v a) (pdir shadowL next v b) := by
    funext a b
    exact propext isLeft_iff_planeDet_pos
  simp only [pattern, h1, h2, h3, h4]

/-- **Two crossings appear.**  Let `wx` and `wy` be two configurations near a configuration `v₀`
in which the vertex `next u` projects onto the edge `h`, the two neighbours of the vertex
projecting strictly to the same side of the line of `h`.  If in `wx` the vertex projects to the
side of its neighbours and in `wy` to the other side, then the pattern of `wy` is the pattern of
`wx` with the corner at the vertex pushed across `h`. -/
theorem VertexNear.poke {v₀ wx wy : ι → EuclideanSpace ℝ (Fin 3)} {u h : ι} {s : ℝ}
    (hx : VertexNear shadowL heightL next v₀ wx u h s)
    (hy : VertexNear shadowL heightL next v₀ wy u h s)
    (hne : h ≠ u ∧ h ≠ next u ∧ u ≠ next u)
    (hside : 0 < lineSide shadowL next v₀ h u * lineSide shadowL next v₀ h (next (next u)))
    (hsx : 0 < lineSide shadowL next v₀ h u * lineSide shadowL next wx h (next u))
    (hsy : lineSide shadowL next v₀ h u * lineSide shadowL next wy h (next u) < 0) :
    Pattern.Poke next (pattern next wx) (pattern next wy) u h := by
  rw [pattern_eq_mk, pattern_eq_mk]
  have nx1 : ¬ Crosses shadowL next wx u h := fun hc => absurd (hx.cross_in.mp hc) (not_lt.mpr hsx.le)
  have nx2 : ¬ Crosses shadowL next wx (next u) h := fun hc =>
    absurd ((mul_neg_iff_mul_neg_of_mul_pos hside).mp (hx.cross_out.mp hc)) (not_lt.mpr hsx.le)
  have cy1 : Crosses shadowL next wy u h := hy.cross_in.mpr hsy
  have cy2 : Crosses shadowL next wy (next u) h :=
    hy.cross_out.mpr ((mul_neg_iff_mul_neg_of_mul_pos hside).mpr hsy)
  have hexc : ∀ a b, Crosses shadowL next wx a b → ¬ VertexExc next u h a b := by
    rintro a b hc (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact nx1 hc
    · exact nx1 hc.symm
    · exact nx2 hc
    · exact nx2 hc.symm
  have h0 : ∀ a b, Crosses shadowL next wx a b → Crosses shadowL next v₀ a b := fun a b hc =>
    (hx.cross a b (hexc a b hc)).mp hc
  refine ⟨hne, ⟨nx1, nx2⟩, ⟨cy1, cy2⟩, fun c d hc => (hy.cross c d (hexc c d hc)).mpr (h0 c d hc),
    fun c d hc => ?_, fun c d d' h1 h2 => ?_, fun c d hc => ?_, fun c d hc => ?_, ?_, ?_,
    fun d hc => hy.last d (h0 _ _ hc), fun d hc => hy.first d (h0 _ _ hc), fun d hc => ?_⟩
  · by_cases hE : VertexExc next u h c d
    · exact Or.inr hE
    · exact Or.inl ((hx.cross c d hE).mpr ((hy.cross c d hE).mp hc))
  · exact (hx.before c d d' (h0 _ _ h1) (h0 _ _ h2)).trans
      (hy.before c d d' (h0 _ _ h1) (h0 _ _ h2)).symm
  · exact (hx.over c d (h0 _ _ hc)).trans (hy.over c d (h0 _ _ hc)).symm
  · exact (hx.left c d (h0 _ _ hc)).trans (hy.left c d (h0 _ _ hc)).symm
  · exact (pos_iff_pos_of_mul_pos hy.over_in).trans (pos_iff_pos_of_mul_pos hy.over_out).symm
  · show 0 < planeDet (pdir shadowL next wy u) (pdir shadowL next wy h) ↔
      ¬ 0 < planeDet (pdir shadowL next wy (next u)) (pdir shadowL next wy h)
    have l1 := pos_iff_pos_of_mul_pos hy.left_in
    have l2 : 0 < planeDet (pdir shadowL next wy (next u)) (pdir shadowL next wy h) ↔
        0 < -lineSide shadowL next v₀ h (next (next u)) :=
      pos_iff_pos_of_mul_pos (by have := hy.left_out; rw [mul_neg]; linarith)
    have l3 := pos_iff_pos_of_mul_pos hside
    rw [l1, l2, l3, neg_pos, not_lt]
    have hw : lineSide shadowL next v₀ h (next (next u)) ≠ 0 := fun h0 => by simp [h0] at hside
    exact ⟨fun h1 => h1.le, fun h1 => lt_of_le_of_ne h1 hw.symm⟩
  · have hc' := h0 _ _ hc
    exact (hy.place_in d hc').1.trans (hy.place_out d hc').1.symm

/-- **A crossing passes to the next edge.**  Let `wx` and `wy` be two configurations near a
configuration `v₀` in which the vertex `next u` projects onto the edge `h`, the two neighbours of
the vertex projecting strictly to opposite sides of the line of `h`.  If in `wx` the vertex
projects to the side opposite to the start of `u`, so that `u` crosses `h`, and in `wy` to the
side of the start of `u`, so that `next u` crosses `h`, then the pattern of `wy` is the pattern
of `wx` with that crossing passed from `u` to `next u`. -/
theorem VertexNear.migrate {v₀ wx wy : ι → EuclideanSpace ℝ (Fin 3)} {u h : ι} {s : ℝ}
    (hx : VertexNear shadowL heightL next v₀ wx u h s)
    (hy : VertexNear shadowL heightL next v₀ wy u h s)
    (hne : h ≠ u ∧ h ≠ next u ∧ u ≠ next u)
    (hside : lineSide shadowL next v₀ h u * lineSide shadowL next v₀ h (next (next u)) < 0)
    (hsx : lineSide shadowL next v₀ h u * lineSide shadowL next wx h (next u) < 0)
    (hsy : 0 < lineSide shadowL next v₀ h u * lineSide shadowL next wy h (next u)) :
    Pattern.Migrate next (pattern next wx) (pattern next wy) u h := by
  rw [pattern_eq_mk, pattern_eq_mk]
  have cx1 : Crosses shadowL next wx u h := hx.cross_in.mpr hsx
  have nx2 : ¬ Crosses shadowL next wx (next u) h := fun hc =>
    absurd ((mul_neg_iff_mul_pos_of_mul_neg hside).mp (hx.cross_out.mp hc)) (not_lt.mpr hsx.le)
  have ny1 : ¬ Crosses shadowL next wy u h := fun hc => absurd (hy.cross_in.mp hc) (not_lt.mpr hsy.le)
  have cy2 : Crosses shadowL next wy (next u) h :=
    hy.cross_out.mpr ((mul_neg_iff_mul_pos_of_mul_neg hside).mpr hsy)
  have hexc : ∀ a b, Crosses shadowL next wx a b → Crosses shadowL next wy a b →
      ¬ VertexExc next u h a b := by
    rintro a b hcx hcy (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ny1 hcy
    · exact ny1 hcy.symm
    · exact nx2 hcx
    · exact nx2 hcx.symm
  have h0 : ∀ a b, Crosses shadowL next wx a b → Crosses shadowL next wy a b → Crosses shadowL next v₀ a b :=
    fun a b hcx hcy => (hx.cross a b (hexc a b hcx hcy)).mp hcx
  refine ⟨hne, ⟨cx1, nx2⟩, ⟨ny1, cy2⟩, fun c d e1 e2 e3 e4 => ?_, fun c d d' h1 h2 h3 h4 => ?_,
    fun c d h1 h2 => ?_, fun c d h1 h2 => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun d hc hdb => ?_,
    fun d hc hdb => ?_, fun d hc hda => ?_⟩
  · have hE : ¬ VertexExc next u h c d := by
      rintro (h | h | h | h)
      · exact e1 h
      · exact e2 h
      · exact e3 h
      · exact e4 h
    exact (hx.cross c d hE).trans (hy.cross c d hE).symm
  · exact (hx.before c d d' (h0 _ _ h1 h3) (h0 _ _ h2 h4)).trans
      (hy.before c d d' (h0 _ _ h1 h3) (h0 _ _ h2 h4)).symm
  · exact (hx.over c d (h0 _ _ h1 h2)).trans (hy.over c d (h0 _ _ h1 h2)).symm
  · exact (hx.left c d (h0 _ _ h1 h2)).trans (hy.left c d (h0 _ _ h1 h2)).symm
  · exact (pos_iff_pos_of_mul_pos hx.over_in).trans (pos_iff_pos_of_mul_pos hy.over_out).symm
  · show 0 < gap shadowL heightL next wx h u ↔ 0 < gap shadowL heightL next wy h (next u)
    rw [gap_swap wx u h, gap_swap wy (next u) h]
    exact (pos_iff_pos_of_mul_pos (by rw [neg_mul_neg]; exact hx.over_in)).trans
      (pos_iff_pos_of_mul_pos (by rw [neg_mul_neg]; exact hy.over_out)).symm
  · show 0 < planeDet (pdir shadowL next wx u) (pdir shadowL next wx h) ↔
      0 < planeDet (pdir shadowL next wy (next u)) (pdir shadowL next wy h)
    have l1 := pos_iff_pos_of_mul_pos hx.left_in
    have l2 : 0 < planeDet (pdir shadowL next wy (next u)) (pdir shadowL next wy h) ↔
        0 < -lineSide shadowL next v₀ h (next (next u)) :=
      pos_iff_pos_of_mul_pos (by have := hy.left_out; rw [mul_neg]; linarith)
    have l3 : 0 < lineSide shadowL next v₀ h u ↔ 0 < -lineSide shadowL next v₀ h (next (next u)) :=
      pos_iff_pos_of_mul_pos (by rw [mul_neg]; linarith)
    exact l1.trans (l3.trans l2.symm)
  · show 0 < planeDet (pdir shadowL next wx h) (pdir shadowL next wx u) ↔
      0 < planeDet (pdir shadowL next wy h) (pdir shadowL next wy (next u))
    rw [planeDet_swap (pdir shadowL next wx u) (pdir shadowL next wx h),
      planeDet_swap (pdir shadowL next wy (next u)) (pdir shadowL next wy h)]
    have m1 : 0 < -planeDet (pdir shadowL next wx u) (pdir shadowL next wx h) ↔
        0 < -lineSide shadowL next v₀ h u :=
      pos_iff_pos_of_mul_pos (by rw [neg_mul_neg]; exact hx.left_in)
    have m2 : 0 < -planeDet (pdir shadowL next wy (next u)) (pdir shadowL next wy h) ↔
        0 < lineSide shadowL next v₀ h (next (next u)) :=
      pos_iff_pos_of_mul_pos (by have := hy.left_out; rw [neg_mul]; linarith)
    have m3 : 0 < -lineSide shadowL next v₀ h u ↔ 0 < lineSide shadowL next v₀ h (next (next u)) :=
      pos_iff_pos_of_mul_pos (by rw [neg_mul]; linarith)
    exact m1.trans (m3.trans m2.symm)
  · have hE : ¬ VertexExc next u h u d := by
      rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
      · exact hdb e
      · exact hne.1 e.symm
      · exact hne.2.2 e
      · exact hne.1 e.symm
    exact hx.last d ((hx.cross u d hE).mp hc)
  · have hE : ¬ VertexExc next u h (next u) d := by
      rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩)
      · exact hne.2.2 e.symm
      · exact hne.2.1 e.symm
      · exact hdb e
      · exact hne.2.1 e.symm
    exact hy.first d ((hy.cross (next u) d hE).mp hc)
  · have hE : ¬ VertexExc next u h h d := by
      rintro (⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩)
      · exact hne.1 e
      · exact hda e
      · exact hne.2.1 e
      · subst e
        exact nx2 hc.symm
    have hc' := (hx.cross h d hE).mp hc
    exact ⟨(hx.place_in d hc').1.trans (hy.place_out d hc').1.symm,
      (hx.place_in d hc').2.trans (hy.place_out d hc').2.symm⟩

/-! ### Families depending on a real parameter -/

section Space

variable {v : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {e : ℝ}

/-- Around a vertex event of a family of configurations in `ℝ³` depending continuously on a real
parameter, all configurations are near the configuration of the event, and of two
configurations on different sides of the event exactly one has the vertex on the side of the
start of the arriving edge. -/
theorem exists_vertexNear_of_vertex_event [Finite ι]
    (hv : ∀ a, ContinuousAt (fun τ => v τ a) e) (hemb : IsEmbedded next (v e))
    {u h : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v e (next u)) = shadowL (edgePoint next (v e) h s))
    (hu : lineSide shadowL next (v e) h u ≠ 0)
    (hw : lineSide shadowL next (v e) h (next (next u)) ≠ 0)
    (hst : ∀ a b, ¬ VertexExc next u h a b → PairStable shadowL next (v e) a b)
    (htr : ∀ a b c, Crosses shadowL next (v e) a b → Crosses shadowL next (v e) a c → b ≠ c →
      xParam shadowL next (v e) a b ≠ xParam shadowL next (v e) a c)
    (hchange : ∃ δ₀ > 0, ∀ s' t, e - δ₀ < s' → s' < e → e < t → t < e + δ₀ →
      lineSide shadowL next (v s') h (next u) * lineSide shadowL next (v t) h (next u) < 0) :
    ∃ δ > 0, ∀ s' t, e - δ < s' → s' < e → e < t → t < e + δ →
      VertexNear shadowL heightL next (v e) (v s') u h s ∧
      VertexNear shadowL heightL next (v e) (v t) u h s ∧
      (0 < lineSide shadowL next (v e) h u * lineSide shadowL next (v s') h (next u) ∧
          lineSide shadowL next (v e) h u * lineSide shadowL next (v t) h (next u) < 0 ∨
        lineSide shadowL next (v e) h u * lineSide shadowL next (v s') h (next u) < 0 ∧
          0 < lineSide shadowL next (v e) h u * lineSide shadowL next (v t) h (next u)) := by
  have hN := eventually_vertexNear (z := heightL) hv
    (fun _ _ => eq_of_shadowL_eq_of_heightL_eq) hemb hs hm hu hw hst htr
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp hN
  obtain ⟨δ₀, hδ₀, h0⟩ := hchange
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun s' t hs1 hs2 ht1 ht2 => ?_⟩
  have hs' : dist s' e < δ₁ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right δ₀ δ₁]
  have ht' : dist t e < δ₁ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right δ₀ δ₁]
  refine ⟨h1 hs', h1 ht', ?_⟩
  have hLL := h0 s' t (by linarith [min_le_left δ₀ δ₁]) hs2 ht1 (by linarith [min_le_left δ₀ δ₁])
  have key : (lineSide shadowL next (v e) h u * lineSide shadowL next (v s') h (next u)) *
      (lineSide shadowL next (v e) h u * lineSide shadowL next (v t) h (next u)) < 0 := by
    have e1 : (lineSide shadowL next (v e) h u * lineSide shadowL next (v s') h (next u)) *
        (lineSide shadowL next (v e) h u * lineSide shadowL next (v t) h (next u)) =
        lineSide shadowL next (v e) h u ^ 2 *
          (lineSide shadowL next (v s') h (next u) * lineSide shadowL next (v t) h (next u)) := by
      ring
    rw [e1]
    exact mul_neg_of_pos_of_neg (by positivity) hLL
  exact mul_neg_iff.mp key

/-- **The vertex event, two crossings appear or disappear.**  Let `v τ` be configurations in
`ℝ³` depending continuously on a real parameter, and suppose that at the time `e` the vertex
`next u` projects to an interior point of the projected edge `h`, that its two neighbours project
strictly to the same side of the line of `h`, that all other pairs of edges are stable and no
two crossings lie at the same place of an edge, and that the vertex passes from one side of the
line of `h` to the other at the time `e`.  Then for all times `s' < e < t` close to `e` the
pattern at one of the two times is the pattern at the other with the corner at the vertex pushed
across `h`. -/
theorem exists_poke_of_vertex_event [Finite ι]
    (hv : ∀ a, ContinuousAt (fun τ => v τ a) e) (hemb : IsEmbedded next (v e))
    {u h : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v e (next u)) = shadowL (edgePoint next (v e) h s))
    (hside : 0 < lineSide shadowL next (v e) h u *
      lineSide shadowL next (v e) h (next (next u)))
    (hst : ∀ a b, ¬ VertexExc next u h a b → PairStable shadowL next (v e) a b)
    (htr : ∀ a b c, Crosses shadowL next (v e) a b → Crosses shadowL next (v e) a c → b ≠ c →
      xParam shadowL next (v e) a b ≠ xParam shadowL next (v e) a c)
    (hchange : ∃ δ₀ > 0, ∀ s' t, e - δ₀ < s' → s' < e → e < t → t < e + δ₀ →
      lineSide shadowL next (v s') h (next u) * lineSide shadowL next (v t) h (next u) < 0) :
    ∃ δ > 0, ∀ s' t, e - δ < s' → s' < e → e < t → t < e + δ →
      Pattern.Poke next (pattern next (v s')) (pattern next (v t)) u h ∨
        Pattern.Poke next (pattern next (v t)) (pattern next (v s')) u h := by
  have hu : lineSide shadowL next (v e) h u ≠ 0 := fun h0 => by simp [h0] at hside
  have hw : lineSide shadowL next (v e) h (next (next u)) ≠ 0 := fun h0 => by simp [h0] at hside
  obtain ⟨hhu, hhm⟩ := ne_of_vertex_on_edge hs hm hu
  have hum : u ≠ next u := by
    intro e'
    have := (lineSide_of_end (v e) hm).1
    rw [← e'] at this
    exact hu this
  obtain ⟨δ, hδ, H⟩ := exists_vertexNear_of_vertex_event hv hemb hs hm hu hw hst htr hchange
  refine ⟨δ, hδ, fun s' t hs1 hs2 ht1 ht2 => ?_⟩
  obtain ⟨nx, ny, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := H s' t hs1 hs2 ht1 ht2
  · left
    exact nx.poke ny ⟨hhu, hhm, hum⟩ hside a1 a2
  · right
    exact ny.poke nx ⟨hhu, hhm, hum⟩ hside a2 a1

/-- **The vertex event, a crossing passes to the neighbouring edge.**  Let `v τ` be
configurations in `ℝ³` depending continuously on a real parameter, and suppose that at the time
`e` the vertex `next u` projects to an interior point of the projected edge `h`, that its two
neighbours project strictly to opposite sides of the line of `h`, that all other pairs of edges
are stable and no two crossings lie at the same place of an edge, and that the vertex passes from
one side of the line of `h` to the other at the time `e`.  Then for all times `s' < e < t` close
to `e` the pattern at one of the two times is the pattern at the other with the crossing of `u`
and `h` passed to the edge `next u`. -/
theorem exists_migrate_of_vertex_event [Finite ι]
    (hv : ∀ a, ContinuousAt (fun τ => v τ a) e) (hemb : IsEmbedded next (v e))
    {u h : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v e (next u)) = shadowL (edgePoint next (v e) h s))
    (hside : lineSide shadowL next (v e) h u *
      lineSide shadowL next (v e) h (next (next u)) < 0)
    (hst : ∀ a b, ¬ VertexExc next u h a b → PairStable shadowL next (v e) a b)
    (htr : ∀ a b c, Crosses shadowL next (v e) a b → Crosses shadowL next (v e) a c → b ≠ c →
      xParam shadowL next (v e) a b ≠ xParam shadowL next (v e) a c)
    (hchange : ∃ δ₀ > 0, ∀ s' t, e - δ₀ < s' → s' < e → e < t → t < e + δ₀ →
      lineSide shadowL next (v s') h (next u) * lineSide shadowL next (v t) h (next u) < 0) :
    ∃ δ > 0, ∀ s' t, e - δ < s' → s' < e → e < t → t < e + δ →
      Pattern.Migrate next (pattern next (v s')) (pattern next (v t)) u h ∨
        Pattern.Migrate next (pattern next (v t)) (pattern next (v s')) u h := by
  have hu : lineSide shadowL next (v e) h u ≠ 0 := fun h0 => by simp [h0] at hside
  have hw : lineSide shadowL next (v e) h (next (next u)) ≠ 0 := fun h0 => by simp [h0] at hside
  obtain ⟨hhu, hhm⟩ := ne_of_vertex_on_edge hs hm hu
  have hum : u ≠ next u := by
    intro e'
    have := (lineSide_of_end (v e) hm).1
    rw [← e'] at this
    exact hu this
  obtain ⟨δ, hδ, H⟩ := exists_vertexNear_of_vertex_event hv hemb hs hm hu hw hst htr hchange
  refine ⟨δ, hδ, fun s' t hs1 hs2 ht1 ht2 => ?_⟩
  obtain ⟨nx, ny, ⟨a1, a2⟩ | ⟨a1, a2⟩⟩ := H s' t hs1 hs2 ht1 ht2
  · right
    exact ny.migrate nx ⟨hhu, hhm, hum⟩ hside a2 a1
  · left
    exact nx.migrate ny ⟨hhu, hhm, hum⟩ hside a1 a2

end Space

end Reidemeister
