/-
Moving the points of edges out of their ends at chosen vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Chords
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.VertexDisc

/-!
# Fans

Choose some ends of edges, at most one at each vertex, so that no edge is chosen at both ends. A
surface is pushed over the vertices at the chosen ends until it leaves these edges: every other
end at such a vertex gets, nearest the vertex, as many points as were on the chosen edge. At a
corner beside a chosen end the arcs keep their order and slide round the corner, at the other
corners of these vertices new arcs are nested round the vertex.

## Main definitions

* `PatternedComplex.IsFanEnds`: the chosen ends.
* `PatternedComplex.fanLevel`, `PatternedComplex.fanCount`: the new numbers of points.
* `PatternedComplex.IsFanEnds.fanPoint`, `PatternedComplex.IsFanEnds.cornerMate`: the old points
  among the new ones and the arcs round the free corners.

## Main results

* `PatternedComplex.IsFanEnds.sameRegion_fanPoint`, `sameRegion_cornerMate`: nothing leaves its
  region.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {U : Finset (Fin C.size)}

/-- Ends of edges, given by their darts, out of which the points are pushed. -/
structure IsFanEnds (U : Finset (Fin C.size)) : Prop where
  /-- An end is chosen with all its darts. -/
  glue_mem : ∀ d, C.kind d = .glued → (C.flip (C.glue d) ∈ U ↔ d ∈ U)
  /-- A vertex has one chosen end at most. -/
  unique : ∀ d ∈ U, ∀ e ∈ U, C.vertexSetoid d e → C.endSetoid d e
  /-- The vertex at the other end of a chosen edge has none. -/
  far : ∀ d ∈ U, ∀ e ∈ U, ¬ C.vertexSetoid (C.flip d) e
  /-- A corner of a cell meets a chosen end once. -/
  corner : ∀ d ∈ U, C.rot d ∉ U
  /-- The caps are away from these vertices. -/
  not_cap : ∀ d ∈ U, ∀ e, C.vertexSetoid d e → C.kind e ≠ .cap

/-- The edge of a dart loses its points. -/
def IsFanLost (U : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  d ∈ U ∨ C.flip d ∈ U

open Classical in
/-- The points coming to every free end at the vertex of a tail. -/
noncomputable def fanLevel (U : Finset (Fin C.size)) (count : Fin C.size → ℕ)
    (d : Fin C.size) : ℕ :=
  if h : ∃ u ∈ U, C.vertexSetoid d u then count h.choose else 0

open Classical in
/-- The numbers of points after pushing. -/
noncomputable def fanCount (U : Finset (Fin C.size)) (count : Fin C.size → ℕ)
    (d : Fin C.size) : ℕ :=
  if IsFanLost U d then 0 else fanLevel U count d + count d + fanLevel U count (C.flip d)

/-- The head of a glued dart is the tail of its partner. -/
theorem vertexSetoid_glue_flip {d : Fin C.size} (h : C.kind d = .glued) :
    C.vertexSetoid (C.glue d) (C.flip d) :=
  Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.kind_glue d).trans h,
    congrArg C.next (C.glue_glue d).symm⟩)) (Setoid.symm' _ (vertexSetoid_next d))

/-- The previous dart at the tail. -/
theorem next_flip_prev (d : Fin C.size) : C.next (C.next⁻¹ d) = d :=
  C.next.apply_symm_apply d

/-- A dart is at the rim's distance that leads to it. -/
theorem dartDist_eq {d e : Fin C.size} {k : ℕ} (hk : k < minimalPeriod C.next d)
    (h : C.next^[k] d = e) : dartDist d e = k := by
  have hs := dartDist_spec (d := d) (e := e) ⟨k, by rw [zpow_natCast, Perm.coe_pow]; exact h⟩
  exact iterate_injOn_Iio_minimalPeriod hs.1 hk (hs.2.trans h.symm)

namespace Pattern

variable (Q : C.Pattern)

/-- The darts of one end of an edge have one number. -/
theorem count_eq_of_endSetoid {d e : Fin C.size} (h : C.endSetoid d e) :
    Q.count d = Q.count e := by
  refine Setoid.eqvGen_le (s := Setoid.ker Q.count) ?_ h
  rintro a _ ⟨-, rfl⟩
  exact ((Q.count_flip _).trans (Q.count_glue a)).symm

end Pattern

namespace IsFanEnds

variable (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- The level is read at any chosen end of the vertex. -/
theorem fanLevel_eq {d u : Fin C.size} (hu : u ∈ U) (hd : C.vertexSetoid d u) :
    fanLevel U Q.count d = Q.count u := by
  have hex : ∃ u ∈ U, C.vertexSetoid d u := ⟨u, hu, hd⟩
  rw [fanLevel, dif_pos hex]
  exact Q.count_eq_of_endSetoid (h.unique _ hex.choose_spec.1 u hu
    (Setoid.trans' _ (Setoid.symm' _ hex.choose_spec.2) hd))

omit h in
/-- Without a chosen end there the level is zero. -/
theorem fanLevel_eq_zero {d : Fin C.size} (hd : ∀ u ∈ U, ¬ C.vertexSetoid d u) :
    fanLevel U Q.count d = 0 :=
  dif_neg fun ⟨u, hu, hdu⟩ => hd u hu hdu

/-- One vertex has one level. -/
theorem fanLevel_congr {d e : Fin C.size} (hde : C.vertexSetoid d e) :
    fanLevel U Q.count d = fanLevel U Q.count e := by
  by_cases hex : ∃ u ∈ U, C.vertexSetoid e u
  · obtain ⟨u, hu, heu⟩ := hex
    rw [h.fanLevel_eq Q hu heu, h.fanLevel_eq Q hu (Setoid.trans' _ hde heu)]
  · rw [fanLevel_eq_zero Q fun u hu hdu =>
      hex ⟨u, hu, Setoid.trans' _ (Setoid.symm' _ hde) hdu⟩,
      fanLevel_eq_zero Q fun u hu hu' => hex ⟨u, hu, hu'⟩]

/-- The level at the head is that at the tail of the next dart. -/
theorem fanLevel_next (d : Fin C.size) :
    fanLevel U Q.count (C.next d) = fanLevel U Q.count (C.flip d) :=
  (h.fanLevel_congr Q (vertexSetoid_next d)).symm

/-- Following a chosen edge from its far end one comes to a free edge. -/
theorem next_free {d : Fin C.size} (hd : C.flip d ∈ U) : ¬ IsFanLost U (C.next d) := by
  rintro (hn | hn)
  · exact h.corner _ hd hn
  · refine h.far _ hn _ hd ?_
    rw [C.flip_flip]
    exact Setoid.symm' _ (vertexSetoid_next d)

/-- Before a chosen end one comes from a free edge. -/
theorem prev_free {d : Fin C.size} (hd : d ∈ U) : ¬ IsFanLost U (C.next⁻¹ d) := by
  rintro (hn | hn)
  · refine h.far _ hn d hd ?_
    have := vertexSetoid_next (C.next⁻¹ d)
    rwa [next_flip_prev] at this
  · refine h.corner _ hn ?_
    rwa [← C.next_apply, next_flip_prev]

/-- Not both ends of an edge are chosen. -/
theorem flip_notMem {d : Fin C.size} (hd : d ∈ U) : C.flip d ∉ U :=
  fun hf => h.far _ hd _ hf (Setoid.refl' _ _)

omit h in
/-- Lost edges are lost from both ends. -/
theorem isFanLost_flip (d : Fin C.size) : IsFanLost U (C.flip d) ↔ IsFanLost U d := by
  rw [IsFanLost, IsFanLost, C.flip_flip, or_comm]

/-- The partner of a glued dart is chosen at its tail when the dart is at its head. -/
theorem glue_mem_iff {d : Fin C.size} (hd : C.kind d = .glued) :
    C.glue d ∈ U ↔ C.flip d ∈ U := by
  rw [← h.glue_mem _ ((C.kind_glue d).trans hd), C.glue_glue]

/-- Lost edges are lost from the glued regions alike. -/
theorem isFanLost_glue (d : Fin C.size) : IsFanLost U (C.glue d) ↔ IsFanLost U d := by
  by_cases hd : C.kind d = .glued
  · rw [IsFanLost, IsFanLost, h.glue_mem_iff hd, h.glue_mem d hd, or_comm]
  · rw [C.glue_eq_self hd]

/-- A glued dart and its partner exchange the levels at tail and head. -/
theorem fanLevel_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    fanLevel U Q.count (C.glue d) = fanLevel U Q.count (C.flip d) ∧
      fanLevel U Q.count (C.flip (C.glue d)) = fanLevel U Q.count d := by
  refine ⟨h.fanLevel_congr Q (vertexSetoid_glue_flip hd), h.fanLevel_congr Q ?_⟩
  have := vertexSetoid_glue_flip (d := C.glue d) ((C.kind_glue d).trans hd)
  rw [C.glue_glue] at this
  exact Setoid.symm' _ this

omit h in
/-- A free edge has the points of both ends and its own. -/
theorem fanCount_of_free {d : Fin C.size} (hd : ¬ IsFanLost U d) :
    fanCount U Q.count d = fanLevel U Q.count d + Q.count d + fanLevel U Q.count (C.flip d) :=
  if_neg hd

omit h in
/-- The new numbers are those seen from the other end. -/
theorem fanCount_flip (d : Fin C.size) :
    fanCount U Q.count (C.flip d) = fanCount U Q.count d := by
  by_cases hl : IsFanLost U d
  · rw [fanCount, fanCount, if_pos hl, if_pos ((isFanLost_flip d).2 hl)]
  · rw [fanCount_of_free Q hl, fanCount_of_free Q fun e => hl ((isFanLost_flip d).1 e),
      C.flip_flip, Q.count_flip]
    omega

/-- The new numbers are those seen from the glued region. -/
theorem fanCount_glue (d : Fin C.size) :
    fanCount U Q.count (C.glue d) = fanCount U Q.count d := by
  by_cases hd : C.kind d = .glued
  · by_cases hl : IsFanLost U d
    · rw [fanCount, fanCount, if_pos hl, if_pos ((h.isFanLost_glue d).2 hl)]
    · obtain ⟨e₁, e₂⟩ := h.fanLevel_glue Q hd
      rw [fanCount_of_free Q hl, fanCount_of_free Q fun e => hl ((h.isFanLost_glue d).1 e),
        Q.count_glue, e₁, e₂]
      omega
  · rw [C.glue_eq_self hd]

omit h in
/-- A dart with points is free. -/
theorem not_isFanLost_of_point (q : Point (fanCount U Q.count)) : ¬ IsFanLost U q.1 := fun hl => by
  have hlt := q.2.2
  simp only [fanCount, if_pos hl] at hlt
  omega

/-- A chosen end has its own number as level, at the dart before it as well. -/
theorem fanLevel_mem {d : Fin C.size} (hd : d ∈ U) :
    fanLevel U Q.count d = Q.count d ∧
      fanLevel U Q.count (C.flip (C.next⁻¹ d)) = Q.count d := by
  refine ⟨h.fanLevel_eq Q hd (Setoid.refl' _ _), h.fanLevel_eq Q hd ?_⟩
  have := vertexSetoid_next (C.next⁻¹ d)
  rwa [next_flip_prev] at this

/-- The dart after a chosen head has the number as level. -/
theorem fanLevel_next_of_mem {d : Fin C.size} (hd : C.flip d ∈ U) :
    fanLevel U Q.count (C.next d) = Q.count d := by
  rw [h.fanLevel_next, (h.fanLevel_mem Q hd).1, Q.count_flip]

open Classical in
/-- An old point among the new ones. -/
noncomputable def fanPoint (p : Point Q.count) : Point (fanCount U Q.count) :=
  if h₁ : p.1 ∈ U then
    ⟨C.next⁻¹ p.1,
      ⟨fanCount U Q.count (C.next⁻¹ p.1) - Q.count p.1 + p.2.1, by
        have := p.2.2
        have := (h.fanLevel_mem Q h₁).2
        have := fanCount_of_free Q (h.prev_free h₁)
        omega⟩⟩
  else if h₂ : C.flip p.1 ∈ U then
    ⟨C.next p.1, ⟨p.2.1, by
      have := p.2.2
      have := h.fanLevel_next_of_mem Q h₂
      have := fanCount_of_free Q (h.next_free h₂)
      omega⟩⟩
  else
    ⟨p.1, ⟨fanLevel U Q.count p.1 + p.2.1, by
      have := p.2.2
      have := fanCount_of_free Q (d := p.1) (not_or.2 ⟨h₁, h₂⟩)
      omega⟩⟩

/-- A point at a chosen end goes to the end of the dart before. -/
theorem fanPoint_of_mem {p : Point Q.count} (h₁ : p.1 ∈ U) :
    (h.fanPoint Q p).1 = C.next⁻¹ p.1 ∧
      (h.fanPoint Q p).2.1 + Q.count p.1 = fanCount U Q.count (h.fanPoint Q p).1 + p.2.1 ∧
      fanLevel U Q.count (C.flip (h.fanPoint Q p).1) = Q.count p.1 := by
  have e : h.fanPoint Q p = _ := dif_pos h₁
  have := (h.fanLevel_mem Q h₁).2
  have := fanCount_of_free Q (h.prev_free h₁)
  rw [e]
  exact ⟨rfl, by simp only; omega, (h.fanLevel_mem Q h₁).2⟩

/-- A point at a chosen head goes to the start of the next dart. -/
theorem fanPoint_of_flip_mem {p : Point Q.count} (h₂ : C.flip p.1 ∈ U) :
    (h.fanPoint Q p).1 = C.next p.1 ∧ (h.fanPoint Q p).2.1 = p.2.1 ∧
      fanLevel U Q.count (h.fanPoint Q p).1 = Q.count p.1 := by
  have h₁ : p.1 ∉ U := fun hm => h.flip_notMem hm h₂
  have e : h.fanPoint Q p = _ := (dif_neg h₁).trans (dif_pos h₂)
  rw [e]
  exact ⟨rfl, rfl, h.fanLevel_next_of_mem Q h₂⟩

/-- Other points stay, after those coming to the tail. -/
theorem fanPoint_of_free {p : Point Q.count} (hp : ¬ IsFanLost U p.1) :
    (h.fanPoint Q p).1 = p.1 ∧
      (h.fanPoint Q p).2.1 = fanLevel U Q.count (h.fanPoint Q p).1 + p.2.1 ∧
      Q.count (h.fanPoint Q p).1 = Q.count p.1 := by
  obtain ⟨h₁, h₂⟩ := not_or.1 hp
  have e : h.fanPoint Q p = _ := (dif_neg h₁).trans (dif_neg h₂)
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

omit h in
/-- A point coming to a corner without chosen end. -/
def IsCornerPoint (q : Point (fanCount U Q.count)) : Prop :=
  q.2.1 < fanLevel U Q.count q.1 ∧ C.flip (C.next⁻¹ q.1) ∉ U ∨
    fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1) ∧ C.next q.1 ∉ U

/-- The old points are not at free corners. -/
theorem not_isCornerPoint_fanPoint (p : Point Q.count) : ¬ IsCornerPoint Q (h.fanPoint Q p) := by
  have hp := p.2.2
  have := fanCount_of_free Q (not_isFanLost_of_point Q (h.fanPoint Q p))
  intro hc
  by_cases h₁ : p.1 ∈ U
  · obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_mem Q h₁
    rcases hc with ⟨hlt, -⟩ | ⟨-, hn⟩
    · have := (h.fanPoint_of_mem Q h₁).2.2
      omega
    · exact hn (by rw [e₁, next_flip_prev]; exact h₁)
  by_cases h₂ : C.flip p.1 ∈ U
  · obtain ⟨e₁, e₂, e₃⟩ := h.fanPoint_of_flip_mem Q h₂
    rcases hc with ⟨-, hn⟩ | ⟨hle, -⟩
    · exact hn (by rw [e₁, Perm.inv_def, Equiv.symm_apply_apply]; exact h₂)
    · omega
  · obtain ⟨e₁, e₂, e₃⟩ := h.fanPoint_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    rcases hc with ⟨hlt, -⟩ | ⟨hle, -⟩ <;> omega

/-- Every other new point is an old one. -/
theorem exists_fanPoint {q : Point (fanCount U Q.count)} (hq : ¬ IsCornerPoint Q q) :
    ∃ p, h.fanPoint Q p = q := by
  have hfree := not_isFanLost_of_point Q q
  have hc := fanCount_of_free Q hfree
  have hq' := q.2.2
  simp only [IsCornerPoint, not_or, not_and, not_not] at hq
  by_cases hlow : q.2.1 < fanLevel U Q.count q.1
  · have hU := hq.1 hlow
    have hl := h.fanLevel_next_of_mem Q hU
    rw [next_flip_prev] at hl
    refine ⟨⟨C.next⁻¹ q.1, ⟨q.2.1, by omega⟩⟩, ?_⟩
    obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_flip_mem Q
      (p := ⟨C.next⁻¹ q.1, ⟨q.2.1, by omega⟩⟩) hU
    exact Point.ext_val (e₁.trans (next_flip_prev _)) e₂
  by_cases hhigh : fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1)
  · have hU := hq.2 hhigh
    have hl := (h.fanLevel_mem Q hU).1
    rw [h.fanLevel_next] at hl
    let p : Point Q.count :=
      ⟨C.next q.1, ⟨q.2.1 + Q.count (C.next q.1) - fanCount U Q.count q.1, by omega⟩⟩
    have hp : C.next⁻¹ p.1 = q.1 := C.next.symm_apply_apply _
    obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_mem Q (p := p) hU
    refine ⟨p, Point.ext_val (e₁.trans hp) ?_⟩
    have := congrArg (fanCount U Q.count) (e₁.trans hp)
    have : p.2.1 = q.2.1 + Q.count (C.next q.1) - fanCount U Q.count q.1 := rfl
    change (h.fanPoint Q p).2.1 + Q.count (C.next q.1) = _ at e₂
    omega
  · refine ⟨⟨q.1, ⟨q.2.1 - fanLevel U Q.count q.1, by omega⟩⟩, ?_⟩
    obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_free Q
      (p := ⟨q.1, ⟨q.2.1 - fanLevel U Q.count q.1, by omega⟩⟩) hfree
    exact Point.ext_val e₁ (e₂.trans (by simp only [congrArg (fanLevel U Q.count) e₁]; omega))

/-- The level at the tail is that at the head of the dart before. -/
theorem fanLevel_prev (d : Fin C.size) :
    fanLevel U Q.count (C.flip (C.next⁻¹ d)) = fanLevel U Q.count d := by
  rw [← h.fanLevel_next, next_flip_prev]

/-- Where points come to a free corner the edge before is free. -/
theorem prev_free_of_level {d : Fin C.size} (hn : fanLevel U Q.count d ≠ 0)
    (hd : C.flip (C.next⁻¹ d) ∉ U) : ¬ IsFanLost U (C.next⁻¹ d) := by
  rintro (hl | hl)
  · refine hn (fanLevel_eq_zero Q fun u hu hdu => h.far _ hl u hu (Setoid.trans' _ ?_ hdu))
    have := vertexSetoid_next (C.next⁻¹ d)
    rwa [next_flip_prev] at this
  · exact hd hl

/-- Where points come to a free corner the edge after is free. -/
theorem next_free_of_level {d : Fin C.size} (hn : fanLevel U Q.count (C.flip d) ≠ 0)
    (hd : C.next d ∉ U) : ¬ IsFanLost U (C.next d) := by
  rintro (hl | hl)
  · exact hd hl
  · refine hn (fanLevel_eq_zero Q fun u hu hdu => h.far _ hl u hu ?_)
    rw [C.flip_flip]
    exact Setoid.trans' _ (Setoid.symm' _ (vertexSetoid_next d)) hdu

open Classical in
/-- The other end of the arc round a free corner; other points are kept. -/
noncomputable def cornerMate (q : Point (fanCount U Q.count)) : Point (fanCount U Q.count) :=
  if hl : q.2.1 < fanLevel U Q.count q.1 ∧ C.flip (C.next⁻¹ q.1) ∉ U then
    ⟨C.next⁻¹ q.1, ⟨fanCount U Q.count (C.next⁻¹ q.1) - 1 - q.2.1, by
      have := h.fanLevel_prev Q q.1
      have := fanCount_of_free Q (h.prev_free_of_level Q (by omega) hl.2)
      omega⟩⟩
  else if hh : fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1) ∧
      C.next q.1 ∉ U then
    ⟨C.next q.1, ⟨fanCount U Q.count q.1 - 1 - q.2.1, by
      have := q.2.2
      have := h.fanLevel_next Q q.1
      have := fanCount_of_free Q (h.next_free_of_level Q (by omega) hh.2)
      omega⟩⟩
  else q

/-- The mate of a point coming to a tail. -/
theorem cornerMate_of_tail {q : Point (fanCount U Q.count)}
    (hl : q.2.1 < fanLevel U Q.count q.1) (hd : C.flip (C.next⁻¹ q.1) ∉ U) :
    (h.cornerMate Q q).1 = C.next⁻¹ q.1 ∧
      (h.cornerMate Q q).2.1 = fanCount U Q.count (C.next⁻¹ q.1) - 1 - q.2.1 := by
  have e : h.cornerMate Q q = _ := dif_pos ⟨hl, hd⟩
  rw [e]
  exact ⟨rfl, rfl⟩

/-- The mate of a point coming to a head. -/
theorem cornerMate_of_head {q : Point (fanCount U Q.count)}
    (hh : fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1))
    (hd : C.next q.1 ∉ U) :
    (h.cornerMate Q q).1 = C.next q.1 ∧
      (h.cornerMate Q q).2.1 = fanCount U Q.count q.1 - 1 - q.2.1 := by
  have := fanCount_of_free Q (not_isFanLost_of_point Q q)
  have e : h.cornerMate Q q = _ :=
    (dif_neg fun hl => by omega).trans (dif_pos ⟨hh, hd⟩)
  rw [e]
  exact ⟨rfl, rfl⟩

/-- A point coming to a tail has a mate coming to a head. -/
theorem cornerMate_tail_spec {q : Point (fanCount U Q.count)}
    (hl : q.2.1 < fanLevel U Q.count q.1) (hd : C.flip (C.next⁻¹ q.1) ∉ U) :
    fanCount U Q.count (h.cornerMate Q q).1 ≤
        (h.cornerMate Q q).2.1 + fanLevel U Q.count (C.flip (h.cornerMate Q q).1) ∧
      C.next (h.cornerMate Q q).1 ∉ U := by
  obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q hl hd
  have := h.fanLevel_prev Q q.1
  have := fanCount_of_free Q (h.prev_free_of_level Q (by omega) hd)
  simp only [congrArg (fanCount U Q.count) e₁,
    congrArg (fun d => fanLevel U Q.count (C.flip d)) e₁, e₂, congrArg C.next e₁, next_flip_prev]
  exact ⟨by omega, fun hm => not_isFanLost_of_point Q q (Or.inl hm)⟩

/-- A point coming to a head has a mate coming to a tail. -/
theorem cornerMate_head_spec {q : Point (fanCount U Q.count)}
    (hh : fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1))
    (hd : C.next q.1 ∉ U) :
    (h.cornerMate Q q).2.1 < fanLevel U Q.count (h.cornerMate Q q).1 ∧
      C.flip (C.next⁻¹ (h.cornerMate Q q).1) ∉ U := by
  obtain ⟨e₁, e₂⟩ := h.cornerMate_of_head Q hh hd
  have := q.2.2
  have := h.fanLevel_next Q q.1
  have hprev : C.next⁻¹ (h.cornerMate Q q).1 = q.1 :=
    (congrArg (⇑C.next⁻¹) e₁).trans (C.next.symm_apply_apply _)
  simp only [congrArg (fanLevel U Q.count) e₁, e₂, hprev]
  exact ⟨by omega, fun hm => not_isFanLost_of_point Q q (Or.inr hm)⟩

/-- The mate of a point at a free corner is at one. -/
theorem isCornerPoint_cornerMate {q : Point (fanCount U Q.count)} (hq : IsCornerPoint Q q) :
    IsCornerPoint Q (h.cornerMate Q q) := by
  rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
  · exact Or.inr (h.cornerMate_tail_spec Q hl hd)
  · exact Or.inl (h.cornerMate_head_spec Q hh hd)

/-- The mate of the mate is the point. -/
theorem cornerMate_cornerMate {q : Point (fanCount U Q.count)} (hq : IsCornerPoint Q q) :
    h.cornerMate Q (h.cornerMate Q q) = q := by
  have := q.2.2
  rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
  · obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q hl hd
    obtain ⟨hl', hd'⟩ := h.cornerMate_tail_spec Q hl hd
    obtain ⟨f₁, f₂⟩ := h.cornerMate_of_head Q hl' hd'
    have := h.fanLevel_prev Q q.1
    have := fanCount_of_free Q (h.prev_free_of_level Q (by omega) hd)
    refine Point.ext_val (f₁.trans ((congrArg C.next e₁).trans (next_flip_prev _))) ?_
    rw [f₂, e₂, e₁]
    omega
  · obtain ⟨e₁, e₂⟩ := h.cornerMate_of_head Q hh hd
    obtain ⟨hl', hd'⟩ := h.cornerMate_head_spec Q hh hd
    obtain ⟨f₁, f₂⟩ := h.cornerMate_of_tail Q hl' hd'
    have hprev : C.next⁻¹ (h.cornerMate Q q).1 = q.1 := by
      rw [e₁]
      exact C.next.symm_apply_apply _
    refine Point.ext_val (f₁.trans hprev) ?_
    rw [f₂, e₂, hprev]
    omega

/-- No point is its own mate. -/
theorem cornerMate_ne {q : Point (fanCount U Q.count)} (hq : IsCornerPoint Q q) :
    h.cornerMate Q q ≠ q := by
  intro e
  have := q.2.2
  have := fanCount_of_free Q (not_isFanLost_of_point Q q)
  rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
  · obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q hl hd
    rw [e] at e₁ e₂
    rw [congrArg (fanCount U Q.count) e₁] at *
    have := h.fanLevel_prev Q q.1
    rw [← congrArg (fun d => fanLevel U Q.count (C.flip d)) e₁] at this
    omega
  · obtain ⟨e₁, e₂⟩ := h.cornerMate_of_head Q hh hd
    rw [e] at e₁ e₂
    have := h.fanLevel_next Q q.1
    rw [← congrArg (fanLevel U Q.count) e₁] at this
    omega

/-- The mate is in the same region. -/
theorem sameRegion_cornerMate {q : Point (fanCount U Q.count)} (hq : IsCornerPoint Q q) :
    C.SameRegion q.1 (h.cornerMate Q q).1 := by
  rcases hq with ⟨hl, hd⟩ | ⟨hh, hd⟩
  · rw [(h.cornerMate_of_tail Q hl hd).1]
    exact ⟨-1, by rw [zpow_neg_one]⟩
  · rw [(h.cornerMate_of_head Q hh hd).1]
    exact ⟨1, by rw [zpow_one]⟩

/-- Old points stay in their regions. -/
theorem sameRegion_fanPoint (p : Point Q.count) : C.SameRegion p.1 (h.fanPoint Q p).1 := by
  by_cases h₁ : p.1 ∈ U
  · rw [(h.fanPoint_of_mem Q h₁).1]
    exact ⟨-1, by rw [zpow_neg_one]⟩
  by_cases h₂ : C.flip p.1 ∈ U
  · rw [(h.fanPoint_of_flip_mem Q h₂).1]
    exact ⟨1, by rw [zpow_one]⟩
  · rw [(h.fanPoint_of_free Q (not_or.2 ⟨h₁, h₂⟩)).1]
    exact Perm.SameCycle.refl _ _

end IsFanEnds

end NormalSurfaces.Knottedness.PatternedComplex
