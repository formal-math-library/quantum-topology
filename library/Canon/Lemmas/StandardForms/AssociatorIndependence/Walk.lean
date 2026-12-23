/-
The walks of a tangle diagram, read from any points of its circles.
-/
import Canon.StandardForms.AssociatorIndependence
import Canon.Lemmas.Diagram.SlicedCycle
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Lemmas.StrandChord.GlueCap
import Canon.Lemmas.StandardForms.AssociatorIndependence.Transfer

/-!
# The walks of a tangle diagram

The points joined by one level come one after another on the components.  A circle may be read
from any of its points; for each level some reading has its cut outside that level, and then the
strands through the level are joined pieces and its maximum or minimum is a cap or a cup of the
gluing.

* `StandardForms.AssociatorIndependence.TangleDiagram.IsReading`: readings of the components.
* `StandardForms.AssociatorIndependence.TangleDiagram.exists_reading`: a reading for a level.
* `StandardForms.AssociatorIndependence.TangleDiagram.joined_piece`, `isCap_piece`,
  `isCup_piece`: the joints at that level.
-/

open Kontsevich
open Diagram (simpleThrough)

namespace StandardForms.AssociatorIndependence.TangleDiagram

variable {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)

/-! ### The cuts of a level -/

/-- The points of the cuts. -/
theorem mem_allPoints {x : ℕ × ℕ} :
    x ∈ allPoints u T.slices ↔
      x.1 ≤ T.slices.length ∧ x.2 < ((cutDirs u T.slices).getD x.1 []).length := by
  simp only [allPoints, Level.cutPoints, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, p, hp, rfl⟩
    exact ⟨Nat.le_of_lt_succ hj, hp⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨x.1, Nat.lt_succ_of_le h₁, x.2, h₂, rfl⟩

/-- The directions on the cut above a level. -/
theorem cutDirs_above (j : Fin T.slices.length) :
    (cutDirs u T.slices).getD j [] = Level.signList T.slices[j].top := by
  rw [cutDirs, ← T.joins, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_append_left (by simp), List.getElem_map]
  rfl

/-- The directions on the cut below a level. -/
theorem cutDirs_below (j : Fin T.slices.length) :
    (cutDirs u T.slices).getD (j + 1) [] = Level.signList T.slices[j].bottom := by
  rw [cutDirs, List.map_cons, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp),
    List.getElem_map, List.getElem_map]
  rfl

/-- The numbers of points above and below a level and the directions along its strands. -/
theorem level_dirs (j : Fin T.slices.length) :
    ((cutDirs u T.slices).getD j []).length = T.slices[j].shape.above.length ∧
      ((cutDirs u T.slices).getD (j + 1) []).length = T.slices[j].shape.below.length ∧
      (∀ m < T.slices[j].shape.above.length, ¬ T.slices[j].shape.IsCupEnd m →
        isUpAt u T.slices (j + 1, T.slices[j].shape.thru m) = isUpAt u T.slices (j, m)) ∧
      (∀ t i hi, T.slices[j].shape = Level.Shape.cap t i (hi := hi) →
        isUpAt u T.slices (j + 1, i + 1) = !isUpAt u T.slices (j + 1, i)) ∧
      ∀ t i hi, T.slices[j].shape = Level.Shape.cup t i (hi := hi) →
        isUpAt u T.slices (j, i + 1) = !isUpAt u T.slices (j, i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Level.Shape.dirs_of_orientedRow T.slices[j].oriented
  simp only [isUpAt, T.cutDirs_above j, T.cutDirs_below j]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The row of a level. -/
theorem layer_rows (j : Fin T.slices.length) :
    Diagram.Sliced.layer ((Level.shapes T.slices).map Level.Shape.row) j =
      T.slices[j].shape.row := by
  rw [Diagram.Sliced.layer, List.getD_eq_getElem _ _ (by simp [Level.shapes])]
  simp [Level.shapes]

/-- An upward strand below a level goes on through the level. -/
theorem nextPoint_up (j : Fin T.slices.length) {q : ℕ}
    (h : isUpAt u T.slices ((j : ℕ) + 1, q) = true) :
    nextPoint u T.slices ((j : ℕ) + 1, q) = some (Level.cutPoint
      ((j : ℕ), simpleThrough T.slices[j].shape.row (false, q))) := by
  rw [nextPoint, if_neg (by simp [isLeaving, h]), if_pos h, Diagram.Sliced.exit]
  simp only [Nat.add_sub_cancel]
  rw [T.layer_rows j]

/-- A downward strand above a level goes on through the level. -/
theorem nextPoint_down (j : Fin T.slices.length) {q : ℕ}
    (h : isUpAt u T.slices ((j : ℕ), q) = false) :
    nextPoint u T.slices ((j : ℕ), q) = some (Level.cutPoint
      ((j : ℕ), simpleThrough T.slices[j].shape.row (true, q))) := by
  rw [nextPoint, if_neg (by simp [isLeaving, h, Nat.ne_of_lt j.2]),
    if_neg (by simp [h]), Diagram.Sliced.exit]
  simp only
  rw [T.layer_rows j]

/-- The step along a strand through a level. -/
theorem nextPoint_thru (j : Fin T.slices.length) {m : ℕ} (hm : m < T.slices[j].shape.above.length)
    (hne : ¬ T.slices[j].shape.IsCupEnd m) :
    (isUpAt u T.slices ((j : ℕ), m) = true →
      nextPoint u T.slices ((j : ℕ) + 1, T.slices[j].shape.thru m) = some ((j : ℕ), m)) ∧
    (isUpAt u T.slices ((j : ℕ), m) = false →
      nextPoint u T.slices ((j : ℕ), m) = some ((j : ℕ) + 1, T.slices[j].shape.thru m)) := by
  obtain ⟨hth, -, -⟩ := Level.Shape.simpleThrough_row hm hne
  constructor <;> intro h
  · have hback := Diagram.simpleThrough_simpleThrough_of_lt (s := T.slices[j].shape.row)
      (x := (true, m)) (by rw [Level.Shape.simpleEnds_row.1]; exact hm)
    rw [hth] at hback
    rw [T.nextPoint_up j (((T.level_dirs j).2.2.1 m hm hne).trans h), hback]
    rfl
  · rw [T.nextPoint_down j h, hth]
    rfl

/-- The step along a maximum. -/
theorem nextPoint_cap (j : Fin T.slices.length) {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (e : T.slices[j].shape = Level.Shape.cap t i (hi := hi)) :
    (isUpAt u T.slices ((j : ℕ) + 1, i) = true →
      nextPoint u T.slices ((j : ℕ) + 1, i) = some ((j : ℕ) + 1, i + 1)) ∧
    (isUpAt u T.slices ((j : ℕ) + 1, i + 1) = true →
      nextPoint u T.slices ((j : ℕ) + 1, i + 1) = some ((j : ℕ) + 1, i)) := by
  obtain ⟨h₁, h₂⟩ := Level.Shape.simpleThrough_row_cap t i (hi := hi)
  constructor <;> intro h <;> rw [T.nextPoint_up j h, e]
  · rw [h₁]
    rfl
  · rw [h₂]
    rfl

/-- The step along a minimum. -/
theorem nextPoint_cup (j : Fin T.slices.length) {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (e : T.slices[j].shape = Level.Shape.cup t i (hi := hi)) :
    (isUpAt u T.slices ((j : ℕ), i) = false →
      nextPoint u T.slices ((j : ℕ), i) = some ((j : ℕ), i + 1)) ∧
    (isUpAt u T.slices ((j : ℕ), i + 1) = false →
      nextPoint u T.slices ((j : ℕ), i + 1) = some ((j : ℕ), i)) := by
  obtain ⟨h₁, h₂⟩ := Level.Shape.simpleThrough_row_cup t i (hi := hi)
  constructor <;> intro h <;> rw [T.nextPoint_down j h, e]
  · rw [h₁]
    rfl
  · rw [h₂]
    rfl

/-- The component leaves the point `x` through the level `j`. -/
def StepsInto (j : Fin T.slices.length) (x : ℕ × ℕ) : Prop :=
  x ∈ allPoints u T.slices ∧
    ((x.1 = (j : ℕ) + 1 ∧ isUpAt u T.slices x = true) ∨
      (x.1 = (j : ℕ) ∧ isUpAt u T.slices x = false))

/-- Two steps one after another are not in the same level. -/
theorem not_stepsInto_next (j : Fin T.slices.length) {x y : ℕ × ℕ} (hx : T.StepsInto j x)
    (hy : nextPoint u T.slices x = some y) : ¬ T.StepsInto j y := by
  obtain ⟨hmem, hx⟩ := hx
  obtain ⟨hla, hlb, hthru, hcap, hcup⟩ := T.level_dirs j
  have hlen := (T.mem_allPoints.1 hmem).2
  obtain ⟨cut, q⟩ := x
  rintro ⟨-, hy'⟩
  rcases hx with ⟨rfl, hup⟩ | ⟨rfl, hdown⟩
  · rw [hlb] at hlen
    by_cases hc : T.slices[j].shape.IsCapEnd q
    · cases hs : T.slices[j].shape with
      | @cap t i hi =>
        rw [hs] at hc
        rcases hc with rfl | rfl
        · rw [(T.nextPoint_cap j hs).1 hup] at hy
          cases hy
          have := hcap t q hi hs
          simp_all
        · rw [(T.nextPoint_cap j hs).2 hup] at hy
          cases hy
          have := hcap t i hi hs
          simp_all
      | crossing => rw [hs] at hc; exact hc
      | cup => rw [hs] at hc; exact hc
      | move => rw [hs] at hc; exact hc
    · obtain ⟨m, hm, hne, rfl⟩ := Level.Shape.exists_thru_eq hlen hc
      rw [hthru m hm hne] at hup
      rw [(T.nextPoint_thru j hm hne).1 hup] at hy
      cases hy
      simp_all
  · rw [hla] at hlen
    by_cases hc : T.slices[j].shape.IsCupEnd q
    · cases hs : T.slices[j].shape with
      | @cup t i hi =>
        rw [hs] at hc
        rcases hc with rfl | rfl
        · rw [(T.nextPoint_cup j hs).1 hdown] at hy
          cases hy
          have := hcup t q hi hs
          simp_all
        · rw [(T.nextPoint_cup j hs).2 hdown] at hy
          cases hy
          have := hcup t i hi hs
          simp_all
      | crossing => rw [hs] at hc; exact hc
      | cap => rw [hs] at hc; exact hc
      | move => rw [hs] at hc; exact hc
    · rw [(T.nextPoint_thru j hlen hc).2 hdown] at hy
      cases hy
      have := hthru q hlen hc
      simp_all

/-! ### Readings -/

/-- The walk through a point is that of its component. -/
theorem mem_walk_componentAt (s : T.Strand) : s.1 ∈ T.walk (T.componentAt s) :=
  (T.exists_walk s).choose_spec

/-- A component passes no point twice. -/
theorem nodup_walk (k : Fin a ⊕ Fin c) : (T.walk k).Nodup := by
  obtain ⟨h₁, h₂, -⟩ := List.nodup_append.1 (T.exhausts.nodup_iff.2 T.nodup_points)
  rcases k with i | i
  · exact (List.nodup_flatten.1 h₁).1 _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
  · exact (List.nodup_flatten.1 h₂).1 _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)

/-- A **reading** of the components lists every arc as its walk and every circle from one of its
points. -/
structure IsReading (w : Fin a ⊕ Fin c → List (ℕ × ℕ)) : Prop where
  /-- An arc is read along its walk. -/
  arc : ∀ i, w (.inl i) = T.walk (.inl i)
  /-- A circle is read once round from some point. -/
  circle : ∀ i, (T.walk (.inr i)).IsRotated (w (.inr i))

/-- The walks are a reading. -/
theorem isReading_walk : T.IsReading T.walk := ⟨fun _ => rfl, fun _ => List.IsRotated.refl _⟩

/-- The place of a short strand in a reading. -/
noncomputable def piece (w : Fin a ⊕ Fin c → List (ℕ × ℕ)) (s : T.Strand) : (Fin a ⊕ Fin c) × ℕ :=
  (T.componentAt s, (w (T.componentAt s)).idxOf s.1)

/-- Whether a short strand runs downwards. -/
def turnAt (s : T.Strand) : Bool := !isUpAt u T.slices s.1

variable {T} {w : Fin a ⊕ Fin c → List (ℕ × ℕ)}

namespace IsReading

/-- A reading lists the points of the walk. -/
theorem mem_iff (hw : T.IsReading w) {k : Fin a ⊕ Fin c} {x : ℕ × ℕ} :
    x ∈ w k ↔ x ∈ T.walk k := by
  rcases k with i | i
  · rw [hw.arc]
  · exact ((hw.circle i).mem_iff).symm

/-- A reading lists no point twice. -/
theorem nodup (hw : T.IsReading w) (k : Fin a ⊕ Fin c) : (w k).Nodup := by
  rcases k with i | i
  · rw [hw.arc]
    exact T.nodup_walk _
  · exact (hw.circle i).nodup_iff.1 (T.nodup_walk _)

/-- Different short strands are different pieces. -/
theorem piece_injective (hw : T.IsReading w) : Function.Injective (T.piece w) := by
  intro s t h
  have h₁ : T.componentAt s = T.componentAt t := congrArg Prod.fst h
  have h₂ : (w (T.componentAt s)).idxOf s.1 = (w (T.componentAt t)).idxOf t.1 :=
    congrArg Prod.snd h
  rw [← h₁] at h₂
  exact Subtype.ext ((List.idxOf_inj (hw.mem_iff.2 (T.mem_walk_componentAt s))).1 h₂)

/-- The next point is the next piece of the same component, unless a circle is cut there. -/
theorem piece_next (hw : T.IsReading w) {s s' : T.Strand}
    (h : nextPoint u T.slices s.1 = some s'.1)
    (hlast : ∀ i, T.componentAt s = .inr i → (w (.inr i)).getLast? ≠ some s.1) :
    T.piece w s' = ((T.piece w s).1, (T.piece w s).2 + 1) := by
  have hs : s.1 ∈ w (T.componentAt s) := hw.mem_iff.2 (T.mem_walk_componentAt s)
  have hn := hw.nodup (T.componentAt s)
  have hlt := List.idxOf_lt_length_of_mem hs
  have hget := List.getElem_idxOf hlt
  suffices H : ∃ h' : (w (T.componentAt s)).idxOf s.1 + 1 < (w (T.componentAt s)).length,
      (w (T.componentAt s))[(w (T.componentAt s)).idxOf s.1 + 1] = s'.1 by
    obtain ⟨h', he⟩ := H
    have hc : T.componentAt s' = T.componentAt s :=
      T.componentAt_eq s' (hw.mem_iff.1 (he ▸ List.getElem_mem h'))
    refine Prod.ext hc ?_
    show (w (T.componentAt s')).idxOf s'.1 = (w (T.componentAt s)).idxOf s.1 + 1
    rw [hc]
    conv_lhs => rw [← he]
    exact List.Nodup.idxOf_getElem hn _ _
  rcases hk : T.componentAt s with i | i
  · simp only [hk] at hs hn hlt hget ⊢
    have hne : (w (.inl i)).idxOf s.1 + 1 < (w (.inl i)).length := by
      by_contra hge
      have hl : (w (.inl i)).getLast? = some s.1 := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
        exact ⟨by omega, by simp only [show (w (.inl i)).length - 1 =
          (w (.inl i)).idxOf s.1 by omega, hget]⟩
      obtain ⟨x, hx, hxs⟩ := List.mem_map.1 (T.arc_stops.mem_iff.1
        ((List.mem_ofFn' (fun i => (T.walk (.inl i)).getLast?) (some s.1)).2
          ⟨i, show (T.walk (.inl i)).getLast? = some s.1 from hw.arc i ▸ hl⟩))
      obtain rfl : x = s.1 := Option.some.inj hxs
      rw [nextPoint, if_pos (List.mem_filter.1 hx).2] at h
      simp at h
    have hch := (hw.arc i).symm ▸ T.arc_chain i
    have := hch.getElem _ hne
    rw [hget, h] at this
    exact ⟨hne, (Option.some.inj this).symm⟩
  · simp only [hk] at hs hn hlt hget ⊢
    have hne : (w (.inr i)).idxOf s.1 + 1 < (w (.inr i)).length := by
      by_contra hge
      refine hlast i hk ?_
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
      exact ⟨by omega, by simp only [show (w (.inr i)).length - 1 =
        (w (.inr i)).idxOf s.1 by omega, hget]⟩
    have h' := (T.circle_cycle i).2 s.1 (hw.mem_iff.1 hs)
    rw [h, List.formPerm_eq_of_isRotated (T.nodup_walk _) (hw.circle i)] at h'
    refine ⟨hne, ?_⟩
    rw [Option.some.inj h']
    conv_rhs => rw [← hget]
    rw [List.formPerm_apply_getElem _ hn _ hlt]
    simp only [Nat.mod_eq_of_lt hne]

/-- Where the tangle is entered the piece is the first of its arc. -/
theorem piece_of_isEntering (hw : T.IsReading w) {s : T.Strand}
    (h : isEntering u T.slices s.1 = true) : (T.piece w s).2 = 0 := by
  obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (T.arc_starts.mem_iff.2
    (List.mem_map_of_mem (List.mem_filter.2 ⟨s.2, h⟩)))
  dsimp only at hi
  have hc := T.componentAt_eq s (List.mem_of_mem_head? hi)
  show (w (T.componentAt s)).idxOf s.1 = 0
  rw [hc, hw.arc]
  have hne : T.walk (.inl i) ≠ [] := by
    intro h0
    rw [h0] at hi
    simp at hi
  obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil hne
  rw [hl] at hi ⊢
  simp only [List.head?_cons, Option.some.injEq] at hi
  rw [hi]
  exact List.idxOf_cons_self

/-- Where the tangle is left the piece is the last of its arc. -/
theorem piece_of_isLeaving (hw : T.IsReading w) {s : T.Strand}
    (h : isLeaving u T.slices s.1 = true) (t : T.Strand)
    (ht : (T.piece w t).1 = (T.piece w s).1) : (T.piece w t).2 ≤ (T.piece w s).2 := by
  obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 (T.arc_stops.mem_iff.2
    (List.mem_map_of_mem (List.mem_filter.2 ⟨s.2, h⟩)))
  dsimp only at hi
  have hc := T.componentAt_eq s (List.mem_of_mem_getLast? hi)
  have htc : T.componentAt t = .inl i := (show T.componentAt t = T.componentAt s from ht).trans hc
  show (w (T.componentAt t)).idxOf t.1 ≤ (w (T.componentAt s)).idxOf s.1
  rw [hc, htc, hw.arc]
  have hmem : t.1 ∈ T.walk (.inl i) := htc ▸ T.mem_walk_componentAt t
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hi
  obtain ⟨hlen, he⟩ := hi
  conv_rhs => rw [← he]
  rw [List.Nodup.idxOf_getElem (T.nodup_walk _) _ _]
  omega

end IsReading

variable (T)

/-- For every level the circles may be read from points so that no circle is cut in the level. -/
theorem exists_reading (j : Fin T.slices.length) :
    ∃ w, T.IsReading w ∧ ∀ i x, (w (.inr i)).getLast? = some x → ¬ T.StepsInto j x := by
  classical
  refine ⟨fun k => match k with
    | .inl i => T.walk (.inl i)
    | .inr i => if ∃ x, (T.walk (.inr i)).getLast? = some x ∧ T.StepsInto j x
        then (T.walk (.inr i)).rotate 1 else T.walk (.inr i),
    ⟨fun _ => rfl, fun i => ?_⟩, fun i x hx => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨1, rfl⟩
    · exact List.IsRotated.refl _
  · dsimp only at hx
    split_ifs at hx with hc
    · obtain ⟨x₀, hl, hstep⟩ := hc
      obtain ⟨hne, hcyc⟩ := T.circle_cycle i
      obtain ⟨h₀, l, hl'⟩ := List.exists_cons_of_ne_nil hne
      refine T.not_stepsInto_next j hstep ?_
      have hx₀ : x₀ ∈ T.walk (.inr i) := List.mem_of_mem_getLast? hl
      rw [hcyc x₀ hx₀]
      rw [hl'] at hl hx ⊢
      rw [List.rotate_cons_succ, List.rotate_zero, List.getLast?_concat] at hx
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl
      rw [← Option.some.inj hl, List.formPerm_apply_getLast, ← Option.some.inj hx]
    · exact fun h => hc ⟨x, hx, h⟩

variable {T}

/-- The strands through a level are joined pieces in a reading not cut in the level. -/
theorem joined_piece (hw : T.IsReading w) (j : Fin T.slices.length)
    (hcut : ∀ i x, (w (.inr i)).getLast? = some x → ¬ T.StepsInto j x) {m : ℕ}
    (hm : m < T.slices[j].shape.above.length) (hne : ¬ T.slices[j].shape.IsCupEnd m)
    {s s' : T.Strand} (hs : s.1 = ((j : ℕ), m))
    (hs' : s'.1 = ((j : ℕ) + 1, T.slices[j].shape.thru m)) :
    Joined (T.piece w) T.turnAt s s' := by
  have hdir := (T.level_dirs j).2.2.1 m hm hne
  have key : ∀ x y : T.Strand, nextPoint u T.slices x.1 = some y.1 → T.StepsInto j x.1 →
      (T.piece w y).1 = (T.piece w x).1 ∧ (T.piece w y).2 = (T.piece w x).2 + 1 := fun x y h hx =>
    Prod.ext_iff.1 (hw.piece_next h fun i _ hl => hcut i _ hl hx)
  have hturn : T.turnAt s' = T.turnAt s := by rw [turnAt, turnAt, hs, hs', hdir]
  cases h : isUpAt u T.slices ((j : ℕ), m)
  · obtain ⟨e₁, e₂⟩ := key s s' (by rw [hs, hs']; exact (T.nextPoint_thru j hm hne).2 h)
      ⟨s.2, Or.inr ⟨by rw [hs], by rw [hs]; exact h⟩⟩
    refine ⟨e₁, hturn, ?_, fun t _ => by omega⟩
    rw [show T.turnAt s = true by rw [turnAt, hs, h]; rfl, if_pos rfl]
    omega
  · obtain ⟨e₁, e₂⟩ := key s' s (by rw [hs, hs']; exact (T.nextPoint_thru j hm hne).1 h)
      ⟨s'.2, Or.inl ⟨by rw [hs'], by rw [hs']; exact hdir.trans h⟩⟩
    refine ⟨e₁.symm, hturn, ?_, fun t _ => by omega⟩
    rw [show T.turnAt s = false by rw [turnAt, hs, h]; rfl, if_neg (by simp)]
    omega

/-- An upward strand whose next piece runs downwards forms a cap with it. -/
theorem isCap_piece (hw : T.IsReading w) {s s' : T.Strand}
    (h : nextPoint u T.slices s.1 = some s'.1)
    (hlast : ∀ i, T.componentAt s = .inr i → (w (.inr i)).getLast? ≠ some s.1)
    (hs : isUpAt u T.slices s.1 = true) (hs' : isUpAt u T.slices s'.1 = false) :
    StrandChord.Diagram.IsCap (T.piece w) T.turnAt s s' := by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hw.piece_next h hlast)
  exact ⟨e₁, by omega, by simp [turnAt, hs], by simp [turnAt, hs'], fun t _ => by omega⟩

/-- A downward strand whose next piece runs upwards forms a cup with it. -/
theorem isCup_piece (hw : T.IsReading w) {s s' : T.Strand}
    (h : nextPoint u T.slices s.1 = some s'.1)
    (hlast : ∀ i, T.componentAt s = .inr i → (w (.inr i)).getLast? ≠ some s.1)
    (hs : isUpAt u T.slices s.1 = false) (hs' : isUpAt u T.slices s'.1 = true) :
    StrandChord.Diagram.IsCup (T.piece w) T.turnAt s' s := by
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hw.piece_next h hlast)
  exact ⟨e₁.symm, by omega, by simp [turnAt, hs'], by simp [turnAt, hs], fun t _ => by omega⟩

end StandardForms.AssociatorIndependence.TangleDiagram
