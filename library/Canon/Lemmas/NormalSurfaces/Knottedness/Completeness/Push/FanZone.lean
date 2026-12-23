/-
The new points near the fanned vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanPattern

/-!
# The zones of a fan

The new points coming to the tail of a free dart at a fanned vertex make its zone, in which they
are numbered from the vertex. Arcs, edges and glued regions join zone points of one number only.

## Main definitions

* `PatternedComplex.IsFanEnds.zonePoint`: a point in the zone of a free dart.

## Main results

* `PatternedComplex.IsFanEnds.arc_zonePoint`, `gluePoint_zonePoint`: their neighbours.
* `PatternedComplex.IsFanEnds.fanPoint_flipPoint_of_mem`: those from a chosen end.
* `PatternedComplex.IsFanEnds.point_cases`: the other points are old ones of free edges.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds

open Equiv Function StateCircles

variable {C : PatternedComplex} {U : Finset (Fin C.size)} (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- At a fanned vertex the other ends are free. -/
theorem free_of_level {d : Fin C.size} (hn : fanLevel U Q.count d ≠ 0) (hd : d ∉ U) :
    ¬ IsFanLost U d := by
  rintro (hl | hl)
  · exact hd hl
  · refine hn (fanLevel_eq_zero Q fun u hu hdu => h.far _ hl u hu ?_)
    rw [C.flip_flip]
    exact hdu

/-- The zone point with a number below the level. -/
def zonePoint {d : Fin C.size} {i : ℕ} (hi : i < fanLevel U Q.count d) (hd : d ∉ U) :
    Point (h.fan Q).count :=
  ⟨d, ⟨i, by
    have := fanCount_of_free Q (h.free_of_level Q (by omega) hd)
    change i < fanCount U Q.count d
    omega⟩⟩

/-- Zone points are told apart by dart and number. -/
theorem zonePoint_congr {d e : Fin C.size} {i j : ℕ} {hi : i < fanLevel U Q.count d} {hd : d ∉ U}
    {hj : j < fanLevel U Q.count e} {he : e ∉ U} (hde : d = e) (hij : i = j) :
    h.zonePoint Q hi hd = h.zonePoint Q hj he :=
  Point.ext_val hde hij

/-- The level is the same round a corner of a cell. -/
theorem fanLevel_rot (d : Fin C.size) :
    fanLevel U Q.count (C.rot d) = fanLevel U Q.count d :=
  (h.fanLevel_congr Q (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm

/-- The level is the same round a corner of a cell, backwards. -/
theorem fanLevel_rot_inv (d : Fin C.size) :
    fanLevel U Q.count (C.rot⁻¹ d) = fanLevel U Q.count d := by
  rw [← h.fanLevel_rot Q (C.rot⁻¹ d), Perm.inv_def, Equiv.apply_symm_apply]

/-- The level is the same at both darts of an end. -/
theorem fanLevel_flip_glue {d : Fin C.size} (hk : C.kind d = .glued) :
    fanLevel U Q.count (C.flip (C.glue d)) = fanLevel U Q.count d :=
  (h.fanLevel_glue Q hk).2

/-- A corner of a cell meets the chosen ends once, backwards. -/
theorem rot_inv_notMem {d : Fin C.size} (hd : d ∈ U) : C.rot⁻¹ d ∉ U := fun e => by
  have := h.corner _ e
  rw [Perm.inv_def, Equiv.apply_symm_apply] at this
  exact this hd

omit h in
/-- The dart before, seen from its head. -/
theorem flip_prev (d : Fin C.size) : C.flip (C.next⁻¹ d) = C.rot⁻¹ d := by
  rw [eq_comm, Perm.inv_eq_iff_eq, ← C.next_apply, next_flip_prev]

/-- The zones of the two darts of an end are seen from each other through the glued regions. -/
theorem gluePoint_zonePoint {d : Fin C.size} {i : ℕ} (hi : i < fanLevel U Q.count d) (hd : d ∉ U)
    (hk : C.kind d = .glued) :
    (h.fan Q).gluePoint (h.zonePoint Q hi hd) = (h.fan Q).flipPoint
      (h.zonePoint Q (d := C.flip (C.glue d)) (i := i) (by rw [h.fanLevel_flip_glue Q hk]; exact hi)
        fun e => hd ((h.glue_mem d hk).1 e)) := by
  refine Point.ext_val ?_ ?_
  · simp [zonePoint, C.flip_flip]
  · rw [Pattern.val_gluePoint _ (p := h.zonePoint Q hi hd) hk, Pattern.val_flipPoint]
    simp [zonePoint, (h.fan Q).count_flip, (h.fan Q).count_glue]

/-- An arc round a free corner joins the zones of its two sides. -/
theorem arc_zonePoint {d : Fin C.size} {i : ℕ} (hi : i < fanLevel U Q.count d) (hd : d ∉ U)
    (hd' : C.rot⁻¹ d ∉ U) :
    (h.fan Q).arc (h.zonePoint Q hi hd) = (h.fan Q).flipPoint
      (h.zonePoint Q (d := C.rot⁻¹ d) (i := i) (by rwa [h.fanLevel_rot_inv Q]) hd') := by
  have hc : C.flip (C.next⁻¹ d) ∉ U := by rwa [flip_prev]
  refine (h.fan_arc_of_isCornerPoint Q (Or.inl ⟨hi, hc⟩)).trans ?_
  obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q (q := h.zonePoint Q hi hd) hi hc
  refine Point.ext_val ?_ ?_
  · rw [e₁, Pattern.fst_flipPoint]
    show C.next⁻¹ d = C.flip (C.rot⁻¹ d)
    rw [← flip_prev, C.flip_flip]
  · rw [e₂, Pattern.val_flipPoint]
    show fanCount U Q.count (C.next⁻¹ d) - 1 - i = fanCount U Q.count (C.rot⁻¹ d) - 1 - i
    rw [← flip_prev, fanCount_flip]

/-- The points of a chosen end come to the zone after it, and their edges to the zone before. -/
theorem fanPoint_flipPoint_of_mem {p : Point Q.count} (hp : p.1 ∈ U) :
    h.fanPoint Q (Q.flipPoint p) = h.zonePoint Q (d := C.rot p.1) (i := Q.count p.1 - 1 - p.2.1)
        (by rw [h.fanLevel_rot Q, (h.fanLevel_mem Q hp).1]; have := p.2.2; omega)
        (h.corner _ hp) ∧
      (h.fan Q).flipPoint (h.fanPoint Q p) =
        h.zonePoint Q (d := C.rot⁻¹ p.1) (i := Q.count p.1 - 1 - p.2.1)
          (by rw [h.fanLevel_rot_inv Q, (h.fanLevel_mem Q hp).1]; have := p.2.2; omega)
          (h.rot_inv_notMem hp) := by
  have hf : C.flip (Q.flipPoint p).1 ∈ U := by simpa [C.flip_flip] using hp
  obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_flip_mem Q hf
  obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_mem Q hp
  refine ⟨Point.ext_val ?_ ?_, Point.ext_val ?_ ?_⟩
  · rw [e₁, Pattern.fst_flipPoint, next_apply, C.flip_flip]
    rfl
  · rw [e₂, Pattern.val_flipPoint]
    rfl
  · refine (Pattern.fst_flipPoint _ _).trans ?_
    rw [f₁]
    exact flip_prev _
  · refine (Pattern.val_flipPoint _ _).trans ?_
    show fanCount U Q.count (h.fanPoint Q p).1 - 1 - (h.fanPoint Q p).2.1 = _
    have := p.2.2
    have := (h.fanPoint Q p).2.2
    simp only [zonePoint]
    omega

/-- On free edges old points keep the other side. -/
theorem flipPoint_fanPoint_of_free {p : Point Q.count} (hp : ¬ IsFanLost U p.1) :
    (h.fan Q).flipPoint (h.fanPoint Q p) = h.fanPoint Q (Q.flipPoint p) := by
  obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_free Q hp
  have hp' : ¬ IsFanLost U (Q.flipPoint p).1 := by rwa [Pattern.fst_flipPoint, isFanLost_flip]
  obtain ⟨f₁, f₂, -⟩ := h.fanPoint_of_free Q hp'
  refine Point.ext_val ?_ ?_
  · refine (Pattern.fst_flipPoint _ _).trans ?_
    rw [f₁, Pattern.fst_flipPoint]
    exact congrArg C.flip e₁
  · have hv := Q.val_flipPoint p
    have hl : fanLevel U Q.count (h.fanPoint Q (Q.flipPoint p)).1 =
        fanLevel U Q.count (C.flip p.1) := by rw [f₁, Pattern.fst_flipPoint]
    have := fanCount_of_free Q hp
    have hF : fanCount U Q.count (h.fanPoint Q p).1 = fanCount U Q.count p.1 := congrArg _ e₁
    have hL : fanLevel U Q.count (h.fanPoint Q p).1 = fanLevel U Q.count p.1 := congrArg _ e₁
    refine (Pattern.val_flipPoint _ _).trans ?_
    show fanCount U Q.count (h.fanPoint Q p).1 - 1 - (h.fanPoint Q p).2.1 = _
    have := p.2.2
    omega

/-- A new point is in a zone, or across an edge from one, or an old point of a free edge. -/
theorem point_cases (q : Point (h.fan Q).count) :
    (∃ (d : Fin C.size) (i : ℕ) (hi : i < fanLevel U Q.count d) (hd : d ∉ U),
      q = h.zonePoint Q hi hd ∨ (h.fan Q).flipPoint q = h.zonePoint Q hi hd) ∨
    ∃ p, ¬ IsFanLost U p.1 ∧ h.fanPoint Q p = q := by
  have hfree := not_isFanLost_of_point Q (q : Point (fanCount U Q.count))
  have hc := fanCount_of_free Q hfree
  have hlt : q.2.1 < fanCount U Q.count q.1 := q.2.2
  by_cases hlow : q.2.1 < fanLevel U Q.count q.1
  · exact Or.inl ⟨q.1, q.2.1, hlow, fun e => hfree (Or.inl e), Or.inl (Point.ext_val rfl rfl)⟩
  by_cases hhigh : fanCount U Q.count q.1 ≤ q.2.1 + fanLevel U Q.count (C.flip q.1)
  · refine Or.inl ⟨C.flip q.1, fanCount U Q.count q.1 - 1 - q.2.1, by omega,
      fun e => hfree (Or.inr e), Or.inr (Point.ext_val (Pattern.fst_flipPoint _ _) ?_)⟩
    rw [Pattern.val_flipPoint]
    rfl
  · refine Or.inr ⟨⟨q.1, ⟨q.2.1 - fanLevel U Q.count q.1, by omega⟩⟩, hfree, ?_⟩
    obtain ⟨e₁, e₂, -⟩ := h.fanPoint_of_free Q
      (p := ⟨q.1, ⟨q.2.1 - fanLevel U Q.count q.1, by omega⟩⟩) hfree
    exact Point.ext_val e₁ (e₂.trans (by simp only [congrArg (fanLevel U Q.count) e₁]; omega))

end NormalSurfaces.Knottedness.PatternedComplex.IsFanEnds
