/-
The events of a drawn diagram, numbered along a link, form a contour.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.Contour
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.DrawnCurve
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.Numbering

/-!
# The contour of a drawn diagram

The events of a drawn diagram are the crossings and the vertices at which the diagram turns from up
to down or from down to up.  They are numbered along the link on which the diagram is placed.  In
the tilted plane the diagram is monotone between them.

## Main definitions

* `GlFoam.DrawnEvents`: the events of a drawn diagram, numbered along a link.
* `GlFoam.DrawnEvents.contour`: the curves of the diagram, cut at the events.

## Main results

* `GlFoam.HalfTimes.nonempty_drawnEvents`
-/

noncomputable section

namespace GlFoam

open Canon.BeadCalculus.Sweep Set
open scoped Manifold

variable {D : DrawnDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- The events of a drawn diagram, numbered along a link on which it is placed. -/
structure DrawnEvents (S : HalfTimes D L h) where
  /-- The number of events of a component. -/
  N : Fin n → ℕ
  N_pos i : 0 < N i
  /-- The parameter of an event. -/
  time : Ev N → ℝ
  /-- The parameter of the next event. -/
  next : Ev N → ℝ
  lt_next e : time e < next e
  next_eq e : ∃ z : ℤ, next e = time (succEv e) + z
  notMem_times e : ∀ u ∈ Ioo (time e) (next e), u ∉ S.times e.1
  /-- The half that starts at an event. -/
  half : Ev N → Fin D.numEdges × Bool
  comp_half e : S.comp (half e).1 = e.1
  time_eq e : ∃ z : ℤ, time e = S.start (half e) + z
  half_injective : Function.Injective half
  mem_range_half x : x ∈ range half ↔ D.IsEvent x

theorem HalfTimes.add_int_mem_times (S : HalfTimes D L h) (i : Fin n) (t : ℝ) (z : ℤ) :
    t + z ∈ S.times i ↔ t ∈ S.times i := by
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨w, hw⟩ => ⟨w - z, by push_cast; linarith⟩,
    fun ⟨w, hw⟩ => ⟨w + z, by push_cast; linarith⟩⟩

/-- **The events of a drawn diagram are numbered along the link.** -/
theorem HalfTimes.nonempty_drawnEvents (S : HalfTimes D L h) : Nonempty (DrawnEvents S) := by
  have hfin : ∀ i, (S.times i ∩ Ico 0 1).Finite := fun i =>
    (finite_range fun x => Int.fract (S.start x)).subset <| by
      rintro _ ⟨⟨x, -, -, z, rfl⟩, ht⟩
      exact ⟨x, (Int.fract_add_intCast (S.start x) z).symm.trans (Int.fract_eq_self.2 ht)⟩
  obtain ⟨N, time, next, hN, hlt, hnext, htime, hgap, hsurj, hinj⟩ :=
    exists_numbering S.times S.add_int_mem_times hfin S.times_nonempty
  choose half hev hcomp htime using htime
  refine ⟨⟨N, hN, time, next, hlt, hnext, hgap, half, hcomp, htime, fun e e' he => ?_, fun x =>
    ⟨?_, fun hx => ?_⟩⟩⟩
  · obtain ⟨z, hz⟩ := htime e
    obtain ⟨w, hw⟩ := htime e'
    refine hinj e e' ((hcomp e).symm.trans ((congrArg (fun x => S.comp x.1) he).trans (hcomp e')))
      ⟨z - w, ?_⟩
    rw [hz, hw, he]
    push_cast
    ring
  · rintro ⟨e, rfl⟩
    exact hev e
  · obtain ⟨e, he, z, hz⟩ := hsurj (S.comp x.1) (S.start x) ⟨x, hx, rfl, 0, by simp⟩
    obtain ⟨w, hw⟩ := htime e
    refine ⟨e, S.eq_of_mem_Ico (t := S.start x) (z := z + w) (z' := 0) ((hcomp e).trans he) ?_ ?_⟩
    · have := S.start_lt_stop (half e)
      push_cast
      exact ⟨by linarith, by linarith⟩
    · simpa using S.start_lt_stop x

/-- The component of the half after a half. -/
theorem HalfTimes.comp_nextHalf (S : HalfTimes D L h) (y : Fin D.numEdges × Bool) :
    S.comp (D.nextHalf y).1 = S.comp y.1 := by
  obtain ⟨e, b⟩ := y
  cases b
  exacts [rfl, S.comp_succEdge e]

namespace DrawnEvents

variable {S : HalfTimes D L h} (E : DrawnEvents S) {e e' : Ev E.N} {y : Fin D.numEdges × Bool}

/-- An edge runs along the segment of its event where it starts. -/
theorem exists_piece_start (e : Ev E.N) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η, ∃ u ∈ Icc (E.time e) (E.next e),
      drawnCurve L h e.1 u = drawnCurve L h e.1 (E.time e) + r • D.dir (E.half e).1 := by
  obtain ⟨z, hz⟩ := E.time_eq e
  have := S.exists_piece_start (E.lt_next e) hz
  rwa [E.comp_half] at this

/-- An edge runs along the segment before the next event where it ends. -/
theorem exists_piece_stop (hy : D.nextHalf y = E.half (succEv e)) :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η, ∃ u ∈ Icc (E.time e) (E.next e),
      drawnCurve L h e.1 u = drawnCurve L h e.1 (E.next e) + r • -D.dir y.1 := by
  obtain ⟨z, hz⟩ := E.next_eq e
  obtain ⟨w, hw⟩ := E.time_eq (succEv e)
  obtain ⟨v, hv⟩ := S.start_nextHalf y
  have := S.exists_piece_stop (x := y) (z := v + w + z) (E.lt_next e)
    (by rw [hz, hw, ← hy, hv]; push_cast; ring)
  rwa [← S.comp_nextHalf, hy, E.comp_half] at this

/-- The point of the next event. -/
theorem drawnCurve_next (e : Ev E.N) :
    drawnCurve L h e.1 (E.next e) = drawnCurve L h (succEv e).1 (E.time (succEv e)) := by
  obtain ⟨z, hz⟩ := E.next_eq e
  rw [hz, drawnCurve_add_int]
  rfl

/-- The point of an event. -/
theorem drawnCurve_time (e : Ev E.N) : drawnCurve L h e.1 (E.time e) = D.halfTail (E.half e) := by
  obtain ⟨z, hz⟩ := E.time_eq e
  have := S.drawnCurve_eq (x := E.half e) (t := E.time e) z
    ⟨hz.ge, by linarith [S.start_lt_stop (E.half e)]⟩
  rwa [E.comp_half, hz, add_sub_cancel_right, S.part_start, AffineMap.lineMap_apply_zero,
    ← hz] at this

theorem time_mem_times (e : Ev E.N) : E.time e ∈ S.times e.1 :=
  ⟨E.half e, (E.mem_range_half _).1 (mem_range_self e), E.comp_half e, E.time_eq e⟩

theorem next_mem_times (e : Ev E.N) : E.next e ∈ S.times e.1 := by
  obtain ⟨z, hz⟩ := E.next_eq e
  rw [hz, S.add_int_mem_times]
  exact E.time_mem_times (succEv e)

/-- Events have different parameters. -/
theorem eq_of_time_eq (he : e.1 = e'.1) {z : ℤ} (h : E.time e = E.time e' + z) : e = e' := by
  obtain ⟨v, hv⟩ := E.time_eq e
  obtain ⟨w, hw⟩ := E.time_eq e'
  refine E.half_injective (S.eq_of_mem_Ico (t := E.time e) (z := v) (z' := w + z)
    ((E.comp_half e).trans (he.trans (E.comp_half e').symm)) ?_ ?_)
  · exact ⟨hv.ge, by linarith [S.start_lt_stop (E.half e)]⟩
  · push_cast
    exact ⟨by linarith, by linarith [S.start_lt_stop (E.half e')]⟩

/-- An inner point of an edge lies on no other edge. -/
theorem eq_of_mem_Ioo {s t : ℝ} (hs : s ∈ Ioo (E.time e) (E.next e))
    (ht : t ∈ Icc (E.time e') (E.next e')) (he : e.1 = e'.1) {z : ℤ} (hst : s = t + z) :
    e = e' := by
  have h₁ : E.time e' + z ∉ Ioo (E.time e) (E.next e) := fun h => E.notMem_times e _ h
    ((S.add_int_mem_times _ _ _).2 (he ▸ E.time_mem_times e'))
  have h₂ : E.next e' + z ∉ Ioo (E.time e) (E.next e) := fun h => E.notMem_times e _ h
    ((S.add_int_mem_times _ _ _).2 (he ▸ E.next_mem_times e'))
  have h₃ : E.time e - z ∉ Ioo (E.time e') (E.next e') := fun h => E.notMem_times e' _ h
    ((S.add_int_mem_times _ _ z).1 (by rw [sub_add_cancel]; exact he ▸ E.time_mem_times e))
  refine E.eq_of_time_eq he (z := z) ?_
  have h₄ : E.time e' + z ≤ E.time e := not_lt.1 fun h => h₁ ⟨h, by linarith [ht.1, hs.2]⟩
  have h₅ : E.next e ≤ E.next e' + z := not_lt.1 fun h => h₂ ⟨by linarith [ht.2, hs.1], h⟩
  have h₆ : E.time e - z ≤ E.time e' :=
    not_lt.1 fun h => h₃ ⟨h, by linarith [E.lt_next e]⟩
  linarith

variable {ε : ℝ} (hε : D.IsTilt ε)
include hε

/-- The height is strictly monotone on an edge, in the direction of the segment of its event. -/
theorem strictMonoOn_start (e : Ev E.N) :
    StrictMonoOn (fun t => tilt ε (D.dir (E.half e).1) * tilt ε (drawnCurve L h e.1 t))
      (Icc (E.time e) (E.next e)) := by
  obtain ⟨η, hη, H⟩ := E.exists_piece_start e
  obtain ⟨u, hu, e₁⟩ := H η (right_mem_Icc.2 hη.le)
  refine S.strictMonoOn_of_piece hε (E.notMem_times e) (left_mem_Icc.2 (E.lt_next e).le) hu
    (lt_of_le_of_ne hu.1 fun h => ?_) hη e₁
  rw [← h, left_eq_add] at e₁
  exact smul_ne_zero hη.ne' (D.dir_ne_zero _) e₁

/-- The height is strictly monotone on an edge, in the direction of the segment before the next
event. -/
theorem strictMonoOn_stop (hy : D.nextHalf y = E.half (succEv e)) :
    StrictMonoOn (fun t => tilt ε (D.dir y.1) * tilt ε (drawnCurve L h e.1 t))
      (Icc (E.time e) (E.next e)) := by
  obtain ⟨η, hη, H⟩ := E.exists_piece_stop hy
  obtain ⟨u, hu, e₁⟩ := H η (right_mem_Icc.2 hη.le)
  refine S.strictMonoOn_of_piece hε (E.notMem_times e) hu (right_mem_Icc.2 (E.lt_next e).le)
    (lt_of_le_of_ne hu.2 fun h => ?_) hη (by rw [e₁]; module)
  rw [h, left_eq_add] at e₁
  exact smul_ne_zero hη.ne' (neg_ne_zero.2 (D.dir_ne_zero _)) e₁

/-- An edge keeps its direction. -/
theorem pointsDown_iff (hy : D.nextHalf y = E.half (succEv e)) :
    PointsDown (D.dir y.1) ↔ PointsDown (D.dir (E.half e).1) := by
  have h₁ := E.strictMonoOn_start hε e (left_mem_Icc.2 (E.lt_next e).le)
    (right_mem_Icc.2 (E.lt_next e).le) (E.lt_next e)
  have h₂ := E.strictMonoOn_stop hε hy (left_mem_Icc.2 (E.lt_next e).le)
    (right_mem_Icc.2 (E.lt_next e).le) (E.lt_next e)
  beta_reduce at h₁ h₂
  constructor <;> intro hd <;> by_contra hd'
  · nlinarith [(hε _).1 hd, (hε _).2 hd']
  · nlinarith [(hε _).1 hd, (hε _).2 hd']

open Classical in
/-- The curves of the diagram in the tilted plane, cut at the events. -/
def contour : Contour E.N where
  curve i t := ((drawnCurve L h i t).1, tilt ε (drawnCurve L h i t))
  continuous_curve i := (continuous_drawnCurve i).fst.prodMk
    ((continuous_tilt ε).comp (continuous_drawnCurve i))
  curve_add_int i t z := by rw [drawnCurve_add_int]
  time := E.time
  next := E.next
  lt_next := E.lt_next
  next_eq := E.next_eq
  up e := decide (¬ PointsDown (D.dir (E.half e).1))
  monotone e := by
    have := E.strictMonoOn_start hε e
    by_cases hd : PointsDown (D.dir (E.half e).1)
    · simp only [hd, not_true, decide_false, Bool.false_eq_true, if_false]
      exact fun a ha b hb hab => (mul_lt_mul_left_of_neg ((hε _).1 hd)).1 (this ha hb hab)
    · simp only [hd, not_false_eq_true, decide_true, if_true]
      exact fun a ha b hb hab => (mul_lt_mul_iff_right₀ ((hε _).2 hd)).1 (this ha hb hab)
  simple a b hab s hs u hu hsu := by
    have hsu : drawnCurve L h a.1 s = drawnCurve L h b.1 u := by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hsu
      refine Prod.ext h₁ ?_
      simp only [tilt_apply] at h₁ h₂
      rw [h₁] at h₂
      exact add_right_cancel h₂
    rcases S.drawnCurve_eq_drawnCurve hsu with ⟨he, z, hz⟩ | ⟨q, q', -, -, ⟨hq, z, hz⟩, -⟩
    · exact hab (E.eq_of_mem_Ioo hs hu he hz)
    · refine E.notMem_times a s hs ⟨(D.branch q, true), ?_, hq, z, hz⟩
      exact fun hp => D.isPlain_iff_branch.1 hp q rfl

/-- Events with one point in the tilted plane have one point in the plane. -/
theorem drawnCurve_eq_of_point_eq (h' : (E.contour hε).point e = (E.contour hε).point e') :
    drawnCurve L h e.1 (E.time e) = drawnCurve L h e'.1 (E.time e') := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
  change (drawnCurve L h e.1 (E.time e)).1 = (drawnCurve L h e'.1 (E.time e')).1 at h₁
  change tilt ε (drawnCurve L h e.1 (E.time e)) = tilt ε (drawnCurve L h e'.1 (E.time e')) at h₂
  rw [tilt_apply, tilt_apply, h₁] at h₂
  exact Prod.ext h₁ (add_right_cancel h₂)

/-- Two edges that leave a point to the same side of its height are ordered by their directions. -/
theorem left_of_pieces {a b : Ev E.N} {p v w : ℝ × ℝ}
    (ha : ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η, ∃ u ∈ Icc (E.time a) (E.next a),
      drawnCurve L h a.1 u = p + r • v)
    (hb : ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η, ∃ u ∈ Icc (E.time b) (E.next b),
      drawnCurve L h b.1 u = p + r • w)
    (hvw : 0 < tilt ε v * tilt ε w) (hcross : tilt ε v * planeCross v w < 0) :
    (E.contour hε).Left a b := by
  obtain ⟨η, hη, Ha⟩ := ha
  obtain ⟨η', hη', Hb⟩ := hb
  have hv : tilt ε v ≠ 0 := fun h => by simp [h] at hvw
  have hw : tilt ε w ≠ 0 := fun h => by simp [h] at hvw
  have hq : 0 < tilt ε v / tilt ε w := by
    rw [div_eq_mul_inv, ← mul_pos_iff_of_pos_right (mul_self_pos.2 hw)]
    field_simp
    exact hvw
  obtain ⟨δ, hδ, h₁, h₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ δ * (tilt ε v / tilt ε w) ≤ η' :=
    ⟨min η (η' / (tilt ε v / tilt ε w)), lt_min hη (div_pos hη' hq), min_le_left _ _,
      (le_div_iff₀ hq).1 (min_le_right _ _)⟩
  obtain ⟨s, hs, e₁⟩ := Ha δ ⟨hδ.le, h₁⟩
  obtain ⟨u, hu, e₂⟩ := Hb _ ⟨(mul_pos hδ hq).le, h₂⟩
  refine ⟨s, hs, u, hu, ?_, ?_⟩
  · change tilt ε (drawnCurve L h a.1 s) = tilt ε (drawnCurve L h b.1 u)
    rw [e₁, e₂, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc,
      div_mul_cancel₀ _ hw]
  · change (drawnCurve L h a.1 s).1 < (drawnCurve L h b.1 u).1
    have key : v.1 < tilt ε v / tilt ε w * w.1 := by
      have : tilt ε v * (v.1 * tilt ε w - tilt ε v * w.1) < 0 := by
        simp only [planeCross, tilt_apply] at hcross ⊢
        linarith
      rw [← sub_neg]
      refine neg_of_mul_neg_left (b := tilt ε v * tilt ε w) ?_ hvw.le
      have e : (v.1 - tilt ε v / tilt ε w * w.1) * (tilt ε v * tilt ε w) =
        tilt ε v * (v.1 * tilt ε w - tilt ε v / tilt ε w * tilt ε w * w.1) := by ring
      rwa [e, div_mul_cancel₀ _ hw]
    rw [e₁, e₂]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_assoc]
    linarith [mul_lt_mul_of_pos_left key hδ]

end DrawnEvents

end GlFoam

end
