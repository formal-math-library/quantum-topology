/-
The sweep of a drawn diagram that is placed on the projection of a link.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.DrawnEvents

/-!
# The sweep of a drawn diagram

The events of a drawn diagram are the crossings and the vertices at which the diagram turns from up
to down or from down to up.  They are numbered along the link on which the diagram is placed, and
swept from the bottom.

## Main definitions

* `GlFoam.DrawnSweep`: the events of a drawn diagram, their picture and a word of slices.

## Main results

* `GlFoam.HalfTimes.nonempty_drawnSweep`
-/

namespace GlFoam

open Set Canon.BeadCalculus.Sweep Canon.SlicedTangle
open scoped Manifold

variable {D : DrawnDiagram} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A sweep of the diagram `D` on the link `L`: every event is the start of a half of a segment, a
crossing for a second half and an extremum of the height for a first half. -/
structure DrawnSweep (S : HalfTimes D L h) where
  /-- The number of events of a component. -/
  N : Fin n → ℕ
  N_pos i : 0 < N i
  /-- The parameter of an event. -/
  time : Ev N → ℝ
  /-- The parameter of the next event. -/
  next : Ev N → ℝ
  lt_next e : time e < next e
  next_eq e : ∃ z : ℤ, next e = time (succEv e) + z
  /-- The half that starts at an event. -/
  half : Ev N → Fin D.numEdges × Bool
  half_injective : Function.Injective half
  comp_half e : S.comp (half e).1 = e.1
  time_eq e : ∃ z : ℤ, time e = S.start (half e) + z
  notMem_Ioo e e' : e'.1 = e.1 → ∀ z : ℤ, time e' + z ∉ Ioo (time e) (next e)
  mem_range_half_true x : (x, true) ∈ range half ↔ ¬ D.IsPlain x
  mem_range_half_false x : (D.succEdge x, false) ∈ range half ↔
    ¬ (PointsDown (D.dir x) ↔ PointsDown (D.dir (D.succEdge x)))
  /-- The picture of the events. -/
  picture : Picture N (Fin D.numCrossings)
  /-- The word of slices. -/
  word : List (Slice (Fin n) (NoCoupon (Fin n)))
  steps : Steps picture word [] Finset.univ Finset.univ
  kind_eq e c o : picture.kind e = some (c, o) ↔
    half e = (if o then D.overEdge c else D.underEdge c, true)
  up_eq e : picture.up e = true ↔ ¬ PointsDown (D.dir (half e).1)
  leftOver_eq c : picture.leftOver c = true ↔ (D.IsPositive c ↔
    (PointsDown (D.dir (D.overEdge c)) ↔ PointsDown (D.dir (D.underEdge c))))
  turn_eq e x : half e = (D.succEdge x, false) →
    picture.turn e = passage (D.dir x) (D.dir (D.succEdge x))

namespace DrawnEvents

variable {S : HalfTimes D L h} (E : DrawnEvents S) {e : Ev E.N}

open Classical in
/-- The picture of the events of a drawn diagram. -/
noncomputable def picture : Picture E.N (Fin D.numCrossings) where
  up e := decide (¬ PointsDown (D.dir (E.half e).1))
  kind e := if h : ∃ q, E.half e = (D.branch q, true) then some h.choose else none
  leftOver c := decide (D.IsPositive c ↔
    (PointsDown (D.dir (D.overEdge c)) ↔ PointsDown (D.dir (D.underEdge c))))
  turn e := if h : ∃ x, E.half e = (D.succEdge x, false)
    then passage (D.dir h.choose) (D.dir (D.succEdge h.choose)) else 0

theorem up_picture : E.picture.up e = true ↔ ¬ PointsDown (D.dir (E.half e).1) := by
  simp [picture]

theorem leftOver_picture {c : Fin D.numCrossings} : E.picture.leftOver c = true ↔ (D.IsPositive c ↔
    (PointsDown (D.dir (D.overEdge c)) ↔ PointsDown (D.dir (D.underEdge c)))) := by
  simp [picture]

theorem kind_picture {q : Fin D.numCrossings × Bool} :
    E.picture.kind e = some q ↔ E.half e = (D.branch q, true) := by
  simp only [picture]
  split_ifs with h
  · rw [Option.some_inj]
    refine ⟨fun hq => hq ▸ h.choose_spec, fun hq => D.branch_injective ?_⟩
    exact congrArg Prod.fst (h.choose_spec.symm.trans hq)
  · exact iff_of_false nofun fun hq => h ⟨q, hq⟩

theorem turn_picture {x : Fin D.numEdges} (hx : E.half e = (D.succEdge x, false)) :
    E.picture.turn e = passage (D.dir x) (D.dir (D.succEdge x)) := by
  have h : ∃ x, E.half e = (D.succEdge x, false) := ⟨x, hx⟩
  have e₁ : h.choose = x :=
    D.succEdge.injective (congrArg Prod.fst (h.choose_spec.symm.trans hx))
  simp only [picture]
  rw [dif_pos h, e₁]

/-- At a crossing both branches go up after a change of directions; the one from the lower left to
the upper right is the upper one exactly if the picture says so. -/
theorem exists_upward {ε : ℝ} (hε : D.IsTilt ε) :
    ∃ v : Fin D.numCrossings × Bool → ℝ × ℝ, (∀ q, 0 < tilt ε (v q) ∧
      (PointsDown (D.dir (D.branch q)) ∧ v q = -D.dir (D.branch q) ∨
        ¬ PointsDown (D.dir (D.branch q)) ∧ v q = D.dir (D.branch q))) ∧
      ∀ c, 0 < planeCross (v (c, E.picture.leftOver c)) (v (c, !E.picture.leftOver c)) := by
  have key : ∀ q : Fin D.numCrossings × Bool, ∃ v : ℝ × ℝ, 0 < tilt ε v ∧
      (PointsDown (D.dir (D.branch q)) ∧ v = -D.dir (D.branch q) ∨
        ¬ PointsDown (D.dir (D.branch q)) ∧ v = D.dir (D.branch q)) := fun q => by
    by_cases hq : PointsDown (D.dir (D.branch q))
    · exact ⟨_, by rw [map_neg]; exact neg_pos.2 ((hε _).1 hq), .inl ⟨hq, rfl⟩⟩
    · exact ⟨_, (hε _).2 hq, .inr ⟨hq, rfl⟩⟩
  choose v hv using key
  refine ⟨v, hv, fun c => ?_⟩
  have h0 := D.det2_branch_ne_zero (q := (c, true)) (q' := (c, false)) rfl (by simp)
  have h₁ : (E.picture.leftOver c = true ↔ 0 < planeCross (v (c, true)) (v (c, false))) ∧
      planeCross (v (c, true)) (v (c, false)) ≠ 0 := by
    have hl : E.picture.leftOver c = true ↔ (0 < det2 (D.dir (D.branch (c, true)))
        (D.dir (D.branch (c, false))) ↔ (PointsDown (D.dir (D.branch (c, true))) ↔
          PointsDown (D.dir (D.branch (c, false))))) := E.leftOver_picture
    rw [hl]
    generalize hd : det2 (D.dir (D.branch (c, true))) (D.dir (D.branch (c, false))) = d at h0 ⊢
    have hneg : 0 < -d ↔ ¬ 0 < d := by
      rw [neg_pos, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h h0⟩
    rcases (hv (c, true)).2 with ⟨p₁, e₁⟩ | ⟨p₁, e₁⟩ <;>
      rcases (hv (c, false)).2 with ⟨p₂, e₂⟩ | ⟨p₂, e₂⟩
    · have e : planeCross (v (c, true)) (v (c, false)) = d := by
        rw [e₁, e₂, ← hd]
        simp [planeCross, det2]
      simpa [p₁, p₂, e] using h0
    · have e : planeCross (v (c, true)) (v (c, false)) = -d := by
        rw [e₁, e₂, ← hd]
        simp only [planeCross, det2, Prod.fst_neg, Prod.snd_neg]
        ring
      simpa [p₁, p₂, e, ← hneg] using h0
    · have e : planeCross (v (c, true)) (v (c, false)) = -d := by
        rw [e₁, e₂, ← hd]
        simp only [planeCross, det2, Prod.fst_neg, Prod.snd_neg]
        ring
      simpa [p₁, p₂, e, ← hneg] using h0
    · have e : planeCross (v (c, true)) (v (c, false)) = d := by
        rw [e₁, e₂, ← hd]
        rfl
      simpa [p₁, p₂, e] using h0
  obtain ⟨h₁, h₂⟩ := h₁
  have h₃ : planeCross (v (c, false)) (v (c, true)) = -planeCross (v (c, true)) (v (c, false)) := by
    simp only [planeCross]
    ring
  cases hl : E.picture.leftOver c
  · rw [hl] at h₁
    rw [Bool.not_false, h₃]
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 fun h => Bool.false_ne_true (h₁.2 h)) h₂)
  · exact h₁.1 hl

/-- At an event that is no crossing the diagram turns from up to down or from down to up. -/
theorem exists_turn {ε : ℝ} (hε : D.IsTilt ε) (he : E.picture.kind (succEv e) = none) :
    E.picture.up (succEv e) = (!E.picture.up e) ∧
      ((E.contour hε).Left e (succEv e) ∧
          E.picture.turn (succEv e) = (if E.picture.up (succEv e) then 1 else -1) ∨
        (E.contour hε).Left (succEv e) e ∧ E.picture.turn (succEv e) = 0) := by
  obtain ⟨x, hx, hturn⟩ : ∃ x, E.half (succEv e) = (D.succEdge x, false) ∧
      ¬ (PointsDown (D.dir x) ↔ PointsDown (D.dir (D.succEdge x))) := by
    have h₁ := (E.mem_range_half _).1 (mem_range_self (succEv e))
    obtain ⟨f, b, hb⟩ : ∃ f b, E.half (succEv e) = (f, b) := ⟨_, _, rfl⟩
    rw [hb] at h₁
    cases b
    · obtain ⟨x, rfl, hx⟩ := h₁
      exact ⟨x, hb, hx⟩
    · refine absurd (D.isPlain_iff_branch.2 fun q hq => ?_) h₁
      subst hq
      exact Option.some_ne_none q ((E.kind_picture.2 hb).symm.trans he)
  have hy : D.nextHalf (x, true) = E.half (succEv e) := hx.symm
  have hd := E.pointsDown_iff hε hy
  have hstop := E.exists_piece_stop hy
  have hstart := E.exists_piece_start (succEv e)
  rw [E.drawnCurve_next] at hstop
  rw [hx] at hstart
  have hup : E.picture.up (succEv e) = true ↔ ¬ PointsDown (D.dir (D.succEdge x)) := by
    rw [E.up_picture, hx]
  have hup' : E.picture.up e = true ↔ ¬ PointsDown (D.dir x) := by
    rw [E.up_picture, ← hd]
  have hx' := hε x
  have hf := hε (D.succEdge x)
  have hne : ∀ μ < (0 : ℝ), D.dir (D.succEdge x) ≠ μ • D.dir x := fun μ hμ =>
    D.dir_succEdge_ne_smul x hμ
  rw [E.turn_picture hx]
  generalize D.dir (D.succEdge x) = v at *
  generalize D.dir x = u at *
  have hneg : planeCross (-u) v = -planeCross u v ∧ planeCross v (-u) = planeCross u v := by
    simp only [planeCross, Prod.fst_neg, Prod.snd_neg]
    exact ⟨by ring, by ring⟩
  have hl : tilt ε u * tilt ε v < 0 → tilt ε u * planeCross u v < 0 →
      (E.contour hε).Left e (succEv e) := fun h₁ h₂ =>
    E.left_of_pieces hε hstop hstart (by rw [map_neg]; linarith) (by
      rw [map_neg, hneg.1]
      linarith)
  have hr : tilt ε u * tilt ε v < 0 → tilt ε v * planeCross u v < 0 →
      (E.contour hε).Left (succEv e) e := fun h₁ h₂ =>
    E.left_of_pieces hε hstart hstop (by rw [map_neg]; linarith) (by rwa [hneg.2])
  by_cases hu : PointsDown u
  · have hv : ¬ PointsDown v := fun hv => hturn (iff_of_true hu hv)
    have h₁ := hx'.1 hu
    have h₂ := hf.2 hv
    have h₃ := mul_neg_of_neg_of_pos h₁ h₂
    rw [hup.2 hv, show E.picture.up e = false from Bool.eq_false_iff.2 fun h => hup'.1 h hu]
    refine ⟨rfl, (planeCross_ne_zero h₃ hne).lt_or_gt.symm.imp (fun h => ?_) fun h => ?_⟩
    · exact ⟨hl h₃ (mul_neg_of_neg_of_pos h₁ h), by simp [passage, hu, hv, h]⟩
    · exact ⟨hr h₃ (mul_neg_of_pos_of_neg h₂ h), by simp [passage, hu, h.le]⟩
  · have hv : PointsDown v := by_contra fun hv => hturn (iff_of_false hu hv)
    have h₁ := hx'.2 hu
    have h₂ := hf.1 hv
    have h₃ := mul_neg_of_pos_of_neg h₁ h₂
    rw [hup'.2 hu,
      show E.picture.up (succEv e) = false from Bool.eq_false_iff.2 fun h => hup.1 h hv]
    refine ⟨rfl, (planeCross_ne_zero h₃ hne).lt_or_gt.imp (fun h => ?_) fun h => ?_⟩
    · exact ⟨hl h₃ (mul_neg_of_pos_of_neg h₁ h), by simp [passage, hu, hv, h]⟩
    · exact ⟨hr h₃ (mul_neg_of_neg_of_pos h₂ h), by simp [passage, hu, h.le]⟩

/-- The events of the picture are swept. -/
theorem exists_steps : ∃ w, Steps E.picture w [] Finset.univ Finset.univ := by
  obtain ⟨ε, hε⟩ := D.exists_isTilt
  have hev : ∀ c o, ∃ e, E.half e = (D.branch (c, o), true) := fun c o =>
    (E.mem_range_half _).2 fun hp => D.isPlain_iff_branch.1 hp (c, o) rfl
  choose ev hev using hev
  have hkind : ∀ e c o, E.half e = (D.branch (c, o), true) → e = ev c o := fun e c o h =>
    E.half_injective (h.trans (hev c o).symm)
  have hpt : ∀ c o, drawnCurve L h (ev c o).1 (E.time (ev c o)) = D.crossingPoint c := fun c o => by
    rw [E.drawnCurve_time, hev]
    exact D.cut_branch (c, o)
  have heq : ∀ e c o (z : ℤ), S.comp (D.branch (c, o)) = e.1 →
      E.time e = S.start (D.branch (c, o), true) + z → e = ev c o := fun e c o z hc hz => by
    obtain ⟨w, hw⟩ := E.time_eq (ev c o)
    rw [hev] at hw
    refine E.eq_of_time_eq (z := z - w) ?_ (by rw [hz, hw]; push_cast; ring)
    rw [← hc, ← E.comp_half, hev]
  obtain ⟨v, hv, hcross⟩ := E.exists_upward hε
  have hupper : ∀ c o a, E.picture.upper a = ev c o → ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η,
      ∃ u ∈ Icc (E.time a) (E.next a), drawnCurve L h a.1 u =
        D.crossingPoint c + r • -v (c, o) := fun c o a ha => by
    by_cases hu : E.picture.up a = true
    · replace ha : succEv a = ev c o := by simpa [Picture.upper, hu] using ha
      have hy : D.nextHalf (D.branch (c, o), false) = E.half (succEv a) := by rw [ha, hev]; rfl
      have h₁ := E.pointsDown_iff hε hy
      have h₂ := ((hv (c, o)).2.resolve_left fun h => E.up_picture.1 hu (h₁.1 h.1)).2
      have h₃ := E.exists_piece_stop hy
      rwa [E.drawnCurve_next, ha, hpt, ← h₂] at h₃
    · replace ha : a = ev c o := by simpa [Picture.upper, hu] using ha
      have h₁ : PointsDown (D.dir (D.branch (c, o))) := by
        have := not_not.1 (E.up_picture.not.1 hu)
        rwa [ha, hev] at this
      have h₂ := ((hv (c, o)).2.resolve_right fun h => h.1 h₁).2
      have h₃ := E.exists_piece_start a
      rwa [ha, hpt, hev, ← neg_neg (D.dir _), ← h₂, ← ha] at h₃
  have hlower : ∀ c o a, E.picture.lower a = ev c o → ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Icc 0 η,
      ∃ u ∈ Icc (E.time a) (E.next a), drawnCurve L h a.1 u =
        D.crossingPoint c + r • v (c, o) := fun c o a ha => by
    by_cases hu : E.picture.up a = true
    · replace ha : a = ev c o := by simpa [Picture.lower, hu] using ha
      have h₁ : ¬ PointsDown (D.dir (D.branch (c, o))) := by
        have := E.up_picture.1 hu
        rwa [ha, hev] at this
      have h₂ := ((hv (c, o)).2.resolve_left fun h => h₁ h.1).2
      have h₃ := E.exists_piece_start a
      rwa [ha, hpt, hev, ← h₂, ← ha] at h₃
    · replace ha : succEv a = ev c o := by simpa [Picture.lower, hu] using ha
      have hy : D.nextHalf (D.branch (c, o), false) = E.half (succEv a) := by rw [ha, hev]; rfl
      have h₁ := E.pointsDown_iff hε hy
      have h₂ := ((hv (c, o)).2.resolve_right fun h =>
        h.1 (h₁.2 (not_not.1 (E.up_picture.not.1 hu)))).2
      have h₃ := E.exists_piece_stop hy
      rwa [E.drawnCurve_next, ha, hpt, ← h₂] at h₃
  refine (E.contour hε).exists_steps (P := E.picture) rfl
    (l := fun c => ev c (E.picture.leftOver c)) (r := fun c => ev c (!E.picture.leftOver c))
    (fun c hc => ?_) (fun c => E.kind_picture.2 (hev _ _)) (fun c => E.kind_picture.2 (hev _ _))
    (fun c => ?_) (fun e e' hne hp => ?_) (fun e c o ho => ?_)
    (fun e he => ?_) (fun c a b ha hb => ?_) (fun c a b ha hb => ?_) (fun e he => ?_)
  · have := D.branch_injective (congrArg Prod.fst ((hev _ _).symm.trans ((congrArg E.half hc).trans
      (hev _ _))))
    simp at this
  · exact congrArg (fun p : ℝ × ℝ => (p.1, tilt ε p)) ((hpt c _).trans (hpt c _).symm)
  · rcases S.drawnCurve_eq_drawnCurve (E.drawnCurve_eq_of_point_eq hε hp) with
      ⟨he, z, hz⟩ | ⟨⟨c, o⟩, ⟨c', o'⟩, hc, ho, ⟨h₁, z, hz⟩, h₂, w, hw⟩
    · exact absurd (E.eq_of_time_eq he hz) hne
    · obtain rfl : c = c' := hc
      refine ⟨c, ?_⟩
      obtain rfl : o' = !o := Bool.eq_not_of_ne (Ne.symm ho)
      rw [heq e c o z h₁ hz, heq e' c _ w h₂ hw]
      rcases Bool.eq_or_eq_not o (E.picture.leftOver c) with h' | h'
      · exact .inl (by rw [h']; exact ⟨rfl, rfl⟩)
      · exact .inr (by rw [h', Bool.not_not]; exact ⟨rfl, rfl⟩)
  · have := hkind e _ _ (E.kind_picture.1 ho)
    rcases Bool.eq_or_eq_not o (E.picture.leftOver c) with rfl | rfl
    exacts [.inl this, .inr this]
  · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 he
    have hq := E.kind_picture.1 hq
    have := E.pointsDown_iff hε (e := e) (y := (D.branch q, false)) hq.symm
    refine Bool.eq_iff_iff.2 (E.up_picture.trans (Iff.trans (not_congr ?_) E.up_picture.symm))
    rw [hq]
    exact this
  · refine E.left_of_pieces hε (hupper c _ a ha) (hupper c _ b hb) ?_ ?_
    · have := mul_pos (hv (c, E.picture.leftOver c)).1 (hv (c, !E.picture.leftOver c)).1
      simpa using this
    · have := mul_pos (hv (c, E.picture.leftOver c)).1 (hcross c)
      simp only [planeCross, map_neg, Prod.fst_neg, Prod.snd_neg] at this ⊢
      linarith
  · refine E.left_of_pieces hε (hlower c _ b hb) (hlower c _ a ha) (mul_pos (hv _).1 (hv _).1) ?_
    have := mul_pos (hv (c, !E.picture.leftOver c)).1 (hcross c)
    simp only [planeCross] at this ⊢
    linarith
  · exact E.exists_turn hε he

end DrawnEvents

/-- **A drawn diagram is swept from the bottom.** -/
theorem HalfTimes.nonempty_drawnSweep (S : HalfTimes D L h) : Nonempty (DrawnSweep S) := by
  obtain ⟨E⟩ := S.nonempty_drawnEvents
  obtain ⟨w, hw⟩ := E.exists_steps
  refine ⟨⟨E.N, E.N_pos, E.time, E.next, E.lt_next, E.next_eq, E.half, E.half_injective,
    E.comp_half, E.time_eq, fun e e' he z hz => E.notMem_times e _ hz
      ((S.add_int_mem_times _ _ _).2 (he ▸ E.time_mem_times e')), fun x => E.mem_range_half _,
    fun x => (E.mem_range_half _).trans ?_, E.picture, w, hw, fun e c o => E.kind_picture,
    fun e => E.up_picture, fun c => E.leftOver_picture,
    fun e x => E.turn_picture⟩⟩
  exact ⟨fun ⟨y, hy, h'⟩ => D.succEdge.injective hy ▸ h', fun h' => ⟨x, rfl, h'⟩⟩

end GlFoam
