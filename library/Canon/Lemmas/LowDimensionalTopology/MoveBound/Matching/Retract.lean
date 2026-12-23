/-
The points of a sheet.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Flags

/-!
# The points of a sheet

The points of a sheet are its interior points and its vertices, and a connected sheet of Euler
characteristic one is spherical.

## Main results

* `LowDimensionalTopology.Matching.Sheet.numCircles_points`: the number of points.
* `LowDimensionalTopology.Matching.Sheet.isSpherical_of_eulerChar`: a disc is spherical.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The point of the surface at a flag: an interior point or a vertex of the rim. -/
def pointOf (x : R.Flag S.pts) : {q // q ∈ S.pts} ⊕ Fin n :=
  match h : x.1.2.1 with
  | .inl q => .inl ⟨q, by simpa [h] using x.2.1⟩
  | .inr q => .inr q.1

/-- The point at a flag of an interior point. -/
theorem pointOf_inl {k : ZMod n} {q : Fin n × ℤ} {b : Bool}
    (h : Sum.inl q ∈ R.levelPts S.pts k ∧ R.Meets (.inl q) b) :
    S.pointOf ⟨(k, .inl q, b), h⟩ = .inl ⟨q, (R.inl_mem_levelPts S.pts k).1 h.1⟩ :=
  rfl

/-- The point at a flag of a vertex. -/
theorem pointOf_inr {k : ZMod n} {q : Fin n × ℤ} {b : Bool}
    (h : Sum.inr q ∈ R.levelPts S.pts k ∧ R.Meets (.inr q) b) :
    S.pointOf ⟨(k, .inr q, b), h⟩ = .inr q.1 :=
  rfl

/-- The point does not change with the polygon. -/
theorem pointOf_changePolygon (x : R.Flag S.pts) :
    S.pointOf (R.changePolygon S.pts x) = S.pointOf x := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  by_cases h : R.Meets p (!b)
  · have e : R.changePolygon S.pts ⟨(k, p, b), hx⟩ = ⟨(k, p, !b), hx.1, h⟩ :=
      Subtype.ext (by simp [Rim.changePolygon_val, h])
    rw [e]
    rcases p with q | q <;> rfl
  · rw [(R.changePolygon_eq_self_iff S.pts _).2 h]

/-- The point does not change with the side. -/
theorem pointOf_changeSide (x : R.Flag S.pts) :
    S.pointOf (R.changeSide S.pts x) = S.pointOf x := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  rcases p with q | q <;> cases b <;> rfl

variable [NeZero n]

/-- The flags at one point form one circle of the side and the polygon. -/
theorem circle_of_pointOf_eq {x y : R.Flag S.pts} (h : S.pointOf x = S.pointOf y) :
    circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) x y := by
  set C := circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) with hC
  have turn : ∀ {k p b} (h₁ : p ∈ R.levelPts S.pts k ∧ R.Meets p b)
      (h₂ : p ∈ R.levelPts S.pts k ∧ R.Meets p (!b)),
      C ⟨(k, p, b), h₁⟩ ⟨(k, p, !b), h₂⟩ := fun {k p b} h₁ h₂ => by
    have e : R.changePolygon S.pts ⟨(k, p, b), h₁⟩ = ⟨(k, p, !b), h₂⟩ :=
      Subtype.ext (by simp [Rim.changePolygon_val, h₂.2])
    exact e ▸ circleSetoid_right _ _ _
  have step : ∀ {k p} (h₁ : p ∈ R.levelPts S.pts k ∧ R.Meets p true)
      (h₂ : next p ∈ R.levelPts S.pts (k + 1) ∧ R.Meets (next p) false),
      C ⟨(k, p, true), h₁⟩ ⟨(k + 1, next p, false), h₂⟩ := fun {k p} h₁ h₂ => by
    have e : R.changeSide S.pts ⟨(k, p, true), h₁⟩ = ⟨(k + 1, next p, false), h₂⟩ :=
      Subtype.ext rfl
    exact e ▸ circleSetoid_left _ _ _
  have interior : ∀ (q : Fin n × ℤ) (hq : q ∈ S.pts) (x : R.Flag S.pts), x.1.2.1 = .inl q →
      C ⟨(0, .inl q, false), by simp [hq], R.meets_inl q _⟩ x := by
    intro q hq
    have hm : ∀ (k : ZMod n) (b : Bool), Sum.inl q ∈ R.levelPts S.pts k ∧ R.Meets (.inl q) b :=
      fun k b => ⟨by simp [hq], R.meets_inl q b⟩
    have hN : ∀ m : ℕ, C ⟨(0, .inl q, false), hm _ _⟩ ⟨((m : ZMod n), .inl q, false), hm _ _⟩ := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero]
        exact Setoid.refl' _ _
      | succ m ih =>
        simp only [Nat.cast_succ]
        exact Setoid.trans' _ (Setoid.trans' _ ih (turn (hm _ _) (hm _ _)))
          (step (hm _ true) (hm _ _))
    rintro ⟨⟨k, p, b⟩, hx⟩ (rfl : p = .inl q)
    have h0 : C ⟨(0, .inl q, false), hm _ _⟩ ⟨(k, .inl q, false), hm _ _⟩ := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod n) = k := ⟨k.val, ZMod.natCast_zmod_val k⟩
      exact hN m
    cases b
    · exact h0
    · exact Setoid.trans' _ h0 (turn (hm _ _) (hm _ _))
  have boundary : ∀ (s : Fin n) (x : R.Flag S.pts) (l : ℤ), x.1.2.1 = .inr (s, l) →
      C ⟨((R.lo s : ZMod n), R.startPt s, true), S.startPt_mem_iff.2 rfl,
        R.not_isEnd_of_isStart ⟨s, rfl⟩⟩ x := by
    intro s x l hxl
    obtain ⟨⟨k, p, b⟩, hx⟩ := x
    obtain rfl : p = .inr (s, l) := hxl
    obtain ⟨⟨hl, hl'⟩, rfl⟩ := (R.inr_mem_levelPts S.pts k).1 hx.1
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R.lo s + m := ⟨(l - R.lo s).toNat, by dsimp only at hl; omega⟩
    clear hl
    induction m generalizing b with
    | zero =>
      cases b
      · exact absurd hx.2 (by simp [Rim.Meets])
      · exact (show (⟨((R.lo s : ZMod n), R.startPt s, true), S.startPt_mem_iff.2 rfl,
          R.not_isEnd_of_isStart ⟨s, rfl⟩⟩ : R.Flag S.pts) = ⟨_, hx⟩ from
            Subtype.ext (by simp [Rim.startPt])) ▸ Setoid.refl' _ _
    | succ m ih =>
      have hlt : R.lo s + m < R.hi s := by dsimp only at hl'; push_cast at hl'; omega
      have h₁ : Sum.inr (s, R.lo s + (m : ℤ)) ∈ R.levelPts S.pts ((R.lo s + m : ℤ) : ZMod n) ∧
          R.Meets (.inr (s, R.lo s + (m : ℤ))) true :=
        ⟨by simpa using hlt.le, by simpa [Rim.Meets] using hlt.ne⟩
      have h₂ := (R.next_mem_iff S.pts _ _).2 h₁
      have e : (⟨(((R.lo s + m : ℤ) : ZMod n) + 1, next (.inr (s, R.lo s + (m : ℤ))), false), h₂⟩ :
          R.Flag S.pts) = ⟨(((R.lo s + (m + 1 : ℕ) : ℤ) : ZMod n), .inr (s, R.lo s + (m + 1 : ℕ)),
            false), hx.1, by simpa [Rim.Meets] using (show ((m : ℤ) + 1) ≠ 0 by omega)⟩ :=
        Subtype.ext (by simp [add_assoc])
      have h0 := Setoid.trans' _ (ih true hlt.le h₁) (e ▸ step h₁ h₂)
      cases b
      · exact h0
      · exact Setoid.trans' _ h0 (turn _ hx)
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  obtain ⟨⟨k', p', b'⟩, hy⟩ := y
  rcases p with q | ⟨s, l⟩ <;> rcases p' with q' | ⟨s', l'⟩
  · rw [pointOf_inl, pointOf_inl] at h
    obtain rfl : q = q' := congrArg Subtype.val (Sum.inl_injective h)
    have hq := (R.inl_mem_levelPts S.pts k).1 hx.1
    exact Setoid.trans' _ (Setoid.symm' _ (interior q hq ⟨_, hx⟩ rfl)) (interior q hq ⟨_, hy⟩ rfl)
  · exact absurd h (by rw [pointOf_inl, pointOf_inr]; simp)
  · exact absurd h (by rw [pointOf_inl, pointOf_inr]; simp)
  · rw [pointOf_inr, pointOf_inr] at h
    obtain rfl : s = s' := Sum.inr_injective h
    exact Setoid.trans' _ (Setoid.symm' _ (boundary s ⟨_, hx⟩ l rfl)) (boundary s ⟨_, hy⟩ l' rfl)

/-- **The number of points**: the weight and the vertices. -/
theorem numCircles_points :
    numCircles (R.changeSide S.pts) (R.changePolygon S.pts) = S.weight + n := by
  have hcard : Nat.card ({q // q ∈ S.pts} ⊕ Fin n) = S.weight + n := by
    simp [weight, Nat.card_eq_fintype_card]
  rw [← hcard]
  unfold numCircles
  have hle : circleSetoid (R.changeSide S.pts) (R.changePolygon S.pts) ≤ Setoid.ker S.pointOf :=
    circleSetoid_le (fun x => (S.pointOf_changeSide x).symm)
      fun x => (S.pointOf_changePolygon x).symm
  refine Nat.card_eq_of_bijective (Quotient.lift S.pointOf fun x y e => hle e) ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact fun e => Quotient.sound (S.circle_of_pointOf_eq e)
  · rintro (⟨q, hq⟩ | s)
    · exact ⟨Quotient.mk _ ⟨(0, .inl q, true), by simp [hq], R.meets_inl q _⟩, rfl⟩
    · exact ⟨Quotient.mk _ ⟨((R.lo s : ZMod n), R.startPt s, true), S.startPt_mem_iff.2 rfl,
        R.not_isEnd_of_isStart ⟨s, rfl⟩⟩, rfl⟩

/-- **A connected sheet of Euler characteristic one is spherical.** -/
theorem isSpherical_of_eulerChar (hc : S.IsConnected)
    (he : eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) = 1) :
    S.IsSpherical := by
  classical
  obtain ⟨x, -, hx⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  have hd := S.isBorderedSurface.isConnected_double hc hx
  have hcard : Nat.card (Quotient (flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts))
      S.doublePolygon)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩, ⟨Quotient.mk _ (x, false)⟩⟩
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    exact Quotient.sound (hd _ _)
  unfold IsSpherical NormalSurfaces.FlagMove.IsSpherical NormalSurfaces.FlagMove.defect
  rw [hcard, S.isBorderedSurface.eulerChar_double, he]
  norm_num

end Sheet

end LowDimensionalTopology.Matching
