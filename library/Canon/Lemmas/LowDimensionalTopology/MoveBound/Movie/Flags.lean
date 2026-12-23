/-
The surface of a movie, cut into quadrilaterals.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.FirstReturn
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered

/-!
# The surface of a movie

A flag of a movie is a corner of a saddle, read before it or after it.  The other end is along the
chord, the other side is the other time, and the other polygon is the saddle next to it in the life
of the chord; where the chord is born or dies the flag lies in the boundary.  So the saddles are
quadrilaterals of a surface with boundary.

## Main definitions

* `LowDimensionalTopology.Movie.nextChange`: the next change of a point.
* `LowDimensionalTopology.Movie.Flag`, `Movie.changeEnd`, `Movie.changeSide`, `Movie.changePolygon`.

## Main results

* `LowDimensionalTopology.Movie.isBorderedSurface`.
-/

open Finset Function Equiv
open LowDimensionalTopology.Matching (returnPerm)

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} [NeZero T] (m : Movie M T)

omit [NeZero T] in
/-- Going on some pages. -/
theorem iterate_addRight (t : ZMod T) (j : ℕ) :
    (Equiv.addRight (1 : ZMod T))^[j] t = t + j := by
  induction j with
  | zero => simp
  | succ j ih => simp [iterate_succ_apply', add_assoc]

/-- The next change of a point. -/
def nextChange (p : Fin M) : Perm {t // p ∈ m.changedAt t} :=
  returnPerm (Equiv.addRight 1) fun t => p ∈ m.changedAt t

variable {m}

/-- The next change is the first one. -/
theorem exists_nextChange {p : Fin M} (t : {t // p ∈ m.changedAt t}) :
    ∃ k : ℕ, 0 < k ∧ (m.nextChange p t : ZMod T) = t + k ∧
      ∀ j, 0 < j → j < k → p ∉ m.changedAt (t + j) := by
  obtain ⟨k, hk, hval, hlt⟩ := Matching.exists_returnTo (Equiv.addRight 1)
    (fun t => p ∈ m.changedAt t) t
  refine ⟨k, hk, by rw [nextChange, Matching.returnPerm_apply, hval, iterate_addRight],
    fun j hj hjk => ?_⟩
  simpa [iterate_addRight] using hlt j hj hjk

/-- The next change, seen at a first time. -/
theorem nextChange_eq {p : Fin M} (t : {t // p ∈ m.changedAt t}) {k : ℕ} (hk : 0 < k)
    (h : p ∈ m.changedAt (t + k)) (hlt : ∀ j, 0 < j → j < k → p ∉ m.changedAt (t + j)) :
    (m.nextChange p t : ZMod T) = t + k := by
  rw [nextChange, Matching.returnPerm_eq _ _ t hk (by simpa [iterate_addRight] using h)
    fun j hj hjk => by
    simpa [iterate_addRight] using hlt j hj hjk, iterate_addRight]

omit [NeZero T] in
/-- A chord lasts up to the next change of one of its ends. -/
theorem mate_add_eq {p : Fin M} {t : ZMod T} {k : ℕ}
    (hlt : ∀ j, 0 < j → j < k → p ∉ m.changedAt (t + j)) {j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    m.mate (t + j) p = m.mate (t + 1) p := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simp
    · rw [← ih hj' (by omega), Nat.cast_succ, ← add_assoc]
      have := hlt j hj' (by omega)
      rw [changedAt, mem_changed, not_not] at this
      exact this.symm

/-- The partner at the next change is the partner after this one. -/
theorem mate_nextChange {p : Fin M} (t : {t // p ∈ m.changedAt t}) :
    m.mate (m.nextChange p t) p = m.mate (t + 1) p := by
  obtain ⟨k, hk, e, hlt⟩ := exists_nextChange t
  rw [e, mate_add_eq hlt hk le_rfl]

/-- The next change of a partner is the same. -/
theorem nextChange_partner {p : Fin M} (t : {t // p ∈ m.changedAt t}) :
    ∃ hq : m.mate (t + 1) p ∈ m.changedAt t,
      (m.nextChange (m.mate (t + 1) p) ⟨t, hq⟩ : ZMod T) = m.nextChange p t := by
  have hq := (apply_mem_changedAt t.2).2
  obtain ⟨k, hk, e, hlt⟩ := exists_nextChange t
  refine ⟨hq, ?_⟩
  rw [e]
  have hk' : p ∈ m.changedAt (t + k) := by
    rw [← e]
    exact (m.nextChange p t).2
  have h1 : m.mate (t + 1) p ∈ m.changedAt (t + k) := by
    have := (apply_mem_changedAt hk').1
    rwa [mate_add_eq hlt hk le_rfl] at this
  refine nextChange_eq ⟨(t : ZMod T), hq⟩ hk h1 fun j hj hjk hc => hlt j hj hjk ?_
  have hc' : m.mate (t + 1) p ∈ m.changedAt (t + j) := hc
  have h2 := (apply_mem_changedAt hc').1
  rwa [← mate_add_eq hlt hj hjk.le, m.involutive] at h2

variable (m)

/-- A flag: a corner of a saddle, read before it or after it. -/
abbrev Flag : Type :=
  {x : ZMod T × Fin M × Bool // m.IsSaddleAt x.1 ∧ x.2.1 ∈ m.changedAt x.1}

/-- The page on which a flag is read. -/
def pageOf (x : ZMod T × Fin M × Bool) : ZMod T := bif x.2.2 then x.1 + 1 else x.1

/-- The change of the end: along the chord. -/
def changeEnd : Perm m.Flag :=
  Involutive.toPerm
    (fun x => ⟨(x.1.1, m.mate (pageOf x.1) x.1.2.1, x.1.2.2), x.2.1, by
      obtain ⟨⟨t, p, b⟩, ht, hp⟩ := x
      have := apply_mem_changedAt hp
      cases b
      · exact this.1
      · exact this.2⟩)
    fun x => Subtype.ext (by simp [pageOf, m.involutive _ _])

/-- The change of the side: the other time. -/
def changeSide : Perm m.Flag :=
  Involutive.toPerm (fun x => ⟨(x.1.1, x.1.2.1, !x.1.2.2), x.2⟩)
    fun x => Subtype.ext (by simp)

/-- The next saddle in the life of the chord of a flag, if no boundary is met before. -/
def stepPolygon : m.Flag → m.Flag
  | ⟨(t, p, true), h⟩ =>
    if hs : m.IsSaddleAt (m.nextChange p ⟨t, h.2⟩) then
      ⟨((m.nextChange p ⟨t, h.2⟩ : ZMod T), p, false), hs, (m.nextChange p ⟨t, h.2⟩).2⟩
    else ⟨(t, p, true), h⟩
  | ⟨(t, p, false), h⟩ =>
    if hs : m.IsSaddleAt ((m.nextChange p).symm ⟨t, h.2⟩) then
      ⟨(((m.nextChange p).symm ⟨t, h.2⟩ : ZMod T), p, true), hs,
        ((m.nextChange p).symm ⟨t, h.2⟩).2⟩
    else ⟨(t, p, false), h⟩

/-- Going to the next saddle and back. -/
theorem stepPolygon_involutive : Involutive m.stepPolygon := by
  rintro ⟨⟨t, p, _ | _⟩, h⟩
  · by_cases hs : m.IsSaddleAt ((m.nextChange p).symm ⟨t, h.2⟩)
    · have e : m.nextChange p ⟨(m.nextChange p).symm ⟨t, h.2⟩,
          ((m.nextChange p).symm ⟨t, h.2⟩).2⟩ = ⟨t, h.2⟩ := apply_symm_apply _ _
      simp [stepPolygon, hs, h.1]
    · simp [stepPolygon, hs]
  · by_cases hs : m.IsSaddleAt (m.nextChange p ⟨t, h.2⟩)
    · simp [stepPolygon, hs, h.1]
    · simp [stepPolygon, hs]

/-- The change of the polygon. -/
def changePolygon : Perm m.Flag :=
  Involutive.toPerm m.stepPolygon m.stepPolygon_involutive

variable {m}

omit [NeZero T] in
/-- The change of the end, evaluated. -/
theorem changeEnd_val (x : m.Flag) :
    (m.changeEnd x).1 = (x.1.1, m.mate (pageOf x.1) x.1.2.1, x.1.2.2) := rfl

omit [NeZero T] in
/-- The change of the side, evaluated. -/
theorem changeSide_val (x : m.Flag) : (m.changeSide x).1 = (x.1.1, x.1.2.1, !x.1.2.2) := rfl

/-- Changing the polygon twice does nothing. -/
@[simp]
theorem changePolygon_changePolygon (x : m.Flag) : m.changePolygon (m.changePolygon x) = x :=
  m.stepPolygon_involutive x

omit [NeZero T] in
/-- Changing the end twice does nothing. -/
@[simp]
theorem changeEnd_changeEnd (x : m.Flag) : m.changeEnd (m.changeEnd x) = x :=
  m.changeEnd.left_inv x

/-- The change of the polygon after a saddle. -/
theorem changePolygon_true {t : ZMod T} {p : Fin M} (h) :
    (m.changePolygon ⟨(t, p, true), h⟩).1 =
      if m.IsSaddleAt (m.nextChange p ⟨t, h.2⟩) then ((m.nextChange p ⟨t, h.2⟩ : ZMod T), p, false)
      else (t, p, true) := by
  simp only [changePolygon, Involutive.coe_toPerm, stepPolygon]
  split <;> rfl

/-- The change of the polygon before a saddle. -/
theorem changePolygon_false {t : ZMod T} {p : Fin M} (h) :
    (m.changePolygon ⟨(t, p, false), h⟩).1 =
      if m.IsSaddleAt ((m.nextChange p).symm ⟨t, h.2⟩) then
        (((m.nextChange p).symm ⟨t, h.2⟩ : ZMod T), p, true)
      else (t, p, false) := by
  simp only [changePolygon, Involutive.coe_toPerm, stepPolygon]
  split <;> rfl

/-- The change of the polygon stays at its point. -/
theorem changePolygon_point (x : m.Flag) : (m.changePolygon x).1.2.1 = x.1.2.1 := by
  obtain ⟨⟨t, p, _ | _⟩, h⟩ := x
  · rw [changePolygon_false]; split <;> rfl
  · rw [changePolygon_true]; split <;> rfl

/-- A flag in the boundary keeps its time; another takes the other one. -/
theorem changePolygon_bool (x : m.Flag) :
    m.changePolygon x = x ∨ (m.changePolygon x).1.2.2 = !x.1.2.2 := by
  obtain ⟨⟨t, p, _ | _⟩, h⟩ := x
  · by_cases hs : m.IsSaddleAt ((m.nextChange p).symm ⟨t, h.2⟩)
    · exact .inr (by rw [changePolygon_false, if_pos hs]; rfl)
    · exact .inl (Subtype.ext (by rw [changePolygon_false, if_neg hs]))
  · by_cases hs : m.IsSaddleAt (m.nextChange p ⟨t, h.2⟩)
    · exact .inr (by rw [changePolygon_true, if_pos hs]; rfl)
    · exact .inl (Subtype.ext (by rw [changePolygon_true, if_neg hs]))

/-- Changing the end and the polygon commute after a saddle. -/
theorem comm_true {t : ZMod T} {p : Fin M} (h) :
    m.changeEnd (m.changePolygon ⟨(t, p, true), h⟩) =
      m.changePolygon (m.changeEnd ⟨(t, p, true), h⟩) := by
  obtain ⟨hq, e⟩ := nextChange_partner (⟨t, h.2⟩ : {t // p ∈ m.changedAt t})
  have hm := mate_nextChange (⟨t, h.2⟩ : {t // p ∈ m.changedAt t})
  have hE : m.changeEnd ⟨(t, p, true), h⟩ = ⟨(t, m.mate (t + 1) p, true), h.1, hq⟩ := rfl
  rw [hE]
  refine Subtype.ext ?_
  rw [changeEnd_val, changePolygon_true, changePolygon_true]
  simp only [e]
  split <;> simp [pageOf, hm]

/-- **The saddles make a surface with boundary.** -/
theorem isBorderedSurface :
    NormalSurfaces.Knottedness.IsBorderedSurface m.changeEnd m.changeSide m.changePolygon where
  invol₀ x := m.changeEnd.left_inv x
  invol₁ x := m.changeSide.left_inv x
  invol₂ x := m.changePolygon.left_inv x
  ne₀ := by
    rintro ⟨⟨t, p, b⟩, h⟩ e
    have := congrArg (fun y : m.Flag => y.1.2.1) e
    simp only [changeEnd_val] at this
    cases b
    · exact (h.1.2 p h.2).1 this
    · exact (h.1.2 p h.2).2 this
  ne₁ x e := by simpa [changeSide_val] using congrArg (fun y : m.Flag => y.1.2.2) e
  comm := by
    rintro ⟨⟨t, p, _ | _⟩, h⟩
    · set x : m.Flag := ⟨(t, p, false), h⟩
      rcases changePolygon_bool x with e | e
      · rw [e]
        rcases changePolygon_bool (m.changeEnd x) with e' | e'
        · exact e'.symm
        · -- the polygon of the other end is not in the boundary, so neither is this one
          obtain ⟨y, hy⟩ : ∃ y, m.changePolygon (m.changeEnd x) = y := ⟨_, rfl⟩
          rw [hy] at e'
          obtain ⟨⟨s, q, b⟩, hs⟩ := y
          obtain rfl : b = true := by simpa [changeEnd_val, x] using e'
          have hback : m.changePolygon ⟨(s, q, true), hs⟩ = m.changeEnd x := by
            rw [← hy, changePolygon_changePolygon]
          have := comm_true hs
          rw [hback, changeEnd_changeEnd] at this
          have h2 : m.changeEnd ⟨(s, q, true), hs⟩ = m.changePolygon x :=
            m.changePolygon.injective (this.symm.trans (changePolygon_changePolygon x).symm)
          have := congrArg (fun z : m.Flag => z.1.2.2) h2
          simp [changeEnd_val, e, x] at this
      · obtain ⟨y, hy⟩ : ∃ y, m.changePolygon x = y := ⟨_, rfl⟩
        rw [hy] at e ⊢
        obtain ⟨⟨s, q, b⟩, hs⟩ := y
        obtain rfl : b = true := e
        have hback : m.changePolygon ⟨(s, q, true), hs⟩ = x := by
          rw [← hy, changePolygon_changePolygon]
        have := comm_true hs
        rw [hback] at this
        rw [this, changePolygon_changePolygon]
    · exact comm_true h
  ne₀₂ x e := by
    rcases changePolygon_bool x with g | g
    · rw [g] at e
      obtain ⟨⟨t, p, b⟩, h⟩ := x
      have := congrArg (fun y : m.Flag => y.1.2.1) e
      simp only [changeEnd_val] at this
      cases b
      · exact (h.1.2 p h.2).1 this
      · exact (h.1.2 p h.2).2 this
    · simpa [changeEnd_val, g] using congrArg (fun y : m.Flag => y.1.2.2) e

end LowDimensionalTopology.Movie
