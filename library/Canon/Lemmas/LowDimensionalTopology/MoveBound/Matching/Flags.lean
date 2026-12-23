/-
The flags of a surface given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Flags of surfaces given by chord systems

A flag is a point on a level with one of the two sides of the level on which it is met.  The chord
at the point gives the other end, the same point one level on gives the other side, and the other
side of the level gives the other polygon.  So the cells are the points, the chords, and the
cycles between two successive levels, and they form a surface with boundary that is orientable.

## Main definitions

* `LowDimensionalTopology.Matching.Rim.Flag`, `Rim.changeSide`, `Rim.changePolygon`, `Sheet.changeEnd`,
  `Sheet.flagAt`.
* `LowDimensionalTopology.Matching.Rim.sign`: the orientation.
* `LowDimensionalTopology.Matching.Sheet.IsSpherical`: all components of the double are spheres.

## Main results

* `LowDimensionalTopology.Matching.Sheet.isBorderedSurface`, `Sheet.sign_changeEnd`.
* `LowDimensionalTopology.Matching.Sheet.eulerChar_eq_one`: a connected spherical surface is a disc.
-/

namespace LowDimensionalTopology.Matching

open Equiv FlagSurface NormalSurfaces.Knottedness

variable {n : ℕ}

namespace Rim

variable (R : Rim n) (pts : Finset (Fin n × ℤ))

/-- A flag: a point on a level and a side of the level on which it is met. -/
abbrev Flag : Type :=
  {x : ZMod n × Point n × Bool // x.2.1 ∈ R.levelPts pts x.1 ∧ R.Meets x.2.1 x.2.2}

instance : DecidableEq (R.Flag pts) :=
  @Subtype.instDecidableEq _ _ inferInstance

instance [NeZero n] : Finite (R.Flag pts) := by
  refine Finite.of_injective
    (β := (Σ k : ZMod n, {p // p ∈ R.levelPts pts k}) × Bool)
    (fun x => (⟨x.1.1, x.1.2.1, x.2.1⟩, x.1.2.2)) ?_
  rintro ⟨⟨k, p, b⟩, _⟩ ⟨⟨k', p', b'⟩, _⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h⟩, rfl⟩ := h
  simpa using h

/-- The same point on the level on which it is met from the other side. -/
def stepFlag : ZMod n × Point n × Bool → ZMod n × Point n × Bool
  | (k, p, true) => (k + 1, next p, false)
  | (k, p, false) => (k - 1, next.symm p, true)

/-- The change of the side. -/
def changeSide : Perm (R.Flag pts) :=
  Function.Involutive.toPerm
    (fun x => ⟨stepFlag x.1, by
      obtain ⟨⟨k, p, b⟩, hx⟩ := x
      cases b
      · exact (R.prev_mem_iff pts k p).2 hx
      · exact (R.next_mem_iff pts k p).2 hx⟩)
    (by
      rintro ⟨⟨k, p, b⟩, hx⟩
      cases b <;> exact Subtype.ext (by simp [stepFlag]))

/-- The change of the side, evaluated. -/
theorem changeSide_val (x : R.Flag pts) : (R.changeSide pts x).1 = stepFlag x.1 := rfl

/-- The change of the polygon. -/
def changePolygon : Perm (R.Flag pts) :=
  Function.Involutive.toPerm
    (fun x => if h : R.Meets x.1.2.1 (!x.1.2.2) then ⟨(x.1.1, x.1.2.1, !x.1.2.2), x.2.1, h⟩ else x)
    (by
      rintro ⟨⟨k, p, b⟩, hp, hb⟩
      by_cases h : R.Meets p (!b) <;> simp [h, hb])

/-- The change of the polygon, evaluated. -/
theorem changePolygon_val (x : R.Flag pts) :
    (R.changePolygon pts x).1 =
      if R.Meets x.1.2.1 (!x.1.2.2) then (x.1.1, x.1.2.1, !x.1.2.2) else x.1 := by
  rw [changePolygon]
  dsimp only [Function.Involutive.toPerm, Equiv.coe_fn_mk]
  split <;> rfl

/-- A flag lies in the boundary when its point is met on one side only. -/
theorem changePolygon_eq_self_iff (x : R.Flag pts) :
    R.changePolygon pts x = x ↔ ¬ R.Meets x.1.2.1 (!x.1.2.2) := by
  rw [← Subtype.coe_inj, changePolygon_val]
  split <;> simp_all [Prod.ext_iff]

/-- The points met on one side of a level before a given one. -/
def before (k : ZMod n) (b : Bool) (p : Point n) : Finset (Point n) :=
  (R.levelPts pts k).filter fun q => R.Meets q b ∧ R.key q < R.key p

/-- The orientation: it alternates along the polygons. -/
def sign (x : R.Flag pts) : Bool :=
  x.1.2.2 != decide (Odd (R.before pts x.1.1 x.1.2.2 x.1.2.1).card)

/-- As many points are before a point as before it one level on. -/
theorem card_before_next (k : ZMod n) (p : Point n) :
    (R.before pts (k + 1) false (next p)).card = (R.before pts k true p).card := by
  rw [← Finset.card_map next.toEmbedding (s := R.before pts k true p)]
  congr 1
  ext q
  obtain ⟨q, rfl⟩ := next.surjective q
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [before, Finset.mem_filter, ← and_assoc, R.next_mem_iff pts k q, R.key_next_lt_iff]

/-- The orientation changes with the side. -/
theorem sign_changeSide (x : R.Flag pts) : R.sign pts (R.changeSide pts x) = !R.sign pts x := by
  obtain ⟨⟨k, p, b⟩, hx⟩ := x
  cases b
  · have := R.card_before_next pts (k - 1) (next.symm p)
    rw [Equiv.apply_symm_apply, sub_add_cancel] at this
    show (true != decide (Odd (R.before pts (k - 1) true (next.symm p)).card)) =
      !(false != decide (Odd (R.before pts k false p).card))
    simp only [this]
    cases decide (Odd (R.before pts (k - 1) true (next.symm p)).card) <;> rfl
  · simp only [sign, changeSide_val, stepFlag, R.card_before_next pts k p]
    simp

end Rim

namespace Sheet

variable {R : Rim n} (S : Sheet R)

/-- The change of the end: along the chord. -/
def changeEnd : Perm (R.Flag S.pts) :=
  Function.Involutive.toPerm
    (fun x => ⟨(x.1.1, S.mate x.1.1 x.1.2.1, x.1.2.2), S.mate_mem _ _ x.2.1,
      (S.meets_mate_iff x.2.1 _).2 x.2.2⟩)
    fun x => Subtype.ext (by simp [S.mate_mate _ _ x.2.1])

/-- The change of the end, evaluated. -/
theorem changeEnd_val (x : R.Flag S.pts) :
    (S.changeEnd x).1 = (x.1.1, S.mate x.1.1 x.1.2.1, x.1.2.2) := rfl

/-- **The three changes make a surface with boundary.** -/
theorem isBorderedSurface :
    IsBorderedSurface S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) where
  invol₀ x := S.changeEnd.left_inv x
  invol₁ x := (R.changeSide S.pts).left_inv x
  invol₂ x := (R.changePolygon S.pts).left_inv x
  ne₀ x e := S.mate_ne _ _ x.2.1 (congrArg (fun y : R.Flag S.pts => y.1.2.1) e)
  ne₁ := by
    rintro ⟨⟨k, p, b⟩, hx⟩ e
    have := congrArg (fun y : R.Flag S.pts => y.1.2.2) e
    cases b <;> simp [Rim.changeSide_val, Rim.stepFlag] at this
  comm x := by
    refine Subtype.ext ?_
    simp only [changeEnd_val, Rim.changePolygon_val, S.meets_mate_iff x.2.1]
    split <;> rfl
  ne₀₂ x e := by
    have h := congrArg Subtype.val e
    rw [changeEnd_val, Rim.changePolygon_val] at h
    refine S.mate_ne _ _ x.2.1 ?_
    by_cases hm : R.Meets x.1.2.1 (!x.1.2.2)
    · rw [if_pos hm] at h; exact congrArg (·.2.1) h
    · rw [if_neg hm] at h; exact congrArg (·.2.1) h

/-- The chord at a point holds an even number of the points met on a side between its ends. -/
theorem sum_side_eq_zero {k : ZMod n} {p : Point n} (hp : p ∈ R.levelPts S.pts k) (b : Bool) :
    (∑ q ∈ ((((R.levelPts S.pts k).filter fun q => R.Meets q b).erase p).erase (S.mate k p)),
      if R.side p (S.mate k p) q then (1 : ZMod 2) else 0) = 0 := by
  have hmem : ∀ q, q ∈ ((((R.levelPts S.pts k).filter fun q => R.Meets q b).erase p).erase
      (S.mate k p)) ↔
        q ≠ S.mate k p ∧ q ≠ p ∧ q ∈ R.levelPts S.pts k ∧ R.Meets q b := fun q => by simp
  refine Finset.sum_involution (fun q _ => S.mate k q) (fun q hq => ?_) (fun q hq _ => ?_)
    (fun q hq => ?_) fun q hq => ?_ <;> obtain ⟨h₁, h₂, h₃, h₄⟩ := (hmem q).1 hq
  · rw [S.side_mate hp h₃ h₂ h₁]
    exact CharTwo.add_self_eq_zero _
  · exact S.mate_ne k q h₃
  · refine (hmem _).2 ⟨fun e => h₂ ?_, fun e => h₁ ?_, S.mate_mem k q h₃,
      (S.meets_mate_iff h₃ b).2 h₄⟩
    · simpa [S.mate_mate k q h₃, S.mate_mate k p hp] using congrArg (S.mate k) e
    · rw [← e, S.mate_mate k q h₃]
  · exact S.mate_mate k q h₃

/-- **The orientation changes with the end.** -/
theorem sign_changeEnd (x : R.Flag S.pts) :
    R.sign S.pts (S.changeEnd x) = !R.sign S.pts x := by
  obtain ⟨⟨k, p, b⟩, hp, hb⟩ := x
  simp only [Rim.sign, changeEnd_val]
  set A := (R.levelPts S.pts k).filter fun q => R.Meets q b with hA
  set m := S.mate k p with hm
  have hcard : ∀ u, ((R.before S.pts k b u).card : ZMod 2) =
      ∑ q ∈ A, if R.key q < R.key u then (1 : ZMod 2) else 0 := fun u => by
    rw [Finset.sum_boole, hA, Finset.filter_filter]
    rfl
  have hpA : p ∈ A := Finset.mem_filter.2 ⟨hp, hb⟩
  have hne : m ≠ p := S.mate_ne k p hp
  have hmA : m ∈ A.erase p := Finset.mem_erase.2
    ⟨hne, Finset.mem_filter.2 ⟨S.mate_mem k p hp, (S.meets_mate_iff hp b).2 hb⟩⟩
  have key : ((R.before S.pts k b p).card : ZMod 2) + (R.before S.pts k b m).card = 1 := by
    rw [hcard, hcard, ← Finset.sum_add_distrib, ← Finset.add_sum_erase A _ hpA,
      ← Finset.add_sum_erase _ _ hmA]
    have h0 := S.sum_side_eq_zero hp b
    rw [← hA, ← hm] at h0
    rw [Finset.sum_congr rfl fun q hq => ?_, h0]
    · rcases (R.key_injective.ne hne).lt_or_gt with h | h <;> simp [h, h.not_gt]
    · obtain ⟨hqm, hqp, -⟩ : q ≠ m ∧ q ≠ p ∧ q ∈ A := by simpa using hq
      rcases (R.key_injective.ne hqp).lt_or_gt with h | h <;>
        rcases (R.key_injective.ne hqm).lt_or_gt with h' | h' <;>
          simp [Rim.side, h, h', h.not_gt, h'.not_gt, CharTwo.add_self_eq_zero]
  rcases Nat.even_or_odd (R.before S.pts k b p).card with h₁ | h₁ <;>
    rcases Nat.even_or_odd (R.before S.pts k b m).card with h₂ | h₂
  · rw [ZMod.natCast_eq_zero_iff_even.2 h₁, ZMod.natCast_eq_zero_iff_even.2 h₂] at key
    exact absurd key (by decide)
  · have h₂' : Odd (R.before S.pts k b (S.mate k p)).card := h₂
    simp [h₂', Nat.not_odd_iff_even.2 h₁]
  · have h₂' : ¬ Odd (R.before S.pts k b (S.mate k p)).card := Nat.not_odd_iff_even.2 h₂
    simp [h₁, h₂']
  · rw [h₁.natCast_zmod_two, h₂.natCast_zmod_two] at key
    exact absurd key (by decide)

/-- The change of the end on both copies. -/
abbrev doubleEnd : Perm (R.Flag S.pts × Bool) :=
  doublePerm S.changeEnd

/-- The change of the polygon on both copies. -/
abbrev doublePolygon : Perm (R.Flag S.pts × Bool) :=
  doubleSwap (R.changePolygon S.pts) S.isBorderedSurface.invol₂

/-- All components are discs or spheres: those of the double are spheres. -/
def IsSpherical : Prop :=
  NormalSurfaces.FlagMove.IsSpherical S.doubleEnd (doublePerm (R.changeSide S.pts)) S.doublePolygon

/-- All flags are joined. -/
def IsConnected : Prop :=
  FlagSurface.IsConnected S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)

/-- The flag of an interior point at a level on a side. -/
def flagAt (q : Fin n × ℤ) (hq : q ∈ S.pts) (k : ZMod n) (b : Bool) : R.Flag S.pts :=
  ⟨(k, .inl q, b), (R.inl_mem_levelPts S.pts k).2 hq, R.meets_inl q b⟩

/-- The flag of a point one slab on. -/
theorem changeSide_flagAt (q : Fin n × ℤ) (hq : q ∈ S.pts) (t : ZMod n) :
    R.changeSide S.pts (S.flagAt q hq t true) = S.flagAt q hq (t + 1) false :=
  Subtype.ext (by simp [flagAt, Rim.changeSide_val, Rim.stepFlag])

/-- A start is a flag in the boundary. -/
theorem exists_boundary_flag (s : Fin n) :
    ∃ x : R.Flag S.pts, x.1 = ((R.lo s : ZMod n), R.startPt s, true) ∧
      R.changePolygon S.pts x = x := by
  have hs : R.IsStart (R.startPt s) := ⟨s, rfl⟩
  refine ⟨⟨((R.lo s : ZMod n), R.startPt s, true), S.startPt_mem_iff.2 rfl,
    R.not_isEnd_of_isStart hs⟩, rfl, (R.changePolygon_eq_self_iff _ _).2 ?_⟩
  simpa [Rim.Meets] using hs

/-- **A connected spherical surface is a disc.** -/
theorem eulerChar_eq_one [NeZero n] (h : S.IsSpherical) (hc : S.IsConnected) :
    eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) = 1 := by
  classical
  obtain ⟨x, -, hx⟩ := S.exists_boundary_flag ⟨0, NeZero.pos n⟩
  have hd := S.isBorderedSurface.isConnected_double hc hx
  have hcard : Nat.card (Quotient (flagSetoid S.doubleEnd (doublePerm (R.changeSide S.pts))
      S.doublePolygon)) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => ?_⟩, ⟨Quotient.mk _ (x, false)⟩⟩
    induction u using Quotient.inductionOn
    induction v using Quotient.inductionOn
    exact Quotient.sound (hd _ _)
  have he := S.isBorderedSurface.eulerChar_double
  unfold IsSpherical NormalSurfaces.FlagMove.IsSpherical NormalSurfaces.FlagMove.defect at h
  rw [hcard, he] at h
  omega

end Sheet

end LowDimensionalTopology.Matching
