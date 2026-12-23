/-
Heights along the rims for the surface dual to a level.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Int

/-!
# Heights along rims

The surface dual to an integral level puts as many points on a dart as the level changes along it.
Along a rim the height then moves by single steps, up or down at every point, so the points at
which it passes one value alternate. The arc at an upward point ends at the next downward one of
the same value.

## Main definitions

* `PatternedComplex.dualCount`: the numbers of points of the dual surface.
* `PatternedComplex.placeHeight`, `PatternedComplex.pointLevel`: the height after a place, and the
  value passed at a point.
* `PatternedComplex.IsUpPoint`: the height rises at the point.

## Main results

* `PatternedComplex.exists_descent`: the next downward point of the same value.
* `PatternedComplex.pointLevel_reversePoint`: values across glued regions differ by the jump.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {h : Fin C.size → ℤ}

/-- The numbers of points of the dual surface. -/
def dualCount (h : Fin C.size → ℤ) (d : Fin C.size) : ℕ :=
  (h (C.next d) - h d).natAbs

/-- The height after a place. -/
def placeHeight (h : Fin C.size → ℤ) (x : Place (dualCount h)) : ℤ :=
  h x.1 + (h (C.next x.1) - h x.1).sign * x.2.1

/-- The height rises at a point. -/
def IsUpPoint (h : Fin C.size → ℤ) (p : Point (dualCount h)) : Prop :=
  h p.1 < h (C.next p.1)

instance (h : Fin C.size → ℤ) : DecidablePred (IsUpPoint h) := fun p =>
  inferInstanceAs (Decidable (h p.1 < h (C.next p.1)))

/-- The value that the height passes at a point. -/
def pointLevel (h : Fin C.size → ℤ) (p : Point (dualCount h)) : ℤ :=
  if h p.1 < h (C.next p.1) then h p.1 + p.2.1 else h p.1 - p.2.1 - 1

/-- The dual count is the same on both sides of an edge. -/
theorem dualCount_flip (hh : C.IsLevel h) (d : Fin C.size) :
    dualCount h (C.flip d) = dualCount h d :=
  (congrArg Int.natAbs (hh.isCocycle.flip d)).trans (Int.natAbs_neg _)

/-- The dual count is the same on glued darts. -/
theorem dualCount_glue (hh : C.IsLevel h) (d : Fin C.size) :
    dualCount h (C.glue d) = dualCount h d := by
  by_cases hd : C.kind d = .glued
  · exact (congrArg Int.natAbs (hh.isCocycle.glue d hd)).trans (Int.natAbs_neg _)
  · rw [C.glue_eq_self hd]

/-- The height after the tail is that of the tail. -/
theorem placeHeight_zero (d : Fin C.size) : placeHeight h ⟨d, 0⟩ = h d := by
  simp [placeHeight]

/-- The height after a rising point. -/
theorem placeHeight_place_up {p : Point (dualCount h)} (hp : IsUpPoint h p) :
    placeHeight h p.place = pointLevel h p + 1 := by
  simp only [placeHeight, pointLevel, Point.place, Fin.val_succ, if_pos (show h p.1 < _ from hp)]
  rw [Int.sign_eq_one_of_pos (by have : h p.1 < _ := hp; omega)]
  omega

/-- At every point off the rising ones the height falls. -/
theorem lt_of_not_isUpPoint {p : Point (dualCount h)} (hp : ¬ IsUpPoint h p) :
    h (C.next p.1) < h p.1 := by
  have := p.2.2
  have : ¬ h p.1 < h (C.next p.1) := hp
  simp only [dualCount] at *
  omega

/-- The height after a falling point. -/
theorem placeHeight_place_down {p : Point (dualCount h)} (hp : ¬ IsUpPoint h p) :
    placeHeight h p.place = pointLevel h p := by
  simp only [placeHeight, pointLevel, Point.place, Fin.val_succ,
    if_neg (show ¬ h p.1 < _ from hp)]
  rw [Int.sign_eq_neg_one_of_neg (by have := lt_of_not_isUpPoint hp; omega)]
  omega

/-- A step along a rim is a corner, with no change of height, or a point. -/
theorem succPlace_cases (x : Place (dualCount h)) :
    (succPlace (dualCount h) x).2.1 = 0 ∧
        placeHeight h (succPlace (dualCount h) x) = placeHeight h x ∨
      ∃ p : Point (dualCount h), succPlace (dualCount h) x = p.place ∧
        (IsUpPoint h p ∧ placeHeight h x = pointLevel h p ∨
          ¬ IsUpPoint h p ∧ placeHeight h x = pointLevel h p + 1) := by
  obtain ⟨d, i, hi⟩ := x
  by_cases hlt : i < dualCount h d
  · refine Or.inr ⟨⟨d, i, hlt⟩, by rw [succPlace, dif_pos hlt]; rfl, ?_⟩
    by_cases hp : h d < h (C.next d)
    · refine Or.inl ⟨hp, ?_⟩
      simp only [placeHeight, pointLevel, if_pos hp]
      rw [Int.sign_eq_one_of_pos (by omega)]
      omega
    · refine Or.inr ⟨hp, ?_⟩
      simp only [placeHeight, pointLevel, if_neg hp]
      have := lt_of_not_isUpPoint (p := ⟨d, i, hlt⟩) hp
      rw [Int.sign_eq_neg_one_of_neg (sub_neg.2 this)]
      omega
  · refine Or.inl ⟨by rw [succPlace, dif_neg hlt]; rfl, ?_⟩
    rw [succPlace, dif_neg hlt, placeHeight_zero]
    have : i = dualCount h d := Nat.le_antisymm (Nat.le_of_lt_succ hi) (not_lt.1 hlt)
    subst this
    simp only [placeHeight, dualCount, Int.sign_mul_natAbs]
    omega

/-- Where the height goes from above a value to at most it there is a falling point of it. -/
theorem exists_down_of_step {k : ℤ} {x : Place (dualCount h)} (h1 : k < placeHeight h x)
    (h2 : placeHeight h (succPlace (dualCount h) x) ≤ k) :
    ∃ p : Point (dualCount h), succPlace (dualCount h) x = p.place ∧ ¬ IsUpPoint h p ∧
      pointLevel h p = k := by
  rcases succPlace_cases x with ⟨-, e⟩ | ⟨p, hp, ⟨hup, e⟩ | ⟨hdown, e⟩⟩
  · omega
  · rw [hp, placeHeight_place_up hup] at h2
    omega
  · refine ⟨p, hp, hdown, ?_⟩
    rw [hp, placeHeight_place_down hdown] at h2
    omega

/-- The jump is one for each region. -/
theorem levelJump_eq_of_sameRegion (hh : C.IsLevel h) {d e : Fin C.size}
    (hd : C.kind d = .glued) (hde : C.SameRegion d e) : C.levelJump h e = C.levelJump h d := by
  obtain ⟨n, rfl⟩ := hde.exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : C.kind ((C.next ^ n) d) = .glued := by
      rw [C.kind_eq_of_sameRegion (show C.SameRegion d ((C.next ^ n) d) from ⟨n, by simp⟩), hd]
    rw [pow_succ', Perm.mul_apply, hh.jump_next _ hk, ih ⟨n, by simp⟩]

/-- A point seen from the glued region rises where it fell. -/
theorem isUpPoint_reversePoint_glue (hh : C.IsLevel h) {p : Point (dualCount h)}
    (hp : C.kind p.1 = .glued) :
    IsUpPoint h (reversePoint C.glue C.glue_glue (dualCount_glue hh) p) ↔ ¬ IsUpPoint h p := by
  have hne := (C.glue_ne_iff _).2 hp
  have e := hh.sub_glue hp
  have := p.2.2
  rw [reversePoint_apply_of_ne hne]
  dsimp only [IsUpPoint, dualCount] at *
  omega

/-- A point seen from the other region of its edge rises where it fell. -/
theorem isUpPoint_reversePoint_flip (hh : C.IsLevel h) (p : Point (dualCount h)) :
    IsUpPoint h (reversePoint C.flip C.flip_flip (dualCount_flip hh) p) ↔ ¬ IsUpPoint h p := by
  have e : h (C.next (C.flip p.1)) - h (C.flip p.1) = -(h (C.next p.1) - h p.1) :=
    hh.isCocycle.flip p.1
  have := p.2.2
  rw [reversePoint_apply_of_ne (C.flip_ne _)]
  dsimp only [IsUpPoint, dualCount] at *
  omega

/-- **Across a glued region the values differ by its jump.** -/
theorem pointLevel_reversePoint (hh : C.IsLevel h) {p : Point (dualCount h)}
    (hp : C.kind p.1 = .glued) :
    pointLevel h (reversePoint C.glue C.glue_glue (dualCount_glue hh) p) =
      pointLevel h p + C.levelJump h p.1 := by
  have hne := (C.glue_ne_iff _).2 hp
  have e := hh.sub_glue hp
  have := p.2.2
  rw [reversePoint_apply_of_ne hne, levelJump_of_glued hp]
  simp only [pointLevel, dualCount] at *
  split_ifs <;> omega

/-- **The next falling point of the same value.** After a rising point the height stays above its
value up to a falling point at which it first comes back to it. -/
theorem exists_descent {p : Point (dualCount h)} (hp : IsUpPoint h p) :
    ∃ (q : Point (dualCount h)) (n : ℕ), 0 < n ∧ (succPlace (dualCount h))^[n] p.place = q.place ∧
      ¬ IsUpPoint h q ∧ pointLevel h q = pointLevel h p ∧
      ∀ j < n, pointLevel h p < placeHeight h ((succPlace (dualCount h))^[j] p.place) := by
  classical
  set f := succPlace (dualCount h)
  obtain ⟨m, hm⟩ := exists_iterate_succPlace_eq (count := dualCount h) (x := p.place)
    (y := ⟨p.1, p.2.castSucc⟩) (Perm.SameCycle.refl _ _)
  have hex : ∃ n, placeHeight h (f^[n] p.place) ≤ pointLevel h p := by
    refine ⟨m, le_of_eq ?_⟩
    rw [show f^[m] p.place = (⟨p.1, p.2.castSucc⟩ : Place (dualCount h)) from hm]
    simp only [placeHeight, pointLevel, Fin.val_castSucc, if_pos (show h p.1 < _ from hp)]
    rw [Int.sign_eq_one_of_pos (by have : h p.1 < _ := hp; omega)]
    omega
  set n := Nat.find hex
  have hn : placeHeight h (f^[n] p.place) ≤ pointLevel h p := Nat.find_spec hex
  have hlt : ∀ j < n, pointLevel h p < placeHeight h (f^[j] p.place) := fun j hj =>
    not_le.1 (Nat.find_min hex hj)
  have hpos : 0 < n := Nat.pos_of_ne_zero fun e => by
    rw [e, iterate_zero, id, placeHeight_place_up hp] at hn
    omega
  have hprev := hlt (n - 1) (by omega)
  rw [show n = n - 1 + 1 by omega, iterate_succ_apply'] at hn
  obtain ⟨q, hq, hdown, hlev⟩ := exists_down_of_step hprev hn
  refine ⟨q, n, hpos, ?_, hdown, hlev, hlt⟩
  rw [show n = n - 1 + 1 by omega, iterate_succ_apply']
  exact hq

end NormalSurfaces.Knottedness.PatternedComplex
