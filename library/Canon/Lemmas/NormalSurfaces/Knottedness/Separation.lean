/-
Curves of least surfaces that part points from corners.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeOnce

/-!
# Curves that part points from corners

The side of a curve at a point differs from the side at a corner of its region exactly when the
curve has oddly many points between them on the rim. A curve of a least surface has at most one
point on an edge and two in a lake, so one of its points alone before a point parts that point
from the corner, and then the curve has a point between the corner and every point of that side in
all regions at the corner.

## Main results

* `PatternedComplex.Pattern.IsSideLabel.exists_before`.
* `PatternedComplex.Pattern.IsLeastSurface.ne_of_lake`,
  `PatternedComplex.Pattern.IsLeastSurface.ne_of_dart`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- The position of a point on the first dart. -/
theorem rimPos_self (p : Point count) : rimPos p.1 p = p.2.1 + 1 := by
  simp [rimPos, dartDist_self]

/-- The first positions are on the first dart. -/
theorem fst_eq_of_rimPos_le {d : Fin C.size} {p : Point count} (h : C.SameRegion d p.1)
    (hle : rimPos d p ≤ count d) : p.1 = d := by
  obtain ⟨-, he⟩ := dartDist_spec h
  rcases Nat.eq_zero_or_pos (dartDist d p.1) with e | e
  · rw [e] at he
    exact he.symm
  · have := rimOffset_mono (count := count) d e
    rw [rimOffset_succ, rimOffset_zero, iterate_zero_apply] at this
    unfold rimPos at hle
    omega

namespace Pattern

variable {P : C.Pattern}

/-- With a point a curve has the other end of its arc. -/
theorem sameCurve_arc_iff (p x : Point P.count) : P.SameCurve p (P.arc x) ↔ P.SameCurve p x :=
  ⟨fun e => e.trans (P.sameCurve_arc x).symm, fun e => e.trans (P.sameCurve_arc x)⟩

/-- With a point a curve has it seen from the other side. -/
theorem sameCurve_flipPoint_iff (p x : Point P.count) :
    P.SameCurve p (P.flipPoint x) ↔ P.SameCurve p x :=
  ⟨fun e => e.trans (P.sameCurve_flipPoint x).symm, fun e => e.trans (P.sameCurve_flipPoint x)⟩

/-- A curve has two sides. -/
theorem exists_curveLabel (hC : C.IsSpherical) (r : Point P.count) :
    ∃ ℓ, P.IsSideLabel (P.SameCurve r) ℓ :=
  exists_isSideLabel hC (sameCurve_arc_iff r) (sameCurve_flipPoint_iff r)

namespace IsSideLabel

variable {ℓ : Place P.count → ZMod 2}

/-- Another curve is on one side of a curve. -/
theorem eq_of_sameCurve' {r p q : Point P.count} (h : P.IsSideLabel (P.SameCurve r) ℓ)
    (hp : ¬ P.SameCurve r p) (hpq : P.SameCurve p q) : ℓ q.place = ℓ p.place :=
  h.eq_of_sameCurve (sameCurve_arc_iff r) (sameCurve_flipPoint_iff r) hp hpq

variable {S : Point P.count → Prop} (h : P.IsSideLabel S ℓ)
include h

/-- A tail is on one side seen from all its regions. -/
theorem apply_tail_eq {a b : Fin C.size} (hab : C.rot.SameCycle a b) :
    ℓ ⟨b, 0⟩ = ℓ ⟨a, 0⟩ := by
  rcases sameCycle_rot_iff.1 hab with rfl | rfl | rfl
  exacts [rfl, h.tail a, (h.tail _).trans (h.tail a)]

open Classical in
/-- The side at a point by the curves before it. -/
theorem apply_point {a : Fin C.size} {z : Point P.count} (hz : C.SameRegion a z.1) :
    ℓ z.place = ℓ ⟨a, 0⟩ +
      ({r : Point P.count |
        C.SameRegion a r.1 ∧ rimPos a r ≤ rimPos a z ∧ S r} : Finset _).card := by
  rw [← h.apply_rimPlace a (rimPos_lt hz), rimPlace_rimPos hz]

/-- **A point parted from a corner has a point of the curves before it.** -/
theorem exists_before {a : Fin C.size} {z : Point P.count} (hz : C.SameRegion a z.1)
    (hne : ℓ z.place ≠ ℓ ⟨a, 0⟩) :
    ∃ u, S u ∧ C.SameRegion a u.1 ∧ rimPos a u ≤ rimPos a z := by
  classical
  by_contra hno
  rw [h.apply_point hz, Finset.filter_false_of_mem fun r _ hr => hno ⟨r, hr.2.2, hr.1, hr.2.1⟩]
    at hne
  simp at hne

/-- A single point of the curves before a point parts it from the corner. -/
theorem ne_of_unique {a : Fin C.size} {z u : Point P.count} (hz : C.SameRegion a z.1) (hu : S u)
    (hua : C.SameRegion a u.1) (hle : rimPos a u ≤ rimPos a z)
    (huniq : ∀ v, S v → C.SameRegion a v.1 → rimPos a v ≤ rimPos a z → v = u) :
    ℓ z.place ≠ ℓ ⟨a, 0⟩ := by
  classical
  rw [h.apply_point hz, Finset.card_eq_one.2 ⟨u, Finset.eq_singleton_iff_unique_mem.2
    ⟨by simp [hu, hua, hle], fun v hv => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact huniq v hv.2.2 hv.1 hv.2.1⟩⟩]
  simp

end IsSideLabel

namespace IsLeastSurface

variable (h : P.IsLeastSurface) (hC : C.IsSpherical) {r : Point P.count}
  {ℓ : Place P.count → ZMod 2} (hℓ : P.IsSideLabel (P.SameCurve r) ℓ)
include h hC hℓ

/-- A point of a curve nearer the tail on an edge parts the farther ones from the tail. -/
theorem ne_of_dart {d : Fin C.size} {i j : Fin (P.count d)} (hij : j ≤ i)
    (hj : P.SameCurve r ⟨d, j⟩) : ℓ (Point.place (⟨d, i⟩ : Point P.count)) ≠ ℓ ⟨d, 0⟩ := by
  refine hℓ.ne_of_unique (z := ⟨d, i⟩) (Perm.SameCycle.refl _ _) hj (Perm.SameCycle.refl _ _) ?_
    fun v hv hvd hle => ?_
  · rw [rimPos_self (⟨d, j⟩ : Point P.count), rimPos_self (⟨d, i⟩ : Point P.count)]
    exact Nat.succ_le_succ hij
  · rw [rimPos_self (⟨d, i⟩ : Point P.count)] at hle
    obtain ⟨e, k⟩ := v
    obtain rfl : e = d := fst_eq_of_rimPos_le (p := (⟨e, k⟩ : Point P.count)) hvd
      (by have := i.2; simp only at hle; omega)
    obtain rfl := h.eq_of_sameCurve hC (hv.symm.trans hj)
    rfl

/-- A point of a curve in a lake before a point, its partner after it, parts that point from the
corner. -/
theorem ne_of_lake {a : Fin C.size} (hk : C.kind a = .lake) {z u : Point P.count}
    (hz : C.SameRegion a z.1) (hua : C.SameRegion a u.1) (hu : P.SameCurve r u)
    (hle : rimPos a u ≤ rimPos a z) (harc : rimPos a z < rimPos a (P.arc u)) :
    ℓ z.place ≠ ℓ ⟨a, 0⟩ := by
  refine hℓ.ne_of_unique hz hu hua hle fun v hv hva hvz => ?_
  by_contra hne
  have := h.eq_arc_of_sameCurve hC ((C.kind_eq_of_sameRegion hua).trans hk) (hua.symm.trans hva)
    (Ne.symm hne) (hu.symm.trans hv)
  rw [← this] at hvz
  omega

end IsLeastSurface

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
