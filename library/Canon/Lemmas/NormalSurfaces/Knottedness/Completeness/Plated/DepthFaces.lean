/-
The faces of a pattern told by a depth of nesting.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Depth

/-!
# Faces above a depth

For arcs given by a depth of nesting, a face at depth zero is all the places of its region at depth
zero, and a face higher up is told by its fall to the depth below.

## Main definitions

* `PatternedComplex.Pattern.IsDepth`: a height of the arcs, never negative, with zero in every
  region.

## Main results

* `PatternedComplex.Pattern.IsDepth.faceSetoid_of_eq_zero`,
  `PatternedComplex.Pattern.IsDepth.faceSetoid_of_isFall`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {h : Place P.count → ℤ}

/-- A depth of nesting of a pattern: a height of its arcs that is never negative and is zero
somewhere in every region. -/
structure IsDepth (P : C.Pattern) (h : Place P.count → ℤ) : Prop where
  /-- It is a height. -/
  height : IsHeight h
  /-- The arcs are those of the height. -/
  arc : ∀ p, P.arc p = height.arcFun p
  /-- It is never negative. -/
  nonneg : ∀ x, 0 ≤ h x
  /-- Every region reaches zero. -/
  exists_zero : ∀ d, ∃ x : Place P.count, C.SameRegion d x.1 ∧ h x = 0

/-- Every pattern has a depth of nesting. -/
theorem exists_isDepth (P : C.Pattern) : ∃ h, P.IsDepth h := by
  obtain ⟨h, hh, harc, hnn, hz⟩ := P.exists_height
  exact ⟨h, hh, harc, hnn, fun d => by obtain ⟨e, he, h0⟩ := hz d; exact ⟨⟨e, 0⟩, he, h0⟩⟩

namespace IsDepth

variable (hd : P.IsDepth h)
include hd

/-- The depth is one on a face. -/
theorem apply_eq {x y : Place P.count} (hxy : P.faceSetoid x y) : h x = h y :=
  hd.height.apply_eq_of_faceSetoid hd.arc hxy

/-- The falls of one face are one. -/
theorem isFall_iff {x y : Place P.count} {l : ℤ} {q : Point P.count} (hxy : P.faceSetoid x y)
    (hl : l < h x) : IsHeight.IsFall h x l q ↔ IsHeight.IsFall h y l q := by
  induction hxy with
  | rel a b hab => rw [hab, hd.height.isFall_nextGap hd.arc hl]
  | refl => rfl
  | symm a b hab ih => exact (ih (by rwa [hd.apply_eq hab])).symm
  | trans a b c hab _ ih ih' => exact (ih hl).trans (ih' (by rwa [← hd.apply_eq hab]))

/-- **Depth zero is one face in a region.** -/
theorem faceSetoid_of_eq_zero {x y : Place P.count} (hxy : C.SameRegion x.1 y.1) (hx : h x = 0)
    (hy : h y = 0) : P.faceSetoid x y := by
  obtain ⟨n, hn⟩ := exists_iterate_succPlace_eq hxy
  exact hd.height.faceSetoid_of_stretch hd.arc hn (hy.trans hx.symm) fun j _ =>
    hx ▸ hd.nonneg _

/-- A place is on the face of the gap before its fall to the depth below. -/
theorem faceSetoid_before {x : Place P.count} {l : ℤ} {q : Point P.count}
    (hq : IsHeight.IsFall h x l q) (hl : h x = l + 1) : P.faceSetoid x q.before := by
  obtain ⟨-, hb, -⟩ := hd.height.apply_fall hq
  obtain ⟨n, hn, habove, -⟩ := hq
  exact hd.height.faceSetoid_of_stretch hd.arc hn (hb.trans hl.symm) fun j hj => by
    have := habove j hj
    omega

/-- **A face above zero is told by its fall to the depth below.** -/
theorem faceSetoid_of_isFall {x y : Place P.count} {l : ℤ} {q : Point P.count}
    (hx : IsHeight.IsFall h x l q) (hy : IsHeight.IsFall h y l q) (hlx : h x = l + 1)
    (hly : h y = l + 1) : P.faceSetoid x y :=
  P.faceSetoid.iseqv.trans (hd.faceSetoid_before hx hlx)
    (P.faceSetoid.iseqv.symm (hd.faceSetoid_before hy hly))

/-- A place above a depth has a fall to it. -/
theorem exists_isFall {x : Place P.count} {l : ℤ} (hl : 0 ≤ l) (hx : l < h x) :
    ∃ q, IsHeight.IsFall h x l q := by
  obtain ⟨y, hy, h0⟩ := hd.exists_zero x.1
  exact hd.height.exists_isFall hy hx (h0.le.trans hl)

end IsDepth

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
