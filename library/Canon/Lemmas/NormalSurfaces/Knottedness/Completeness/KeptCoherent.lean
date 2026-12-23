/-
The classes of the bundle left by a purge are coherent.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.InwardGap
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeExists

/-!
# Kept classes are coherent

A class of the bundle with an inward gap is a leaf, so it is collapsed unless a group goes
into it. So in a leaf list the kept classes that receive no group have no inward gap.
In a double whose two copies face alike the gaps between the copies are never inward, so only
the classes outside the copies need to be leaves.

## Main results

* `PatternedComplex.Pattern.IsLeafList.not_isInwardGap`.
* `PatternedComplex.Pattern.IsLeafList.not_isInwardGap_of_isDouble`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Finset

variable {C : PatternedComplex} {P Q : C.Pattern}

open scoped Classical in
/-- **A class left that receives no group is not inward**, when inward classes are leaves. -/
theorem IsLeafList.not_isInwardGap
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (hl : IsLeafList hV es rs) {s : Point P.count → Bool}
    {x : Place P.count} (hx : P.IsParallelGap x)
    (hleaf : P.IsInwardGap s x →
      P.baseEuler (univ.filter fun y => P.bundleSetoid x y) = 1 ∧
        ((C.cut P).unglue hV.isUngluable_frontier).verticalMarks
          (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y)) < 8)
    (hkept : cutEquiv P (.seg x) ∈ (C.cut P).keptDarts rs)
    (hfree : ∀ r ∈ rs, ∀ o ∈ r.out, (C.cut P).glue o ∉ (C.cut P).productDarts
      (P.bundleVerticals (univ.filter fun y => P.bundleSetoid x y))) :
    ¬ P.IsInwardGap s x := fun h => by
  obtain ⟨h₁, h₈⟩ := hleaf h
  rcases hl.rest x hx hkept hfree with h₀ | ⟨-, h₈'⟩
  · omega
  · exact absurd h₈' (Nat.not_le.2 h₈)

namespace IsDouble

variable (h : Q.IsDouble P)
include h

/-- Copies that face alike leave nothing inward between them. -/
theorem not_isInwardGap_innerGap {t : Point Q.count → Bool}
    (halike : ∀ p, t (h.upper p) = t (h.lower p)) (p : Point P.count) :
    ¬ Q.IsInwardGap t (h.innerGap p) := by
  rintro ⟨a, b, ha, hb, hta, htb⟩
  obtain rfl := place_injective (ha.trans (h.place_lower p).symm)
  obtain rfl : b = h.upper p := Point.ext_val
    ((Q.gapBefore_eq_iff.1 hb).1.trans (Q.gapBefore_eq_iff.1 (h.gapBefore_upper p)).1.symm)
    ((Q.gapBefore_eq_iff.1 hb).2.trans (Q.gapBefore_eq_iff.1 (h.gapBefore_upper p)).2.symm)
  rw [halike, hta] at htb
  cases htb

end IsDouble

open scoped Classical in
/-- **In a double the classes left that receive no group are coherent.** With the copies facing
alike this is so for either of the two ways to face. -/
theorem IsLeafList.not_isInwardGap_of_isDouble
    {hV : (C.cut Q).IsProductSet (Q.bundleVerticals Q.parallelGaps)}
    {es rs : List (C.cut Q).CapRecord} (hl : IsLeafList hV es rs) (h : Q.IsDouble P)
    {t : Point Q.count → Bool} (ht : Q.IsCoorientation t)
    (halike : ∀ p, t (h.upper p) = t (h.lower p))
    (hleaf : ∀ u : Point Q.count → Bool, Q.IsCoorientation u →
      (∀ p, u (h.upper p) = u (h.lower p)) → ∀ x, Q.IsParallelGap (h.outerGap x) →
        Q.IsInwardGap u (h.outerGap x) →
        Q.baseEuler (univ.filter fun y => Q.bundleSetoid (h.outerGap x) y) = 1 ∧
          ((C.cut Q).unglue hV.isUngluable_frontier).verticalMarks
            (Q.bundleVerticals (univ.filter fun y => Q.bundleSetoid (h.outerGap x) y)) < 8)
    {y : Place Q.count} (hy : Q.IsParallelGap y)
    (hkept : cutEquiv Q (.seg y) ∈ (C.cut Q).keptDarts rs)
    (hfree : ∀ r ∈ rs, ∀ o ∈ r.out, (C.cut Q).glue o ∉ (C.cut Q).productDarts
      (Q.bundleVerticals (univ.filter fun z => Q.bundleSetoid y z))) :
    ¬ Q.IsInwardGap t y ∧ ¬ Q.IsInwardGap (fun q => !t q) y := by
  have key : ∀ u, Q.IsCoorientation u → (∀ p, u (h.upper p) = u (h.lower p)) →
      ¬ Q.IsInwardGap u y := by
    intro u hu halike'
    rcases h.eq_outerGap_or_innerGap y with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact hl.not_isInwardGap hy (hleaf u hu halike' x hy) hkept hfree
    · exact h.not_isInwardGap_innerGap halike' p
  exact ⟨key t ht halike, key _
    ⟨fun p => congrArg (!·) (ht.flip p), fun p => congrArg (!·) (ht.arc p),
      fun p hp => congrArg (!·) (ht.glue p hp)⟩ fun p => congrArg (!·) (halike p)⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
