/-
The disc that holds the boundary of the surface parallel to a half.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.DiscInLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.PushoffCost

/-!
# The disc beside a half

When the key of a connected pushed set is at most minus two, the boundary of the surface parallel
to it is all on one component, a disc crossing the pattern at most four times more than the key.
A colour of the lifted disc that is false at one point of a disc of the pattern in the lakes is
false at all of them, as the boundary of that disc is one circle and each arc stays in one face.

## Main results

* `PatternedComplex.IsPushable.exists_disc_part`: the component with the boundary.
* `PatternedComplex.Pattern.IsDisc.apply_pointGap_eq`: one colour at all points of a disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {L : Finset (Fin C.size)}

/-- **The boundary of a pushed surface of small key is on one disc.** -/
theorem IsPushable.exists_disc_part (h : C.IsPushable L)
    (hfree : ∀ d ∈ L, C.flip d ∈ L → C.flip (C.next d) ∉ L)
    (hL : ∀ x y : {d // d ∈ L}, Relation.EqvGen (fun a b : {d // d ∈ L} => b.1 = C.next a.1 ∨
      b.1 = C.flip a.1 ∨ b.1 = C.flip (C.glue (C.flip a.1))) x y)
    (hkey : pushoffKey h ≤ -2) {p : Point (pushoff h).count} (hp : C.kind p.1 = .lake) :
    ∃ keep, ∃ hk : (pushoff h).IsPartition keep, (Pattern.part hk).IsDisc ∧
      ((Pattern.part hk).crossings : ℤ) ≤ pushoffKey h + 4 ∧
      ∀ q : Point (pushoff h).count, C.kind q.1 = .lake → keep q := by
  have hk := (pushoff h).isPartition_component p
  have hc := Pattern.isConnected_component (P := pushoff h) p
  obtain ⟨hle, hlt⟩ := h.crossings_part_le hfree hL hk hc ⟨p, Relation.EqvGen.refl _⟩
  obtain ⟨q, hq⟩ := Pattern.exists_oldPoint _ (p := p) (Relation.EqvGen.refl p)
  have hqk : C.kind q.1 = .lake := (congrArg (fun x => C.kind x.1) hq).trans hp
  have hone := (Pattern.part hk).isBorderedSurface.eulerChar_le_one hc.flags (φ₀ := q)
    ((Pattern.part hk).gluePoint_eq_self (by rw [hqk]; decide))
  change (Pattern.part hk).eulerChar ≤ 1 at hone
  have hχ : (Pattern.part hk).eulerChar = 1 := by omega
  refine ⟨_, hk, ⟨hc, hχ, q, hqk⟩, by omega, fun r hr => ?_⟩
  by_contra hn
  have := hlt ⟨r, hn, by rw [hr]; decide⟩
  omega

namespace Pattern

variable {P : C.Pattern} {Q : (C.cut P).Pattern}

/-- **A colour of the lifted surface is the same at all points of a disc in the lakes.** -/
theorem IsDisc.apply_pointGap_eq (hP : P.IsDisc) (hQ : IsOnSegments Q) (hb : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps) {R : Place (lift hQ).count → Bool}
    (hR : (lift hQ).IsColouring R) {p q : Point P.count} (hp : C.kind p.1 = .lake)
    (hq : C.kind q.1 = .lake) : R (pointGap hQ q) = R (pointGap hQ p) := by
  let f : Place (lift hQ).count → ZMod 2 := fun y =>
    if C.kind y.1 = .lake ∧ R y = true then 1 else 0
  have hf : ∀ y, f ((lift hQ).nextGap y) = f y := fun y => by
    simp only [f, kind_nextGap]
    by_cases hy : C.kind y.1 = .lake
    · rw [hR.apply_nextGap hy]
    · simp only [hy, false_and]
  have hval : ∀ r : Point P.count, C.kind r.1 = .lake →
      f (pointGap hQ r) = if R (pointGap hQ r) = true then 1 else 0 := fun r hr => by
    simp only [f, show C.kind (pointGap hQ r).1 = .lake from hr, true_and]
  have harc : ∀ r : Point P.count, C.kind r.1 = .lake →
      R (pointGap hQ (P.arc r)) = R (pointGap hQ r) := fun r hr => by
    have := apply_pointGap_arc hQ hf r
    rw [hval _ ((P.kind_arc r).trans hr), hval _ hr] at this
    revert this
    cases R (pointGap hQ (P.arc r)) <;> cases R (pointGap hQ r) <;> decide
  have hmate : ∀ r : Point P.count, C.kind r.1 = .lake →
      R (pointGap hQ (P.matePoint r)) = R (pointGap hQ r) := fun r hr => by
    rw [pointGap_matePoint hQ hb (by rw [hr]; decide)]
    exact hR.apply_mateGap (x := pointGap hQ r) hr
  have hcycle : ∀ a b : Point P.count, C.kind a.1 = .lake → P.turnPoint.SameCycle a b →
      R (pointGap hQ b) = R (pointGap hQ a) := fun a b ha e => by
    obtain ⟨n, rfl⟩ := e.exists_nat_pow_eq
    suffices C.kind ((P.turnPoint ^ n) a).1 = .lake ∧
        R (pointGap hQ ((P.turnPoint ^ n) a)) = R (pointGap hQ a) from this.2
    clear e
    induction n with
    | zero => exact ⟨ha, rfl⟩
    | succ n ih =>
      have hm : C.kind (P.matePoint ((P.turnPoint ^ n) a)).1 = .lake := by
        rw [fst_matePoint]
        exact hsep _ ih.1
      rw [pow_succ', Perm.mul_apply, turnPoint_apply]
      exact ⟨(P.kind_arc _).trans hm, (harc _ hm).trans ((hmate _ ih.1).trans ih.2)⟩
  rcases hP.sameCycle_turnPoint_or hp hq with e | e
  · exact hcycle _ _ hp e
  · exact (hcycle _ _ (by rw [fst_matePoint]; exact hsep _ hp) e).trans (hmate _ hp)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
