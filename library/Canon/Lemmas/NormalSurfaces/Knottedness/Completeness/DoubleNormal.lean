/-
The double of a normal surface is normal.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double
import Canon.Lemmas.NormalSurfaces.Knottedness.TwoInvolutions
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# The double of a normal surface

A curve of the double lies over a curve of the surface and runs along one side of it, so it
crosses the same edges, each once.

## Main results

* `Pattern.IsDouble.isNormal`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P Q : C.Pattern}

/-- **The double of a normal surface is normal.** -/
theorem IsDouble.isNormal (h : Q.IsDouble P) (hP : P.IsNormal) : Q.IsNormal := by
  let half : Point Q.count → Point P.count := fun q =>
    ⟨q.1, ⟨q.2.1 / 2, by have := q.2.2; have := h.count q.1; omega⟩⟩
  let rep : Point Q.count → Point P.count := fun q =>
    if q.2.1 % 2 = 0 then half q else P.arc (half q)
  have hl : ∀ p, half (h.lower p) = p ∧ rep (h.lower p) = p := fun p => by
    have e : half (h.lower p) = p := Point.ext_val rfl (show 2 * p.2.1 / 2 = p.2.1 by omega)
    exact ⟨e, by simp only [rep]; rw [if_pos (by simp [IsDouble.lower]), e]⟩
  have hu : ∀ p, half (h.upper p) = p ∧ rep (h.upper p) = P.arc p := fun p => by
    have e : half (h.upper p) = p :=
      Point.ext_val rfl (show (2 * p.2.1 + 1) / 2 = p.2.1 by omega)
    exact ⟨e, by simp only [rep]; rw [if_neg (by simp [IsDouble.upper]), e]⟩
  have harc : ∀ q, half (Q.arc q) = P.arc (half q) ∧ rep (Q.arc q) = rep q := fun q => by
    rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · rw [h.arc_lower]
      exact ⟨(hu _).1.trans (congrArg P.arc (hl p).1.symm),
        (hu _).2.trans ((P.arc_arc p).trans (hl p).2.symm)⟩
    · rw [h.arc_upper]
      exact ⟨(hl _).1.trans (congrArg P.arc (hu p).1.symm), (hl _).2.trans (hu p).2.symm⟩
  have hflip : ∀ q, half (Q.flipPoint q) = P.flipPoint (half q) ∧
      (P.flipPoint * P.arc).SameCycle (rep q) (rep (Q.flipPoint q)) := fun q => by
    rcases h.eq_lower_or_upper q with ⟨p, rfl | rfl⟩
    · rw [h.flipPoint_lower, (hu _).2, (hl p).2]
      refine ⟨(hu _).1.trans (congrArg P.flipPoint (hl p).1.symm), Perm.SameCycle.symm ⟨1, ?_⟩⟩
      rw [zpow_one, Perm.mul_apply, P.arc_arc, P.flipPoint_flipPoint]
    · rw [h.flipPoint_upper, (hl _).2, (hu p).2]
      refine ⟨(hl _).1.trans (congrArg P.flipPoint (hu p).1.symm), ⟨1, ?_⟩⟩
      rw [zpow_one, Perm.mul_apply, P.arc_arc]
  have hrep : ∀ {q r}, Q.SameCurve q r →
      (P.flipPoint * P.arc).SameCycle (rep q) (rep r) := fun {q r} hqr =>
    circleSetoid_le (r := (Perm.SameCycle.setoid (P.flipPoint * P.arc)).comap rep)
      (fun x => show Perm.SameCycle _ (rep x) (rep (Q.arc x)) by rw [(harc x).2])
      (fun x => (hflip x).2) hqr
  have hhalf : ∀ {q r}, Q.SameCurve q r → P.SameCurve (half q) (half r) := fun {q r} hqr =>
    circleSetoid_le (r := (circleSetoid P.arc P.flipPoint).comap half)
      (fun x => show P.SameCurve (half x) (half (Q.arc x)) by
        rw [(harc x).1]; exact P.sameCurve_arc _)
      (fun x => show P.SameCurve (half x) (half (Q.flipPoint x)) by
        rw [(hflip x).1]; exact P.sameCurve_flipPoint _) hqr
  have hcross : ∀ q, Q.curveDarts q = P.curveDarts (half q) := fun q => Finset.ext fun d => by
    simp only [curveDarts, Finset.mem_filter, Finset.mem_univ, true_and, Crosses]
    refine ⟨fun ⟨i, hi⟩ => ⟨_, hhalf hi⟩, fun ⟨i, hi⟩ => ?_⟩
    have hsemi : Function.Semiconj half (Q.flipPoint ∘ Q.arc) (P.flipPoint ∘ P.arc) := fun x =>
      (hflip _).1.trans (congrArg P.flipPoint (harc x).1)
    obtain ⟨r, hr, hrd⟩ : ∃ r, Q.SameCurve q r ∧ half r = ⟨d, i⟩ := by
      obtain ⟨k, hk | hk⟩ := exists_iterate_of_circleSetoid P.arc_arc P.flipPoint_flipPoint hi
      · exact ⟨_, circleSetoid_iterate k q, ((hsemi.iterate_right k) q).trans hk.symm⟩
      · refine ⟨_, (Q.sameCurve_arc q).trans (circleSetoid_iterate k (Q.arc q)),
          ((hsemi.iterate_right k) _).trans ?_⟩
        rw [(harc q).1, ← hk]
    obtain ⟨e, j⟩ := r
    obtain rfl : e = d := congrArg (fun p : Point P.count => p.1) hrd
    exact ⟨j, hr⟩
  refine ⟨fun d i j hij => ?_, fun q => hcross q ▸ hP.isNormalCrossing (half q)⟩
  have hdiv : i.1 / 2 = j.1 / 2 := congrArg Fin.val (hP.edge_once d _ _ (hhalf hij))
  by_contra hne
  have hne' : i.1 % 2 ≠ j.1 % 2 := fun e => hne (Fin.ext (by omega))
  have hd := hrep hij
  have hsame : half ⟨d, i⟩ = half ⟨d, j⟩ := Point.ext_val rfl hdiv
  simp only [rep] at hd
  have hno := not_sameCycle_alpha P.arc_arc P.arc_ne P.flipPoint_flipPoint P.flipPoint_ne
    (half ⟨d, i⟩)
  split_ifs at hd with h₁ h₂ h₂
  · omega
  · exact hno (hsame ▸ hd)
  · exact hno (hsame ▸ hd.symm)
  · omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
