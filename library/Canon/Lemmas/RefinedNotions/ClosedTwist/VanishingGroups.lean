/-
A plus group over the integers that vanishes takes the hat group modulo two with it.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction

/-!
# Vanishing groups

If the plus homology of a complex over the integers is zero, so is that of its reduction modulo two,
because a cycle modulo two is the reduction of a cycle.  Then the hat homology is zero by the exact
triangle of the flavours.

## Main results

* `RefinedNotions.ClosedTwist.subsingleton_plus_of_reduces`: reduction modulo two.
* `RefinedNotions.ClosedTwist.subsingleton_hat_of_plus`: the hat group.
-/

open HeegaardFloer FloerAnalysis ContactCurves.CobordismReduction
open HeegaardFloer.PolynomialHomology HeegaardFloer.AnalyticDiagram
open FurtherProofs.ContactClass
open scoped Polynomial

namespace RefinedNotions.ClosedTwist

variable {G : Type*} [Finite G]

/-- **The plus group modulo two** vanishes with that over the integers. -/
theorem subsingleton_plus_of_reduces {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}
    (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (h : Subsingleton (levelHomology c Flavour.plus.levels)) :
    Subsingleton (levelHomology c₂ Flavour.plus.levels) := by
  have hcomm := (FlavourLevels.commute_hat_plus (R := ℤ) hneg).2
  have hcomm₂ := (FlavourLevels.commute_hat_plus (R := ZMod 2) (c := c₂) fun x y n hn => by
    rw [← hc, hneg x y n hn, Int.cast_zero]).2
  have key : ∀ v, levelDifferential c Flavour.plus.levels v = 0 →
      v ∈ LinearMap.range (levelDifferential c Flavour.plus.levels) := fun v hv =>
    (cycleClass_eq_zero hcomm (hv := hv)).1 (h.elim _ _)
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq hcomm₂ u
  obtain ⟨u, rfl⟩ : ∃ u', mapTwo _ u' = u :=
    ⟨u.mapRange (fun z => (z.val : ℤ)) (by simp), Finsupp.ext fun p => by simp⟩
  -- the boundary of a chain over the cycle is twice a boundary
  rw [← mapTwo_levelDifferential_plus hc hneg] at hu
  obtain ⟨t, ht⟩ := exists_eq_two_smul hu
  obtain ⟨s, rfl⟩ := key t <| by
    have h2 := LinearMap.congr_fun hsq u
    rw [LinearMap.comp_apply, ht, map_smul, LinearMap.zero_apply] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  obtain ⟨b, hb⟩ := key (u - (2 : ℤ) • s) (by rw [map_sub, map_smul, ht, sub_self])
  refine (cycleClass_eq_zero hcomm₂).2 ⟨mapTwo _ b, ?_⟩
  rw [← mapTwo_levelDifferential_plus hc hneg, hb]
  refine Finsupp.ext fun p => ?_
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- **The hat group** vanishes with the plus group. -/
theorem subsingleton_hat_of_plus {R : Type*} [CommRing R] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (h : Subsingleton (levelHomology c Flavour.plus.levels)) :
    Subsingleton (levelHomology c Flavour.hat.levels) := by
  obtain ⟨i, k, -, -, hi⟩ := FlavourLevels.exists_exact_hat_plus hneg hsq
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨w, rfl⟩ := (hi v).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim w 0, map_zero]

end RefinedNotions.ClosedTwist
