import Canon.Lemmas.Braid.Combing.PositiveOrder
import Canon.Lemmas.Braid.PositiveSubmonoid

/-!
# Positive pure braids are greater than the identity

Along the combing order, a positive pure braid other than the identity is greater than the
identity.  By induction on the number of strands one may suppose that the braid left when the
last strand is forgotten is trivial.  Then the exponents of the factor of the last strand are
natural numbers that vanish only together with the exponent sum, so the first one that is not
zero is positive and decides the Magnus comparison at the degree one.

## Main results

* `StandardForms.PureBraidOrder.combedLT_one_of_positive`: the identity comes first.
-/

namespace StandardForms.PureBraidOrder

open Braid BraidGroup Combing
open Braid.PureBraidGroup (strandHom)

/-- The identity precedes every other positive pure braid in the combing order. -/
theorem combedLT_one_of_positive (m : ℕ) (β : ↥(PureBraidGroup m))
    (hβ : (β : BraidGroup m) ∈ positiveSubmonoid m) (hne : β ≠ 1) :
    CombedLT magnusOrd 1 β := by
  induction m with
  | zero =>
    have : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (by omega)
    exact absurd (Subsingleton.elim β 1) hne
  | succ m ih =>
    obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
    have hr : (r : BraidGroup m) ∈ positiveSubmonoid m := by
      simpa only [combing_inclSucc_mul_strandHom] using combing_right_mem_positiveSubmonoid hβ
    rw [show (1 : ↥(PureBraidGroup (m + 1))) = PureBraidGroup.inclSucc m 1 *
      strandHom (m + 1) (Fin.last m) (1 : FreeGroup (Fin m)) by simp,
      combedLT_inclSucc_mul_iff]
    by_cases hr1 : r = 1
    · subst hr1
      have hnn := letterExp_nonneg_of_positive (r := 1) hβ
      by_cases hall : ∀ i, letterExp i u = 1
      · exfalso
        apply hne
        refine Subtype.ext (eq_one_of_mem_of_exponentSum_eq_one hβ ?_)
        rw [map_one, one_mul, PureBraidGroup.strandHom_last, exponentSum_freeToBraid]
        exact Finset.prod_eq_one fun i _ => by rw [hall i, one_pow]
      · push Not at hall
        obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | letterExp i u ≠ 1} hall
        refine Or.inr ⟨rfl, magnusOrd_of_letterExp_lt i ?_ fun j hj => ?_⟩
        · rw [map_one, toAdd_one]
          exact lt_of_le_of_ne (hnn i) fun h => hi (toAdd_eq_zero.mp h.symm)
        · rw [map_one]
          by_contra h
          exact hmin j (Ne.symm h) hj
    · exact Or.inl (ih r hr hr1)

end StandardForms.PureBraidOrder
