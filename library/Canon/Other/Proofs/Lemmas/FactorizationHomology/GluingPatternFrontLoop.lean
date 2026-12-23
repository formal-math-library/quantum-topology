import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSquare

/-!
# The crossing of a band by the first point of a standard family

The first point of a standard family goes round a handle while the others wait to the right of all
bands: at both ends of the crossing it is the first of the family, so the crossing between the
canonical paths of its ends is a loop at the standard family.

## Main definitions

* `Canon.GluingPattern.frontBystanders`: places to the right of all bands.
* `Canon.GluingPattern.frontLoop`: the loop of the first point round a handle.

## Main results

* `Canon.GluingPattern.order_crossingFamily_front`: the crossing point is first at both ends.
-/

open Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The places `4 n + i + I`, to the right of all bands. -/
def frontBystanders (n r : ℕ) (i : Fin (r + 1)) : ℂ :=
  ((4 * n + i : ℕ) : ℂ) + Complex.I

theorem isBystander_frontBystanders (n r : ℕ) :
    IsBystander (0 : Fin (r + 1)) (frontBystanders n r) := by
  refine ⟨fun i _ j _ h => Fin.ext ?_, fun i _ => by simp [frontBystanders]⟩
  simpa [frontBystanders] using h

theorem re_position_bandMiddle_lt (a : Fin n) (s : I) :
    (P.position (P.bandMap (a, bandMiddle s))).re < 4 * n := by
  rw [← slidePoint_one ⟨1 / 2, by norm_num, by norm_num⟩ s, position_slidePoint]
  obtain ⟨-, h⟩ := P.column_mem (a, climbSide s) (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  have hp : ((P.place (a, climbSide s) : ℕ) : ℝ) + 1 ≤ (2 * n : ℕ) := by
    exact_mod_cast (P.place (a, climbSide s)).2
  push_cast at hp
  simp only [slideOffset_one, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one,
    sub_zero, add_zero]
  linarith

/-- With the others to the right of all bands, the crossing point is the first of the family. -/
theorem order_crossingFamily_front (a : Fin n) (s : I) :
    P.order (P.crossingFamily a (isBystander_frontBystanders n r) s) = 1 := by
  refine P.order_eq_iff.2 fun i j hij => ?_
  simp only [Equiv.Perm.coe_one, Function.comp_apply, id, key]
  refine lexKey_lt_lexKey.2 (.inl ?_)
  have hj : j ≠ 0 := (Fin.pos_iff_ne_zero).1 ((Fin.zero_le i).trans_lt hij)
  rw [P.position_crossingFamily_of_ne a _ s hj]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [point_crossingFamily_self]
    refine (P.re_position_bandMiddle_lt a s).trans_le ?_
    simp [frontBystanders]
  · rw [P.position_crossingFamily_of_ne a _ s hi]
    simpa [frontBystanders] using hij

/-- The loop of the first point of a standard family round the handle `a`: the canonical path from
the standard family to the bottom of the band, the crossing and the canonical path back. -/
def frontLoop (a : Fin n) (r : ℕ) :
    Path (P.standardFamily (1 : Equiv.Perm (Fin (r + 1)))) (P.standardFamily 1) :=
  (((P.canonicalPath _).symm.trans
      (P.crossingPath a (isBystander_frontBystanders n r))).trans (P.canonicalPath _)).cast
    (congrArg P.standardFamily (P.order_crossingFamily_front a 0)).symm
    (congrArg P.standardFamily (P.order_crossingFamily_front a 1)).symm

end Canon.GluingPattern

end
