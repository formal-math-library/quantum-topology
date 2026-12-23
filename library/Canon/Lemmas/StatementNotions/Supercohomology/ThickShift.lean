import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.PentagonSides
import Canon.Lemmas.StatementNotions.Supercohomology.ThickAction
import Canon.Lemmas.StatementNotions.Supercohomology.ThickValue

/-!
# The values of shifted thick cells

A cocycle of degree one acts on thick cells.  Their phases change by fourth roots of unity, and the
cocycle is added to the trivialisation of the Majorana layer of their values.

## Main results

* `StatementNotions.ThickCell.value_act`: this statement.
-/

open CategoryTheory HigherFusion

noncomputable section

namespace StatementNotions

open Supercocycle Supersimplex
open FurtherProofs.EmergentFermions

theorem root_neg (k : ZMod 8) : root (-k) = (root k)⁻¹ := by
  rw [← zero_sub, root_sub, root_zero, one_div]

theorem bitPhase_neg_I (b c : ZMod 2) :
    bitPhase (-Complex.I) b c = (root (-(2 * lift (b * c))) : ℂˣ) := by
  rw [bitPhase]
  split_ifs with h
  · simp [h, lift, root_zero]
  · have h : b * c = 1 := (bit_cases _).resolve_left h
    rw [root_neg, h, ← imaginaryUnit_pow_val]
    simp [ZMod.val_one, imaginaryUnit]

section

variable {ι : Type} (z u : ι → ι → ZMod 2) (x : ι → ι → ι → ι → ZMod 2) (a b c d e : ι)

/-- The factor of the phases of shifted cells is a fourth root of unity. -/
theorem root_shiftRoot : (root (-shiftRoot z u x a b c d e) : ℂˣ) *
      bitPhase (-Complex.I) (z d e * twist u b c d) (twist u a b d) =
    bitPhase (-Complex.I) (z d e * twist u a b c) (twist u a c d) *
      sign (z d e * twist u b c d * (z d e * twist u a b d + x a b d e) +
        z d e * ((twist u a b c + twist u a c d) * x a b c d) + z d e * (twist u a b c * u c d) +
        z c e * twist u a b c * (z d e * twist u a c d + x a c d e)) := by
  rw [bitPhase_neg_I, bitPhase_neg_I, sign_eq_root, ← Units.val_mul, ← Units.val_mul, ← root_add,
    ← root_add]
  refine congrArg (fun k => ((root k : ℂˣ) : ℂ)) ?_
  have h8 : (8 : ZMod 8) = 0 := rfl
  have hq : z d e * z d e = z d e := by
    obtain h | h := bit_cases (z d e) <;> rw [h] <;> rfl
  have hE : z d e * twist u b c d * (z d e * twist u a b d + x a b d e) +
      z d e * ((twist u a b c + twist u a c d) * x a b c d) + z d e * (twist u a b c * u c d) +
      z c e * twist u a b c * (z d e * twist u a c d + x a c d e) =
    z c e * twist u a b c * (x a c d e + z d e * twist u a c d) +
      z d e * (twist u a b c + twist u a c d) * x a b c d + z d e * twist u a b d * twist u b c d +
      z d e * twist u b c d * x a b d e + z d e * twist u a b c * u c d := by
    linear_combination twist u b c d * twist u a b d * hq
  rw [shiftRoot, hE]
  linear_combination -lift (z c e * twist u a b c * (x a c d e + z d e * twist u a c d) +
    z d e * (twist u a b c + twist u a c d) * x a b c d + z d e * twist u a b d * twist u b c d +
    z d e * twist u b c d * x a b d e + z d e * twist u a b c * u c d) * h8

end

namespace ThickCell

variable {n : SimplexCategoryᵒᵖ} {X : PassageContext (-Complex.I) n} (z : Shifts n)
  (x : ThickCell X)

/-- The phases of a shifted thick cell. -/
theorem phase_act (a b c d e : Fin (n.unop.len + 1)) : (x.act z).cocycle.phase a b c d e =
    x.cocycle.phase a b c d e * root (shiftRoot z.1 x.degree x.even.parity a b c d e) := by
  have h := (EvenCells.threeSides_eq_twoSides_iff (x.even.act X.passage z.2) X.base.2.1 a b c d e
    _).1 (x.even.threeSides_act X.passage a b c d e z.2 (neg_ne_zero.2 Complex.I_ne_zero)
      (root_shiftRoot z.1 x.degree x.even.parity a b c d e)
        (x.even.threeSides_eq_twoSides X.base.2.1 a b c d e))
  rw [← Units.val_mul] at h
  refine (congrArg (·⁻¹) (Units.ext h)).trans ?_
  rw [root_neg, mul_inv, inv_inv, mul_comm]
  rfl

/-- **The value of a shifted thick cell.** -/
theorem value_act : (x.act z).value = x.value.shift z := by
  have hd : (x.act z).degree = fun a b => x.degree a b + z.1 a b :=
    funext fun a => funext fun b => (x.even.degree_act z.2 a b).trans (add_comm _ _)
  refine TrivialisedCocycle.ext ?_ (funext fun a => funext fun b => ?_)
  · refine (congrArg (GuWenCocycle.toSupersimplex _ _) hd).trans
      (GuWenCocycle.toSupersimplex_shift z.2 (fun a b c d => ?_) (x.phase_act z))
    refine (x.even.parity_act X.passage z.2 a b c d).trans ((add_comm _ _).trans ?_)
    exact congrArg (_ + ·) ((mul_comm _ _).trans
      (congrArg (· * _) (x.even.degree_mul X.passage a b c)))
  · refine (congrArg (fun u : _ → _ → ZMod 2 => _ + u a b) hd).trans ?_
    exact (add_assoc _ _ _).symm

end ThickCell

end StatementNotions
