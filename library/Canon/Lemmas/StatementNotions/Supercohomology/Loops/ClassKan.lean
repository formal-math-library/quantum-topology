import Canon.Lemmas.SSet.NormalisedLifts
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.TotalFillers

/-!
# The families of supercohomology cocycles up to translations form a Kan complex

A class of families of cocycles has exactly one member whose cocycle at a given vertex is zero, so
horns of classes lift to horns of families.

## Main results

* `StatementNotions.TotalSimplex.exists_mk_eq`: every class has a normalised member.
* `StatementNotions.TotalSimplex.eq_of_mk_eq`: it has only one.
* `StatementNotions.kanComplex_classSpace`: the classes form a Kan complex.
-/

open CategoryTheory Simplicial

namespace StatementNotions

open Supercocycle Supersimplex

namespace TotalSimplex

variable {ι : Type}

/-- Every class of families has a member whose cocycle at a given vertex is zero. -/
theorem exists_mk_eq (c : Class ι) (k : ι) :
    ∃ x : TotalSimplex ι, (⟦x⟧ : Class ι) = c ∧ x.cocycle k = zeroWith x.parity := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  let y := inverse (x.cocycle k)
  have h : x.parity = y.parity := (x.parity_cocycle k).symm
  let w := (smul y x h).cocycle k
  have hm : w.majorana = 0 :=
    funext fun a => funext fun b => funext fun c => CharTwo.add_self_eq_zero _
  have hf : w.fermion = 0 := by
    have h1 (u v : ZMod 2) : u + v + u + v = 0 := by
      revert u v
      decide
    exact funext fun a => funext fun b => funext fun c => funext fun d => h1 _ _
  have hu (a b c d e f) : phaseBoundary w.phase⁻¹ a b c d e f = 1 := by
    rw [← inv_one, ← phaseBoundary_eq_one hm hf a b c d e f]
    simp only [phaseBoundary, Pi.inv_apply, div_eq_mul_inv, mul_inv, inv_inv]
  refine ⟨smul (y.scale w.phase⁻¹ hu) x h, mk_smul _ _ _, ?_⟩
  rw [smul_scale]
  refine Supersimplex.ext rfl hm hf ?_
  funext a b c d e
  exact mul_inv_cancel _

/-- A class of families has only one member whose cocycle at a given vertex is zero. -/
theorem eq_of_mk_eq {x x' : TotalSimplex ι} (h : (⟦x⟧ : Class ι) = ⟦x'⟧) {k : ι}
    (hx : x.cocycle k = zeroWith x.parity) (hx' : x'.cocycle k = zeroWith x'.parity) : x = x' := by
  obtain ⟨y, hy, rfl⟩ := exists_smul_eq h
  have hm : y.majorana = 0 := by
    funext a b c
    have h1 := congrArg (fun z : Supersimplex ι => z.majorana a b c) hx'
    simpa [smul, Supersimplex.scale, stack, hx, zeroWith, zero] using h1
  have hf : y.fermion = 0 := by
    funext a b c d
    have h1 := congrArg (fun z : Supersimplex ι => z.fermion a b c d) hx'
    simpa [smul, Supersimplex.scale, stack, hx, hm, zeroWith, zero, cupOne] using h1
  rw [smul_eq_scale y x hy hm hf] at hx' ⊢
  refine TotalSimplex.ext rfl (funext fun l => Supersimplex.ext rfl rfl rfl ?_)
  funext a b c d e
  have h1 := congrArg (fun z : Supersimplex ι => z.phase a b c d e) hx'
  simp only [scale, Supersimplex.scale, hx] at h1 ⊢
  rw [mul_eq_left.1 h1, mul_one]

/-- Pullbacks of normalised families are normalised. -/
theorem cocycle_pullback_eq_zeroWith {κ : Type} {φ : κ → ι} {x : TotalSimplex ι} {s : κ}
    (h : x.cocycle (φ s) = zeroWith x.parity) :
    (pullback φ x).cocycle s = zeroWith (pullback φ x).parity :=
  congrArg (Supersimplex.pullback φ) h

end TotalSimplex

open TotalSimplex

/-- **The families of cocycles up to translations form a Kan complex.** -/
theorem kanComplex_classSpace : SSet.KanComplex classSpace.X :=
  have := SSet.kanComplex_of_trivialFibrations_toUnit trivialFibrations_toUnit_totalSpace
  SSet.kanComplex_of_normalised toClassSpace.hom
    (fun {n} (x : TotalSimplex (Fin (n + 1))) k => x.cocycle k = zeroWith x.parity)
    exists_mk_eq (fun h => eq_of_mk_eq h) cocycle_pullback_eq_zeroWith

end StatementNotions
