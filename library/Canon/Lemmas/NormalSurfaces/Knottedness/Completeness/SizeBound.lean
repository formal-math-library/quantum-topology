/-
Stages that stay of bounded size along a hierarchy.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PurgeDescent
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Measure
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Good
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Bounded stages

The pieces of old plates are no core cells, so the darts of a stage are not bounded by its
potential.  Their numbers are bounded by polynomials in the steps made and a bound on the
potential of the start.  A measure that is polynomial in this bound falls in each step, so its
fall serves as the count of the steps: along a hierarchy the stages stay good, their core cells
small, their potential below the bound of the start and their size polynomial in it.

## Main definitions

* `PatternedComplex.IsBoundedStage`: the invariant of a hierarchy.

## Main results

* `PatternedComplex.IsSmallStage.isBoundedStage`: small stages are bounded by their potential.
* `PatternedComplex.IsBoundedStage.size_le_eval`: bounded stages are of polynomial size.
* `PatternedComplex.IsBoundedStage.of_isPurgedBy`: a step keeps stages bounded.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Polynomial

open scoped Classical

variable {C C' : PatternedComplex}

/-- Cutting and purging keep the core cells small and do not raise the potential. -/
theorem IsGoodStage.weight_le_and_stagePotential_le (hG : C.IsGoodStage) {P : C.Pattern}
    (hP : P.IsNormal) (hw : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120)
    {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
    (h : (C.cut P).IsPurgedBy V rs C') :
    (∀ e, C'.IsCore e → weight (cellDarts e) ≤ 120) ∧ C'.stagePotential ≤ C.stagePotential := by
  have hX : ∀ d, (C.cut P).IsCore d → weight (cellDarts d) ≤ 120 := fun d hd => by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have hu := hw _ (hP.isCore_origin hG.spherical hG.capped hG.bridgeless hd)
    exact (hP.weight_cut_le hG.spherical hG.capped hG.bridgeless hu).trans hu
  obtain ⟨hw', hle, -⟩ := h.stagePotential_le_and (hG.spherical.cut (P := P)) hX
  exact ⟨hw', hle.trans
    (hP.isDescent_origin hG.spherical hG.capped hG.bridgeless hw).stagePotential_le_and.1⟩

/-- A stage of a hierarchy whose start has potential at most `b`, for a measure `Φ` that is at
most `m` of `b` at the start and falls in every step. -/
structure IsBoundedStage (Φ : PatternedComplex → ℕ) (m : ℕ[X]) (b : ℕ)
    (C : PatternedComplex) : Prop where
  /-- The stage is good. -/
  good : C.IsGoodStage
  /-- Core cells are small. -/
  weight_le : ∀ d, C.IsCore d → weight (cellDarts d) ≤ 120
  /-- The potential is below that of the start. -/
  potential_le : C.stagePotential ≤ b
  /-- The measure is at most that allowed at the start. -/
  measure_le : Φ C ≤ m.eval b
  /-- The pieces are bounded for the steps that the fall of the measure allows. -/
  pieces : C.HasBoundedPieces (m.eval b - Φ C) b

variable {Φ : PatternedComplex → ℕ} {m : ℕ[X]} {b : ℕ}

/-- A good small stage without pieces is bounded by a bound on its potential. -/
theorem IsSmallStage.isBoundedStage (hS : C.IsSmallStage) (hG : C.IsGoodStage)
    (hcore : ∀ d, C.IsCore d) (hb : C.stagePotential ≤ b) (hΦ : Φ C ≤ m.eval b) :
    C.IsBoundedStage Φ m b :=
  ⟨hG, hS.weight_le, hb, hΦ, (hasBoundedPieces_zero hcore b).mono (Nat.zero_le _)⟩

/-- **Bounded stages are of polynomial size.** -/
theorem IsBoundedStage.size_le_eval (h : C.IsBoundedStage Φ m b) :
    C.size ≤ (Polynomial.C 120 * X + Polynomial.C 49 *
      (m * (Polynomial.C 1000000 * (Polynomial.C potentialBase * X + 1)) + 1) ^ 3).eval b := by
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  refine (h.pieces.size_le h.weight_le h.potential_le).trans ?_
  simp only [pieceUnit]
  gcongr
  exact Nat.sub_le _ _

/-- **A step keeps stages bounded**, when it keeps them good, lowers the measure and adds no more
pieces than one step allows. -/
theorem IsBoundedStage.of_isPurgedBy (h : C.IsBoundedStage Φ m b) {P : C.Pattern}
    (hP : P.IsNormal) {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
    (hpurge : (C.cut P).IsPurgedBy V rs C') (hgood : C'.IsGoodStage) (hΦ : Φ C' < Φ C)
    (hstep : ∀ k, C.HasBoundedPieces k b → C'.HasBoundedPieces (k + 1) b) :
    C'.IsBoundedStage Φ m b := by
  obtain ⟨hw, hle⟩ := h.good.weight_le_and_stagePotential_le hP h.weight_le hpurge
  have := h.measure_le
  exact ⟨hgood, hw, hle.trans h.potential_le, by omega,
    (hstep _ h.pieces).mono (by omega)⟩

end NormalSurfaces.Knottedness.PatternedComplex
