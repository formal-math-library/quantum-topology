/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.MatrixFactorization.Equivariant.Group
import Canon.OblomkovRozansky.FreeHilbertLocal

/-!
# The factor by which a chart minor changes

The factor by which the chart minor of a tuple of words changes is multiplicative in the group and
trivial on the root subgroups.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

theorem chartWeight_mul (w : Fin n → List (Fin 2)) (g h : EquivGroup Unit n 1) :
    chartWeight w (g * h) = chartWeight w g * chartWeight w h := by
  have hp : pairFactor (g * h) = fun a => pairFactor g a * pairFactor h a := funext fun a => by
    fin_cases a <;> simp [pairFactor, mul_pow]
    · ring
    · ring
  have hb : ∀ r, (matrixPart (g * h) : Matrix (Fin n) (Fin n) ℂ) r r =
      (matrixPart g : Matrix (Fin n) (Fin n) ℂ) r r *
        (matrixPart h : Matrix (Fin n) (Fin n) ℂ) r r :=
    borel_diag_mul (g.2.1 0) (h.2.1 0)
  have hl : ((g * h).2.2.1 : ℂ) = (g.2.2.1 : ℂ) * h.2.2.1 := rfl
  simp only [chartWeight, hp, hb, hl, List.prod_map_mul, Finset.prod_mul_distrib]
  ring

theorem chartWeight_rootSubgroup (w : Fin n → List (Fin 2)) (a : Root n 1) (t : ℂ) :
    chartWeight w (rootSubgroup a t) = 1 := by
  have hp : pairFactor (rootSubgroup (G := Unit) a t) = fun _ => 1 := funext fun b => by
    fin_cases b <;> simp [pairFactor, rootSubgroup]
  have hd : ∀ r, (matrixPart (rootSubgroup (G := Unit) a t) : Matrix (Fin n) (Fin n) ℂ) r r = 1 :=
    fun r => by
      have hne : ¬(a.row = r ∧ a.col = r) := fun e => a.row_lt_col.ne (e.1.trans e.2.symm)
      have hc : a.copy = 0 := Subsingleton.elim _ _
      simp [matrixPart, rootSubgroup, hc, Matrix.transvection, hne]
  have hl : ((rootSubgroup (G := Unit) a t).2.2.1 : ℂ) = 1 := rfl
  simp [chartWeight, hp, hd, hl, List.map_const']

theorem chartWeight_one (w : Fin n → List (Fin 2)) : chartWeight w 1 = 1 := by
  have h := chartWeight_mul_inv w 1
  have h' := chartWeight_mul w 1 1
  rw [inv_one] at h
  rw [mul_one, h] at h'
  exact h'

/-- The function of an intersection of charts is semi-invariant. -/
theorem evalAt_smul_coverFunction (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1)
    (p : FreeTriple n) :
    evalAt (h • p) (coverFunction J) = coverWeight J h * evalAt p (coverFunction J) := by
  simp only [map_prod, coverWeight, ← Finset.prod_mul_distrib, evalAt_smul_chartMinor]

end OblomkovRozansky
