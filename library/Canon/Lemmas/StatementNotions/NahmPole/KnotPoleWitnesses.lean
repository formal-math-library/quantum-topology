/-
Witnesses of knot poles for SU(2): the principal triple, the labels and their model solutions.
-/
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Gauge.PrincipalTriple
import Canon.Lemmas.Gauge.NahmPole.HalfSpacePole
import Canon.Lemmas.StatementNotions.NahmPole.ChargeOneKnot
import Canon.Lemmas.StatementNotions.NahmPole.DiagonalTriple
import Canon.Lemmas.StatementNotions.NahmPole.SU2Knot
import Canon.Lemmas.StatementNotions.NahmPole.TripleKnot

/-!
# Knot poles of `SU(2)`: triple, labels and model solutions

The even natural multiples of the first element of the diagonal triple of `SU(2)` are labels and
each has the closed form as a model solution, which for the label zero is the Nahm pole.

## Main results

* `KapustinWitten.KnotPoleWitnesses.isKnotLabel_two_mul`
* `KapustinWitten.KnotPoleWitnesses.isModelKnotSolution_su2Knot`
-/

noncomputable section

namespace KapustinWitten.KnotPoleWitnesses

open Set Filter Module SU2Rep SU2Knot
open scoped Matrix Matrix.Norms.Frobenius Topology ContDiff Manifold Bundle

/-- The exponential of a multiple of `t₀`. -/
theorem exp_smul_diagonalTriple (x : ℝ) :
    NormedSpace.exp ((2 * Real.pi) • (x • diagonalTriple 0)) =
      !![Complex.exp (x * Real.pi * Complex.I), 0;
        0, Complex.exp (-(x * Real.pi * Complex.I))] := by
  have e : (2 * Real.pi) • (x • diagonalTriple 0) =
      Matrix.diagonal ![(x * Real.pi * Complex.I : ℂ), -(x * Real.pi * Complex.I)] := by
    rw [diagonalTriple_eq.1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
  rw [e, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

theorem diagonalTriple_zero_ne_zero : diagonalTriple 0 ≠ 0 := fun h => by
  simpa [diagonalTriple_eq.1] using congrFun (congrFun h 0) 0

/-- The even natural multiples of `t₀` are labels. -/
theorem isKnotLabel_two_mul (k : ℕ) :
    IsKnotLabel (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      (((2 * k : ℕ) : ℝ) • diagonalTriple 0) := by
  refine (TripleKnot.isKnotLabel_smul_iff isPrincipalTriple_diagonalTriple
    diagonalTriple_zero_ne_zero).2 ⟨Nat.cast_nonneg _, ?_⟩
  have hk : Complex.exp (((2 * k : ℕ) : ℝ) * Real.pi * Complex.I) = 1 :=
    Complex.exp_eq_one_iff.2 ⟨k, by push_cast; ring⟩
  rw [exp_smul_diagonalTriple, Complex.exp_neg, hk, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For every even natural number the closed form is a model solution. -/
theorem isModelKnotSolution_su2Knot {m : ℕ} (hm : Even m) :
    IsModelKnotSolution (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      ((m : ℝ) • diagonalTriple 0) (su2KnotA 1 m) (su2KnotPhi 1 m) := by
  have hH : IsKnotLabel (Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      ((m : ℝ) • diagonalTriple 0) := by
    obtain ⟨k, hk⟩ := hm
    rw [show m = 2 * k by omega]
    exact isKnotLabel_two_mul k
  exact TripleKnot.isModelKnotSolution_congr
    (fun z _ => funext fun μ =>
      (TripleKnot.tripleMap_diagonalTriple_of_mem (TripleKnot.su2Knot_mem 1 m z μ).1).symm)
    (fun z _ => funext fun μ =>
      (TripleKnot.tripleMap_diagonalTriple_of_mem (TripleKnot.su2Knot_mem 1 m z μ).2).symm)
    (TripleKnot.isModelKnotSolution_map isPrincipalTriple_diagonalTriple m hH)

/-- For the label zero the closed form is the pole. -/
theorem su2Knot_zero (z : Coord) :
    su2KnotA 1 0 z = 0 ∧ su2KnotPhi 1 0 z = HalfSpace.poleComponents diagonalTriple z := by
  have hP : knotP 1 0 z = z 3 := by simp [knotP]
  have hq : ∀ μ, dq 1 0 z μ = ey μ / z 3 := fun μ => by
    simp [dq, dP, hP]
  have hw : knotW 1 0 z = ((z 3)⁻¹ : ℝ) := by simp [knotW, hP]
  constructor <;> funext μ <;> fin_cases μ <;>
    simp [su2KnotA, su2KnotPhi, su2KnotJet, HalfSpace.poleComponents, Fin.snoc, Fin.castLT,
      hq, hw, ey, diagonalTriple] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Mat, Complex.ext_iff] <;> ring_nf

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- **The Nahm pole is the model solution of the trivial label**, in every group. -/
theorem isModelKnotSolution_zero (ht : Gauge.IsPrincipalTriple G t) :
    IsModelKnotSolution G t 0 0 (HalfSpace.poleComponents t) := by
  have hH : IsKnotLabel G t (((0 : ℕ) : ℝ) • t 0) := by
    refine ⟨by simp, by simp, by simp, fun X _ hX _ m hm => ?_⟩
    have : ((m : ℂ) * Complex.I) • X = 0 := by simpa using hm.symm
    have h0 := (smul_eq_zero.1 this).resolve_right hX
    simp only [mul_eq_zero, Complex.I_ne_zero, or_false, Complex.ofReal_eq_zero] at h0
    exact h0.ge
  simpa using TripleKnot.isModelKnotSolution_congr (A' := 0) (Φ' := HalfSpace.poleComponents t)
    (fun z _ => funext fun μ => by simp [(su2Knot_zero z).1])
    (fun z _ => funext fun μ => by
      rw [(su2Knot_zero z).2]
      fin_cases μ <;>
        simp [HalfSpace.poleComponents, Fin.snoc, Fin.castLT, TripleKnot.tripleMap_diagonalTriple])
    (TripleKnot.isModelKnotSolution_map ht 0 hH)

end KapustinWitten.KnotPoleWitnesses

end
