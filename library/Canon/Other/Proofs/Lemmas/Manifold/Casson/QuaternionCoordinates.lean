import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Matrix
import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Quaternion coordinates on `SU(2)` and velocities of curves of tuples

A tangent vector of `SU(2)` at `k`, translated to the identity, is a combination of the quaternion
units `i, j, k`, with coordinates as in `Canon.CharacterVariety.toCoords`. For a curve with
derivative `D` at time `0` the velocity of
`Canon.CassonHeegaard.velocity` is the triple of coordinates of `star (c 0) * D`.

## Main results

* `Canon.CassonHeegaard.HasTangent.ofCoords_toCoords`: a tangent vector is recovered from its
  coordinates;
* `Canon.CassonHeegaard.velocity_eq`: velocities from derivatives;
* `Canon.CassonHeegaard.hasTangent_oneParameter`: the one-parameter groups start along the units.
-/

noncomputable section

open Matrix

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_add ofCoords_smul
  isSUTwoMatrix_ofCoords star_mul_self_suTwo self_mul_star_suTwo suTwo_apply)

/-- Short name for `SU(2)`. -/
abbrev SUTwoGroup : Type := specialUnitaryGroup (Fin 2) ℂ

/-- The quaternion units are the coordinate vectors. -/
theorem suTwoUnit_eq_ofCoords (l : Fin 3) : suTwoUnit l = ofCoords (Pi.single l 1) := by
  rw [ofCoords]
  fin_cases l <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [suTwoUnit]

/-- The square sum of the two entries of a first row is one. -/
theorem mul_star_add_mul_star (A : SUTwoGroup) :
    (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 A.2).1) 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h

/-- The curve `c` in `SU(2)` has entrywise derivative `D` at time `0`. -/
def HasTangent (c : ℝ → SUTwoGroup) (D : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ r s, HasDerivAt (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) r s) (D r s) 0

theorem hasTangent_const (A : SUTwoGroup) : HasTangent (fun _ => A) 0 := fun _ _ =>
  hasDerivAt_const _ _

theorem HasTangent.mul {c d : ℝ → SUTwoGroup} {C D : Matrix (Fin 2) (Fin 2) ℂ}
    (hc : HasTangent c C) (hd : HasTangent d D) :
    HasTangent (fun t => c t * d t) (C * (d 0 : Matrix (Fin 2) (Fin 2) ℂ) +
      (c 0 : Matrix (Fin 2) (Fin 2) ℂ) * D) := fun r s => by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
    (hc r l).fun_mul (hd l s)
  simpa [Matrix.mul_apply, Finset.sum_add_distrib] using h

/-- A tangent vector translated to the identity is a combination of the quaternion units. -/
theorem HasTangent.ofCoords_toCoords {c : ℝ → SUTwoGroup} {D : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasTangent c D) :
    ofCoords (toCoords (star (c 0 : Matrix (Fin 2) (Fin 2) ℂ) * D)) =
      star (c 0 : Matrix (Fin 2) (Fin 2) ℂ) * D := by
  have h00 : D 1 1 = star (D 0 0) := by
    refine (h 1 1).unique ?_
    have e : (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
        fun t => star ((c t : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := funext fun t => (suTwo_apply _).1
    rw [e]
    exact (h 0 0).star
  have h10 : D 1 0 = -star (D 0 1) := by
    refine (h 1 0).unique ?_
    have e : (fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
        fun t => -star ((c t : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := funext fun t => (suTwo_apply _).2
    rw [e]
    exact (h 0 1).star.neg
  have hsum : D 0 0 * star ((c 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      (c 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star (D 0 0) +
      (D 0 1 * star ((c 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) +
        (c 0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star (D 0 1)) = 0 := by
    refine (((h 0 0).fun_mul (h 0 0).star).add ((h 0 1).fun_mul (h 0 1).star)).unique ?_
    have e : ((fun t => (c t : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
          star ((c t : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) + fun t =>
        (c t : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((c t : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) =
        fun _ => (1 : ℂ) := funext fun t => mul_star_add_mul_star _
    rw [e]
    exact hasDerivAt_const _ _
  obtain ⟨a11, a10⟩ := suTwo_apply (c 0)
  rw [ofCoords]
  have hre := congrArg Complex.re hsum
  simp at hre
  ext r s
  fin_cases r <;> fin_cases s <;> apply Complex.ext <;>
    simp [toCoords, Matrix.mul_apply, Fin.sum_univ_two, star_apply, h00, h10, a11, a10] <;>
    linarith

/-- The velocity of a curve of tuples in terms of its derivatives. -/
theorem velocity_eq {ι : Type*} {c : ℝ → SUTwoTuple ι} {D : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i, HasTangent (fun t => c t i) (D i)) (i : ι) (l : Fin 3) :
    velocity c (i, l) = toCoords (star (c 0 i : Matrix (Fin 2) (Fin 2) ℂ) * D i) l := by
  have e : (Matrix.of fun r s => deriv (fun t => (c t i : Matrix (Fin 2) (Fin 2) ℂ) r s) 0) = D i :=
    Matrix.ext fun r s => (h i r s).deriv
  simp only [velocity, e]
  rfl

/-- At time `0` a one-parameter group is at the identity. -/
theorem oneParameter_zero (l : Fin 3) : oneParameter l 0 = 1 := Subtype.ext (by simp [oneParameter])

/-- The one-parameter group of a quaternion unit starts along it. -/
theorem hasTangent_oneParameter (l : Fin 3) : HasTangent (oneParameter l) (suTwoUnit l) :=
  fun r s => by
  have h1 : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have h := (h1.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) r s)).add (h2.mul_const (suTwoUnit l r s))
  simp only [zero_mul, one_mul, zero_add] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [oneParameter])

/-- The inverse in `SU(2)` is the adjoint. -/
theorem coe_inv (A : SUTwoGroup) :
    ((A⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) = star (A : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

theorem coe_mul (A B : SUTwoGroup) :
    ((A * B : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

theorem HasTangent.inv {c : ℝ → SUTwoGroup} {D : Matrix (Fin 2) (Fin 2) ℂ} (h : HasTangent c D) :
    HasTangent (fun t => (c t)⁻¹) (star D) := fun r s => by
  simpa [coe_inv, star_apply] using (h s r).star

end Canon.CassonHeegaard
