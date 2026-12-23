/-
A quantum moment map ideal that is not a right ideal.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The quantum moment map ideal is not a right ideal

The localised algebra of an arrow between lines at `q = i` acts on a plane.  The elements of the
moment ideal of `ξ = (-1, 1)` kill the first basis vector, and the product of one of them by the
generator `∂` does not.

## Main statement

* `QuantumGroup.exists_mul_notMem_momentIdeal`: a quantum moment map ideal that is no right ideal.
-/

noncomputable section

namespace QuantumGroup

open SourceTargetQuiver Matrix QuiverFrobenius

namespace MomentIdealSides

/-- The square root of `-1`. -/
def root : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- A representation of an arrow between lines on a plane. -/
def family : oneArrow.MatrixFamily (fun _ => 1) (Matrix (Fin 2) (Fin 2) ℂ) := fun x =>
  Matrix.of fun _ _ => Sum.elim (fun _ => !![0, 1; 0, 0]) (fun _ => !![0, 0; Complex.I, 0]) x

/-- The matrices satisfy the relations of an arrow between lines. -/
theorem isQuiverFamily_family : IsQuiverFamily root family := by
  refine ⟨fun e he => absurd he (by simp), fun e he => ⟨?_, ?_, ?_⟩,
    fun x y hxy => absurd hxy (by simp [Fin.fin_one_eq_zero])⟩ <;>
    ext ⟨i, i'⟩ ⟨j, j'⟩ r c <;> fin_cases r <;> fin_cases c <;>
    simp [family, root, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type, flipMat,
      Fin.fin_one_eq_zero, Algebra.algebraMap_eq_smul_one]

/-- The inverted elements are units in the representation. -/
theorem isUnit_family (x : oneArrow.I₁ ⊕ oneArrow.I₁) : IsUnit (factorQDet root family x) := by
  have h : ∀ e, IsUnit (sourceFactor ((root : ℂ) - ↑root⁻¹) family e) ∧
      IsUnit (targetFactor ((root : ℂ) - ↑root⁻¹) family e) := fun e => by
    have hne : ¬ oneArrow.s e = oneArrow.t e := by simp
    constructor <;> refine isUnit_iff_exists.2 ⟨?_, ?_, ?_⟩
    · exact Matrix.of fun _ _ => !![-1, 0; 0, 1]
    pick_goal 3
    · exact Matrix.of fun _ _ => !![1, 0; 0, -1]
    all_goals
      ext i j r c
      obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j
      obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
      simp only [sourceFactor, targetFactor, dif_neg hne]
      fin_cases r <;> fin_cases c <;>
        simp [family, root, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Matrix.vecMul,
          dotProduct, Matrix.one_apply]
  rcases x with e | e
  exacts [((isUnit_factors_iff isQuiverFamily_family e).1 (h e)).1,
    ((isUnit_factors_iff isQuiverFamily_family e).1 (h e)).2]

/-- The action of the localised algebra on the plane. -/
def action : DetLocalizedQuantumQuiverAlgebra root oneArrow (fun _ => 1) →ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ :=
  DetLocalizedQuantumQuiverAlgebra.lift family isQuiverFamily_family isUnit_family

/-- The generators act by the given matrices. -/
theorem action_gen (x : oneArrow.I₁ ⊕ oneArrow.I₁) (i j) :
    action (DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1) x i j) =
      family x i j :=
  DetLocalizedQuantumQuiverAlgebra.lift_gen (Q := oneArrow) (d := fun _ => 1) _ _ _ x i j

/-- The value of the moment map at the source acts by `diag (-1, 1)`. -/
theorem action_momentMap_zero :
    action (DetLocalizedQuantumQuiverAlgebra.momentMap root oneArrow (fun _ => 1) 0 0 0) =
      !![-1, 0; 0, 1] := by
  have hL := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := root) (Q := oneArrow)
    (d := fun _ => 1)
  have hμ : DetLocalizedQuantumQuiverAlgebra.momentMap root oneArrow (fun _ => 1) 0 0 0 =
      Ring.inverse (sourceFactor ((root : ℂ) - ↑root⁻¹)
        (DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1)) 0) (0 : Fin 1)
          (0 : Fin 1) := by
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix]
  have hg : sourceFactor ((root : ℂ) - ↑root⁻¹)
      (DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1)) 0 (0 : Fin 1) (0 : Fin 1) =
      1 + ((root : ℂ) - ↑root⁻¹) •
        (DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1) (.inl 0) 0 0 *
          DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1) (.inr 0) 0 0) := by
    simp [sourceFactor, Matrix.mul_apply]
  have h := congrArg action (congrFun (congrFun (hL.source_mul 0) (0 : Fin 1)) (0 : Fin 1))
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, ← hμ, hg, map_mul, map_add,
    map_smul, map_one, action_gen] at h
  refine (left_inv_eq_right_inv ?_ h).symm
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [family, root, Complex.ext_iff, Matrix.mul_apply, Fin.sum_univ_two]

/-- The value of the moment map at the target acts by `diag (1, -1)`. -/
theorem action_momentMap_one :
    action (DetLocalizedQuantumQuiverAlgebra.momentMap root oneArrow (fun _ => 1) 1 0 0) =
      !![1, 0; 0, -1] := by
  have hμ : DetLocalizedQuantumQuiverAlgebra.momentMap root oneArrow (fun _ => 1) 1 0 0 =
      1 + ((root : ℂ) - ↑root⁻¹) •
        (DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1) (.inr 0) 0 0 *
          DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1) (.inl 0) 0 0) := by
    simp [DetLocalizedQuantumQuiverAlgebra.momentMap_eq, momentProduct, arrowMoment, atVertexMatrix,
      targetFactor, Matrix.mul_apply]
  rw [hμ, map_add, map_one, map_smul, map_mul, action_gen, action_gen]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [family, root, Complex.ext_iff]

end MomentIdealSides

open MomentIdealSides

/-- **A quantum moment map ideal need not be a right ideal.** -/
theorem exists_mul_notMem_momentIdeal : ∃ (q : ℂˣ) (ξ : Fin 2 → ℂ)
    (z w : DetLocalizedQuantumQuiverAlgebra q oneArrow fun _ => 1),
    z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ ∧
      z * w ∉ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow (fun _ => 1) ξ := by
  let μ := DetLocalizedQuantumQuiverAlgebra.momentMap root oneArrow (fun _ => 1)
  refine ⟨root, ![-1, 1], μ 0 0 0 - (-1 : ℂ) • 1,
    DetLocalizedQuantumQuiverAlgebra.gen root oneArrow (fun _ => 1) (.inr 0) 0 0,
    Submodule.subset_span ⟨(0 : Fin 2), (0 : Fin 1), (0 : Fin 1), by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq]; rfl⟩, fun h => ?_⟩
  have key : ∀ z ∈ DetLocalizedQuantumQuiverAlgebra.momentIdeal root oneArrow (fun _ => 1)
      ![-1, 1], ∀ r, action z r 0 = 0 := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, i, j, rfl⟩ := hz
      obtain rfl : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
      obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, map_sub, map_smul, map_one]
      intro r
      fin_cases v
      · refine (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A - (-1 : ℂ) • 1) r 0)
          action_momentMap_zero).trans ?_
        fin_cases r <;> simp
      · refine (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A - (1 : ℂ) • 1) r 0)
          action_momentMap_one).trans ?_
        fin_cases r <;> simp
    | zero => simp
    | add x y _ _ hx hy => intro r; rw [map_add, Matrix.add_apply, hx, hy, add_zero]
    | smul a x _ hx =>
      intro r
      rw [smul_eq_mul, map_mul, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun c _ => by rw [hx, mul_zero]
  have h₁ := key _ h 1
  rw [map_mul, map_sub, map_smul, map_one, action_gen] at h₁
  refine absurd ((congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ =>
    ((A - (-1 : ℂ) • 1) * family (.inr 0) 0 0) 1 0) action_momentMap_zero).symm.trans h₁) ?_
  simp [family, Matrix.mul_apply, Fin.sum_univ_two]

end QuantumGroup

end
