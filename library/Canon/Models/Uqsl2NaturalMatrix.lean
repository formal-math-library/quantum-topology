import Canon.RepresentationTheory.QuantumGroup.Forms
import Mathlib.LinearAlgebra.Matrix.Notation


noncomputable section

namespace Uqsl2NaturalMatrix

open QuantumGroup

variable (k : Type*) [Field k]

def natGen : Gen Unit → Matrix (Fin 2) (Fin 2) (RatFunc k)
  | .E _ => !![0, 1; 0, 0]
  | .F _ => !![0, 0; 1, 0]
  | .K _ => !![RatFunc.X, 0; 0, RatFunc.X⁻¹]
  | .Kinv _ => !![RatFunc.X⁻¹, 0; 0, RatFunc.X]

def natRep : Uqsl2 (ratParam k) →ₐ[RatFunc k] Matrix (Fin 2) (Fin 2) (RatFunc k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (natGen k), by
    have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    intro x y h
    cases h with
    | K_Kinv i =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, natGen]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hX]
    | Kinv_K i =>
      simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply, natGen]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hX]
    | K_K i j =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, natGen]
    | K_E i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, natGen]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ratParam]
      field_simp
    | K_F i j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, natGen]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ratParam]
      field_simp
    | E_F i =>
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply, natGen]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ratParam]
    | E_F_ne i j h => exact absurd (Subsingleton.elim i j) h
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

theorem natRep_K :
    natRep k (UqAt.gen (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (ratParam k) (.K ())) =
      !![RatFunc.X, 0; 0, RatFunc.X⁻¹] :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem natRep_Kinv :
    natRep k (UqAt.gen (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (ratParam k) (.Kinv ())) =
      !![RatFunc.X⁻¹, 0; 0, RatFunc.X] :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem X_ne_X_inv : (RatFunc.X : RatFunc k) ≠ RatFunc.X⁻¹ := by
  intro h
  have h2 : (RatFunc.X : RatFunc k) ^ 2 = 1 := by
    rw [sq]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ RatFunc.X_ne_zero
  have h3 : (Polynomial.X : Polynomial k) ^ 2 = 1 := by
    apply RatFunc.algebraMap_injective k
    rw [map_pow, map_one, RatFunc.algebraMap_X]; exact h2
  have := congrArg Polynomial.natDegree h3
  simp at this

theorem K_ne_Kinv :
    (UqAt.gen (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (ratParam k) (.K ()) :
      Uqsl2 (ratParam k)) ≠
      UqAt.gen (Matrix.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 (ratParam k) (.Kinv ()) := by
  intro h
  have h1 := congrArg (fun x => natRep k x 0 0) h
  simp only [natRep_K, natRep_Kinv] at h1
  exact X_ne_X_inv k (by simpa using h1)

end Uqsl2NaturalMatrix
