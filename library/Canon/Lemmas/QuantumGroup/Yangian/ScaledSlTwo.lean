/-
A module over the Yangian of a rank one datum with symmetrizer two.
-/
import Canon.QuantumGroup.Yangian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# The two-dimensional module for symmetrizer two

For the rank one datum with symmetrizer `2` and `ħ = 0` only the generators of index `0` act:
`ξ_0` as `diag(2, -2)`, `x^+_0` as `2 E` and `x^-_0` as `F`.  Here `ξ_0 = 2 α^∨`, so the
symmetrizer is visible in every formula for weights.
-/

noncomputable section

namespace YangianScaledSlTwo

open QuantumGroup QuantumGroup.Yangian

/-- The rank one datum with symmetrizer `2`. -/
def datum : CartanDatum (Fin 1) where
  cartan := fun _ _ => 2
  d _ := 2
  cartan_diag _ := rfl
  cartan_nonpos i j h := absurd (Subsingleton.elim i j) h
  d_pos _ := Nat.two_pos
  symm _ _ := rfl

/-- The matrices of the generators. -/
def genMatrix : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ
  | .x true _ 0 => !![0, 2; 0, 0]
  | .x false _ 0 => !![0, 0; 1, 0]
  | .xi _ 0 => !![2, 0; 0, -2]
  | .x _ _ (_ + 1) => 0
  | .xi _ (_ + 1) => 0

/-- The matrices satisfy Drinfeld's relations at `ħ = 0`. -/
theorem genMatrix_rel ⦃p q : FreeAlgebra ℂ (Gen (Fin 1))⦄ (hpq : Rel datum 0 p q) :
    FreeAlgebra.lift ℂ genMatrix p = FreeAlgebra.lift ℂ genMatrix q := by
  have hp : ∀ i j : Fin 1, datum.pairing i j = 4 := fun _ _ => rfl
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s =>
    rcases r with _ | r <;> rcases s with _ | s <;>
      simp [free, Ring.lie_def, genMatrix]
  | xPlus_xMinus i r s =>
    rcases r with _ | r <;> rcases s with _ | s
    · ext m n; fin_cases m <;> fin_cases n <;> simp [free, Ring.lie_def, genMatrix]
    all_goals simp [free, Ring.lie_def, genMatrix, Nat.succ_add]
  | xi_zero_x e i j s =>
    rcases s with _ | s
    · cases e <;>
      · ext m n; fin_cases m <;> fin_cases n <;>
          simp [free, Ring.lie_def, genMatrix, hp, sgn] <;> norm_num
    · simp [free, Ring.lie_def, genMatrix]
  | xi_x e i j r s =>
    rcases r with _ | r <;> rcases s with _ | s <;> simp [free, Ring.lie_def, genMatrix]
  | x_x e i j r s =>
    rcases r with _ | r <;> rcases s with _ | s <;> simp [free, Ring.lie_def, genMatrix]

/-- The space of the module, `ℂ²`. -/
def Space : Type :=
  Fin 2 → ℂ

instance : AddCommGroup Space :=
  inferInstanceAs (AddCommGroup (Fin 2 → ℂ))

instance : Module ℂ Space :=
  inferInstanceAs (Module ℂ (Fin 2 → ℂ))

/-- The action, as an algebra map into endomorphisms. -/
def action : Yangian datum 0 →ₐ[ℂ] Module.End ℂ Space :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Module.End ℂ Space).toAlgHom.comp
    (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ genMatrix, genMatrix_rel⟩)

instance : Module (Yangian datum 0) Space :=
  Module.compHom Space action.toRingHom

instance : IsScalarTower ℂ (Yangian datum 0) Space where
  smul_assoc r y v := by
    change action (r • y) v = r • action y v
    rw [map_smul, LinearMap.smul_apply]

/-- The highest vector `(1, 0)`. -/
def top : Space :=
  ![1, 0]

/-- `ξ_0` multiplies the highest vector by `2`. -/
theorem xi_smul_top : xi datum 0 0 0 • top = (2 : ℂ) • top := by
  change action (xi datum 0 0 0) top = _
  have h : action (xi datum 0 0 0) = Matrix.toLinAlgEquiv' !![(2 : ℂ), 0; 0, -2] :=
    congrArg (⇑(Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Module.End ℂ Space))
      ((RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..))
  rw [h]
  change Matrix.mulVec !![(2 : ℂ), 0; 0, -2] ![1, 0] = (2 : ℂ) • (![1, 0] : Fin 2 → ℂ)
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- The highest vector is nonzero. -/
theorem top_ne_zero : top ≠ 0 := fun h => by
  simpa [top] using congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from h) 0

end YangianScaledSlTwo

end
