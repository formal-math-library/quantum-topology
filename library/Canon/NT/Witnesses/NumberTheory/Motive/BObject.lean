import Canon.NumberTheory.Motive.BObject
import Mathlib.LinearAlgebra.Matrix.ToLin

open CategoryTheory

noncomputable section

namespace NT.Witnesses.NumberTheory.Motive.BObject

/-- The matrix action `M₂(ℚ) → End(ℚ²)` in `ModuleCat ℚ`, `A ↦ (v ↦ A v)`. -/
def matrixAct : Matrix (Fin 2) (Fin 2) ℚ →+* End (ModuleCat.of ℚ (Fin 2 → ℚ)) :=
  (ModuleCat.endRingEquiv (ModuleCat.of ℚ (Fin 2 → ℚ))).symm.toRingHom.comp
    (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 2)).toRingEquiv.toRingHom

/-- The `M₂(ℚ)`-action on the object `ℚ²` of `ModuleCat ℚ`. -/
def standardAction : Action (ModuleCat.{0} ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨ModuleCat.of ℚ (Fin 2 → ℚ), matrixAct.toMonoidHom⟩

/-- The standard module `ℚ²` of the matrix algebra `M₂(ℚ)` is a `B`-object of `ModuleCat ℚ`:
the action `A ↦ (v ↦ A v)` is additive and sends `r ∈ ℚ` to `r • 1`. -/
theorem isAlgActM2 :
    IsAlgebraAction ℚ (Matrix (Fin 2) (Fin 2) ℚ) (ModuleCat.{0} ℚ) standardAction where
  map_add a b := map_add matrixAct a b
  commutes r := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (v : Fin 2 → ℚ) => ?_)
    change Matrix.mulVec (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) r) v = r • v
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The `B`-object `(ℚ², matrix action)` of `ModuleCat ℚ` for `B = M₂(ℚ)`. -/
def standardBObject : BObject ℚ (Matrix (Fin 2) (Fin 2) ℚ) (ModuleCat.{0} ℚ) :=
  ⟨standardAction, isAlgActM2⟩

end NT.Witnesses.NumberTheory.Motive.BObject

