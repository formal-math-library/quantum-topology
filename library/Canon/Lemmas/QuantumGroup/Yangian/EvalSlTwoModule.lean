/-
The two-dimensional evaluation module of the Yangian of sl(2): the action.
-/
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.Yangian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The evaluation module of the Yangian of `𝔰𝔩₂`: the action

On `ℂ²`, with basis `topVector`, `bottomVector`, the currents act by `x^±_r = a^r E, a^r F` and `ξ_r = a^r diag(1, -1)`, for every `ħ`.
-/

noncomputable section

namespace YangianEvalSlTwo

open QuantumGroup QuantumGroup.Yangian

/-- The values of the two-dimensional evaluation module at `a` on the generators. -/
def evalVal (a : ℂ) : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ
  | .x true _ r => !![0, a ^ r; 0, 0]
  | .x false _ r => !![0, 0; a ^ r, 0]
  | .xi _ r => !![a ^ r, 0; 0, -a ^ r]

/-- The map of the free algebra with these values. -/
abbrev evalFree (a : ℂ) : FreeAlgebra ℂ (Gen (Fin 1)) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  FreeAlgebra.lift ℂ (evalVal a)

/-- These values respect the relations of the Yangian of `𝔰𝔩₂`. -/
theorem evalVal_rel (h a : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 1))⦄
    (hpq : Rel CartanDatum.slTwo h p q) : evalFree a p = evalFree a q := by
  have hp : ∀ i j : Fin 1, CartanDatum.slTwo.pairing i j = 2 := by decide
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [free, Ring.lie_def, evalVal] <;> ring
  | xPlus_xMinus i r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [free, Ring.lie_def, evalVal] <;> ring
  | xi_zero_x e i j s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [free, Ring.lie_def, evalVal, hp, sgn] <;> ring
  | xi_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [free, Ring.lie_def, evalVal, hp, sgn] <;> ring
  | x_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [free, Ring.lie_def, evalVal, hp, sgn] <;> ring

/-- A type synonym of `ℂ²` carrying the evaluation action at `a` of the Yangian. -/
def Eval (_h _a : ℂ) : Type :=
  Fin 2 → ℂ

instance (h a : ℂ) : AddCommGroup (Eval h a) :=
  inferInstanceAs (AddCommGroup (Fin 2 → ℂ))

instance (h a : ℂ) : Module ℂ (Eval h a) :=
  inferInstanceAs (Module ℂ (Fin 2 → ℂ))

/-- Matrices as endomorphisms of the underlying space. -/
def evalEnd (h a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Module.End ℂ (Eval h a) :=
  Matrix.toLinAlgEquiv'

/-- The evaluation module at `a` as an algebra map into endomorphisms. -/
def evalHom (h a : ℂ) : Yangian CartanDatum.slTwo h →ₐ[ℂ] Module.End ℂ (Eval h a) :=
  (evalEnd h a).toAlgHom.comp (RingQuot.liftAlgHom ℂ ⟨evalFree a, evalVal_rel h a⟩)

instance (h a : ℂ) : Module (Yangian CartanDatum.slTwo h) (Eval h a) :=
  Module.compHom (Eval h a) (evalHom h a).toRingHom

instance (h a : ℂ) : IsScalarTower ℂ (Yangian CartanDatum.slTwo h) (Eval h a) where
  smul_assoc r y v := by
    change evalHom h a (r • y) v = r • evalHom h a y v
    rw [map_smul, LinearMap.smul_apply]


/-- The first basis vector, the highest weight vector. -/
def topVector (h a : ℂ) : Eval h a :=
  ![1, 0]

/-- The second basis vector, the lowest weight vector. -/
def bottomVector (h a : ℂ) : Eval h a :=
  ![0, 1]

end YangianEvalSlTwo

end
