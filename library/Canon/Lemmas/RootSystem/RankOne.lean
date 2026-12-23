/-
Cartan data of rank one.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartan data of rank one

A Cartan datum on the index type `Fin 1` has the Cartan matrix `(2)` and one symmetrizer `d`.
Its invariant form is `(β, β) = 2 d β₀ ^ 2`, so the datum is of finite type: it is the datum of
`sl₂`, with the invariant form scaled by `d`.

## Main results

* `CartanDatum.isFiniteType_fin_one`: a Cartan datum of rank one is of finite type.
-/

namespace QuantumGroup

namespace CartanDatum

/-- The square length of an element of the root lattice of a Cartan datum of rank one. -/
theorem rootNorm_fin_one (C : CartanDatum (Fin 1)) (β : Fin 1 → ℤ) :
    C.rootNorm β = 2 * C.d 0 * β 0 ^ 2 := by
  have e1 : C.cartan 0 0 = 2 := C.cartan_diag 0
  simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight,
    CartanDatum.simpleRoot, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul, e1]
  ring

/-- A Cartan datum of rank one is of finite type. -/
theorem isFiniteType_fin_one (C : CartanDatum (Fin 1)) : C.IsFiniteType := by
  intro β hβ
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by fin_cases i; exact h)
  have hd : (0 : ℤ) < C.d 0 := by exact_mod_cast C.d_pos 0
  rw [rootNorm_fin_one]
  positivity

end CartanDatum

end QuantumGroup
