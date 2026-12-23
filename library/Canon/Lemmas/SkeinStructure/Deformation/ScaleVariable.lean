/-
Scaling one variable of the Laurent polynomials of the double affine Hecke algebra.
-/
import Canon.Lemmas.DAHA.TypeA.Evaluation

/-!
# Scaling a variable

## Main definitions

* `SkeinStructure.Deformation.scaleVariable c i`: the algebra map `X_i ↦ c X_i` fixing the other
  variables,
  which is the `q`-difference operator `T_(c,i)` of Macdonald.

## Main results

* `SkeinStructure.Deformation.simpleSwap_scaleVariable`: exchanging variables moves the scaled one.
* `SkeinStructure.Deformation.scaleVariable_comm`: scalings commute.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The algebra map `X_i ↦ c X_i` that fixes the other variables. -/
def scaleVariable (c : Kˣ) (i : Fin (n + 1)) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single a.toAdd ((c ^ a.toAdd i : Kˣ) : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp [AddMonoidAlgebra.single_mul_single, zpow_add] }

/-- A monomial is multiplied by the power of `c` given by its exponent at `i`. -/
theorem scaleVariable_mon (c : Kˣ) (i : Fin (n + 1)) (a : Exponent n) :
    scaleVariable c i (mon a : Laurent K n) = ((c ^ a i : Kˣ) : K) • mon a := by
  simp [scaleVariable, mon, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.smul_single]

/-- Scalings commute. -/
theorem scaleVariable_comm (c d : Kˣ) (i j : Fin (n + 1)) (f : Laurent K n) :
    scaleVariable c i (scaleVariable d j f) = scaleVariable d j (scaleVariable c i f) := by
  refine AlgHom.congr_fun (φ₁ := (scaleVariable c i).comp (scaleVariable d j))
    (φ₂ := (scaleVariable d j).comp (scaleVariable c i)) (laurent_algHom_ext fun k => ?_) f
  simp [scaleVariable_mon, map_smul, smul_smul, mul_comm]

/-- The exchange `s_j` carries the scaling of `X_i` to that of `X_(s_j i)`. -/
theorem simpleSwap_scaleVariable (c : Kˣ) (j : Fin n) (i : Fin (n + 1)) (f : Laurent K n) :
    simpleSwap j (scaleVariable c i f) =
      scaleVariable c (Equiv.swap j.castSucc j.succ i) (simpleSwap j f) := by
  refine AlgHom.congr_fun (φ₁ := (simpleSwap j).toAlgHom.comp (scaleVariable c i))
    (φ₂ := (scaleVariable c (Equiv.swap j.castSucc j.succ i)).comp (simpleSwap j).toAlgHom)
    (laurent_algHom_ext fun k => ?_) f
  simp [scaleVariable_mon, map_smul, simpleSwap_mon, swapExponent]

end SkeinStructure.Deformation

end
