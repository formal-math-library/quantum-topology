/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GaugeFactorisation
import Canon.OblomkovRozansky.Convolution

/-!
# The cyclic product of two factorisations

Two factorisations `X`, `Y` of the potential of `𝒳_2` give on the framed configurations the
factorisation of zero `X ⊗ σ^* Y`, `σ` exchanging the two copies, as the potential changes sign
under `σ`.  The closure of their convolution is computed on it.

## Main definitions

* `OblomkovRozansky.cyclicObj X Y`: this factorisation.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n : ℕ}

/-- The pullback along a map to `𝒳_2` that keeps the element of `GL n`: constants extend as
constants, the root subgroups having no part there. -/
def frameObj {φ : CopyMap (framedSpace n 2) (configurationSpace n 2)}
    (hφ : φ.groupPart = MonoidHom.fst _ _)
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    MixedFactorization (framedSpace n 2) fun z => potential n (φ.toFun z) :=
  φ.pullbackObj X fun w => ⟨fun _ => w, const_mem_regularMaps w, fun r t => funext fun z => by
    rw [mapRep_apply, show φ.rootPart r t = 1 by rw [CopyMap.rootPart, hφ]; rfl, map_one]
    rfl, fun _ => rfl⟩

theorem potential_framedSwap (z : FramedPoint n 2) :
    potential n ((forgetVector n 2).toFun z) +
      potential n (((forgetVector n 2).comp (framedSwap n)).toFun z) = 0 := by
  show potential n z.config + potential n (⟨z.config.X, fun k => z.config.g (Equiv.swap 0 1 k),
    fun k => z.config.Y (Equiv.swap 0 1 k), fun _ => z.config.Y_strict _⟩ : ConfigPoint n 2) = 0
  simp [potential, Matrix.mul_sub, Matrix.trace_sub]

/-- The factorisation `X ⊗ σ^* Y` of zero on the framed configurations. -/
def cyclicObj (X Y : MixedFactorization (configurationSpace n 2) (potential n)) :
    MixedFactorization (framedSpace n 2) (0 : FramedPoint n 2 → ℂ) :=
  EquivariantFactorization.ofPotentialEqObj potential_framedSwap
    (EquivariantFactorization.tensorObj (frameObj (φ := forgetVector n 2) rfl X)
      (frameObj (φ := (forgetVector n 2).comp (framedSwap n)) rfl Y))

end OblomkovRozansky
