/-
The homogeneous operators between words.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Operators.Defs

/-!
# Homogeneous operators

* `QuantumGroup.PositivityRoute.gradedOperators`: the operators between two words of a given
  degree in `q`.
-/

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) (ν : I → ℕ)

/-- The maps of polynomials that shift the polynomial degree by an integer of given degree
in `q`. -/
noncomputable def shiftMaps (w w' : Word ν) (N : ℤ) : Submodule ℝ (Pol ν →ₗ[ℝ] Pol ν) where
  carrier := {f | ∀ (n : ℕ) (p : Pol ν), p.IsHomogeneous n →
    f p ∈ ⨆ (n' : ℕ) (_ : operatorDegree C ν w w' ((n' : ℤ) - n) = N),
      MvPolynomial.homogeneousSubmodule (Var ν) ℝ n'}
  add_mem' hf hg n p hp := add_mem (hf n p hp) (hg n p hp)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' a _ hf n p hp := Submodule.smul_mem _ a (hf n p hp)

/-- The operators from `w` to `w'` of degree `N` in `q`. -/
noncomputable def gradedOperators (w w' : Word ν) (N : ℤ) :
    Submodule ℝ (Pol ν →ₗ[ℝ] Pol ν) :=
  operators C ν w w' ⊓ shiftMaps C ν w w' N

end PositivityRoute

end QuantumGroup
