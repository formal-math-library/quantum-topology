/-
Differentials between clusters that are sums of functionals.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Differentials that are sums of functionals

The coefficient of a differential at one generator is a sum of functionals, one for each holomorphic
disc, and each functional sees a cycle in the cluster where the discs start.

## Main definition

* `MonopoleFloer.IsFunctionalSum A lab deg δ l t ε ζ`
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G : Type*} [CommRing R]

/-- The coefficient of the differential `δ` at the generator `t` is the sum of the functionals `ζ q`
with the signs `ε q`, for generators with the label `l` and inner degree zero.  The functionals
vanish on boundaries, and on some cycles with the label `l` their values are units. -/
structure IsFunctionalSum (A : Λ → ℝ) (lab : G → Λ) (deg : G → ℤ) (δ : Module.End R (G →₀ R))
    (l : Λ) (t : G) {Q : Type*} [Fintype Q] (ε : Q → Rˣ) (ζ : Q → (G →₀ R) →ₗ[R] R) : Prop where
  apply_eq {g : G} (hg : lab g = l) (h0 : deg g = 0) :
    δ (single g 1) t = ∑ q, ε q * ζ q (single g 1)
  apply_eq_zero {g : G} (hg : A (lab g) < A l) (q : Q) : ζ q (single g 1) = 0
  apply_differential {g : G} (hg : lab g = l) (q : Q) : ζ q (δ (single g 1)) = 0
  exists_cycle (q : Q) : ∃ z : G →₀ R, (∀ g, z g ≠ 0 → lab g = l) ∧ (∀ g, lab g = l → δ z g = 0) ∧
    IsUnit (ζ q z)

end MonopoleFloer
