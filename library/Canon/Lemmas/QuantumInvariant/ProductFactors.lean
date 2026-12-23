/-
The two factors of the product formula of a matrix module of a quantum group.
-/
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice

/-!
# The two factors of the product formula of a module

Let `ρ` be a module of finite dimension with a basis over the quantum group
`Uq K (s ^ D) (RootDatum.rootLattice C)`, given by matrices.  The braiding
`QuantumGroup.braiding C s ρ ρ w` of `ρ` with itself along a reduced word `w` of the longest
element is, up to the exchange of the two factors, the matrix of the product formula
`QuantumGroup.rMatrixFormula`, an element of `Matrix ι ι K ⊗[K] Matrix ι ι K` which is the product
of

* `QuantumGroup.diagFactor C s ρ`, the sum of the `s ^ (D (λ, μ)) • P_λ ⊗ P_μ` over the pairs of
  weights, and
* `QuantumGroup.expFactor C s ρ w`, the ordered product of the `q`-exponentials of the root
  vectors of `w`, written with the braid elements of the module.

This file names the two factors (`braiding_eq_submatrix`).
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- The diagonal factor of the product formula of the module `ρ`: the sum of the
`s ^ (D (λ, μ)) • P_λ ⊗ P_μ` over the pairs of weights, where `P_λ` is the weight projection. -/
noncomputable def diagFactor : Matrix ι ι K ⊗[K] Matrix ι ι K :=
  ∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
    (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2)

/-- The second factor of the product formula of the module `ρ` along the word `w`: the ordered
product over the positions `r` of `w` of the sums
`∑_t v_r^(t(t+1)/2) (1 - v_r⁻²)^t [t]! • E_r^(t) ⊗ F_r^(t)`, where the divided powers of the root
vectors are the conjugates of the divided powers of the generators by the braid elements of the
module (`braidConj`). -/
noncomputable def expFactor (w : List I) : Matrix ι ι K ⊗[K] Matrix ι ι K :=
  (List.ofFn fun r : Fin w.length =>
    ∑ᶠ t : ℕ, (((((s ^ C.index) ^ C.d (w.get r)) ^ (t * (t + 1) / 2) : Kˣ) : K) *
        (1 - ((((s ^ C.index) ^ C.d (w.get r)) ^ (-2 : ℤ) : Kˣ) : K)) ^ t *
          qFactorial ((s ^ C.index) ^ C.d (w.get r)) t) •
      (braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (w.take r) (eDiv C s ρ (w.get r) t) ⊗ₜ[K]
        braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
          (w.take r) (fDiv C s ρ (w.get r) t))).prod

variable {C s ρ}

/-- The braiding of the module along a reduced word of the longest element is the product of the
two factors, as a matrix on pairs, composed with the exchange of the two factors. -/
theorem braiding_eq_submatrix {w : List I} (hw : C.IsLongestWord w) :
    braiding C s ρ ρ w = (Matrix.kroneckerAlgEquiv ι ι K
      (diagFactor C s ρ * expFactor C s ρ w)).submatrix id Prod.swap :=
  braiding_of_isLongestWord hw

end QuantumGroup
