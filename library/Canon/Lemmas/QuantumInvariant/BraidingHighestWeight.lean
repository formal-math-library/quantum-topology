/-
The braiding of a sum of highest weight modules of a quantum group of finite type.
-/
import Canon.Lemmas.QuantumInvariant.BraidingIntertwiner
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant

/-!
# The braiding of a sum of highest weight modules

For a Cartan datum of finite type, a parameter `v = s ^ D` that is not a root of unity and a sum
`ρ` of irreducible highest weight modules (`QuantumInvariant.IsLinkValue.IsHighestWeightSum`),
the matrix `QuantumGroup.braiding C s ρ ρ w₀` of the product formula along a reduced word `w₀` of
the longest element of the Weyl group is the braiding of `ρ` with itself:

* `QuantumGroup.isBraiding_braiding`: it commutes with the action of the quantum group on the
  tensor square and sends `z ⊗ y` to `v ^ (κ, ν) • y ⊗ z` when `z` has weight `κ` and `y` is a
  singular vector of weight `ν`;
* `QuantumGroup.braiding_mulVec_of_forall_F_eq_zero`: it sends `z ⊗ y` to `v ^ (κ, ν) • y ⊗ z`
  when `z` is a vector of weight `κ` killed by every `F_i` and `y` has weight `ν`.

A sum of highest weight modules is the sum of its weight spaces
(`IsHighestWeightSum.iSup_weightVectors_eq_top`), so both statements are cases of the results of
`Canon.Lemmas.QuantumInvariant.BraidingIntertwiner`.
-/

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The product formula gives the braiding of a sum of highest weight modules.**  The
braiding of a sum of highest weight modules along a reduced word of the longest element commutes
with the quantum group and has the triangular values. -/
theorem isBraiding_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (w₀ : List I) (hw₀ : C.IsLongestWord w₀) :
    IsBraiding C s ρ (braiding C s ρ ρ w₀) :=
  isBraiding_braiding_of_iSup_weightVectors hq (hρ.iSup_weightVectors_eq_top hq) hw₀

/-- The value of the braiding of a sum of highest weight modules on `z ⊗ y` when `z` is killed
by every `F_i`. -/
theorem braiding_mulVec_of_forall_F_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (w₀ : List I) (hw₀ : C.IsLongestWord w₀)
    (κ ν : I → ℤ) (z y : ι → K) (hz : IsWeightVector C s ρ κ z) (hy : IsWeightVector C s ρ ν y)
    (hzF : ∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0) :
    (braiding C s ρ ρ w₀).mulVec (fun p => z p.1 * y p.2) =
      ((s ^ C.scaledWeightForm κ ν : Kˣ) : K) • fun p : ι × ι => y p.1 * z p.2 :=
  braiding_mulVec_of_forall_F_eq_zero_of_iSup_weightVectors hq (hρ.iSup_weightVectors_eq_top hq)
    hw₀ hz hy hzF

end QuantumGroup
