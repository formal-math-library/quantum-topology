/-
The integral form of quantum `𝔰𝔩₂` at the square of the parameter, from the general one.
-/
import Canon.Lemmas.SharedLemmasB.LusztigHalves
import Canon.Lemmas.QuantumGroup.RestrictedWeyl

/-!
# The integral form of quantum `𝔰𝔩₂` at the square of the parameter

`QuantumGroup.lusztigFormSlTwo` is Lusztig's integral form of the quantum group of `𝔰𝔩₂` at `q²`,
over the integral Laurent polynomials in `X = q^{1/2}`.  It is the general form
`QuantumGroup.Uq.lusztigForm` of type `A₁` after the substitution `X ↦ X⁴`, which exists by
`SharedLemmasB.exists_ringHom_X_pow_four`.

## Main results

* `SharedLemmasB.lusztigFormSlTwo_eq_adjoin_image`: the image of the general form under the
  substitution generates the form at `q²`.
-/

open QuantumGroup

namespace SharedLemmasB

section Image

variable {σ : RatFunc ℚ →+* RatFunc ℚ}
  (hσ : Units.map (σ : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) = genericParameter ℚ ^ 4)
include hσ

/-- The change of the parameter carries divided powers to divided powers. -/
theorem fieldChange_dividedPowerB (d n : ℕ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    Uq.fieldChange σ _ _ _ hσ (dividedPowerB (genericParameter ℚ ^ d) x n) =
      dividedPowerB ((genericParameter ℚ ^ 4) ^ d) (Uq.fieldChange σ _ _ _ hσ x) n := by
  rw [dividedPowerB, dividedPowerB, Uq.fieldChange_smul, map_pow, Ring.inverse_eq_inv', map_inv₀,
    map_qFactorial, map_pow, hσ]

/-- **Lusztig's form of quantum `𝔰𝔩₂` at `q²` comes from the general one.**  Let `X = q^{1/2}`.
The map of quantum groups of type `A₁` along `X ↦ X⁴` carries the integral form to the integral
form at `q²`, which its image generates over the integral Laurent polynomials. -/
theorem lusztigFormSlTwo_eq_adjoin_image :
    lusztigFormSlTwo = Algebra.adjoin (laurentSubalgebra ℤ ℚ) (Uq.fieldChange σ _ _ _ hσ ''
      (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice (CartanDatum.typeA 1)) : Set _)) := by
  have h : lusztigFormSlTwo = Uq.lusztigFormOver (laurentSubalgebra ℤ ℚ) (genericParameter ℚ ^ 4)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) := by
    rw [← Uq.adjoin_rankOne_eq_lusztigFormOver]
    simp only [Sl2Weyl.typeA_one_d, pow_one, qFactorial_genericParameter_pow_four]
    rfl
  rw [h]
  have hE (i n) := (fieldChange_dividedPowerB hσ ((CartanDatum.typeA 1).d i) n _).trans
    (congrArg (dividedPowerB _ · n) (Uq.fieldChange_E hσ i))
  have hF (i n) := (fieldChange_dividedPowerB hσ ((CartanDatum.typeA 1).d i) n _).trans
    (congrArg (dividedPowerB _ · n) (Uq.fieldChange_F hσ i))
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩)), hE i n⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩)), hF i n⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩), Uq.fieldChange_K hσ μ⟩
  · rintro _ ⟨x, hx, rfl⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine Algebra.subset_adjoin ?_
      rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
      · exact Or.inl (Or.inl ⟨i, n, hE i n⟩)
      · exact Or.inl (Or.inr ⟨i, n, hF i n⟩)
      · exact Or.inr ⟨μ, (Uq.fieldChange_K hσ μ).symm⟩
    | algebraMap r =>
      refine (congrArg (· ∈ _) ?_).mpr (Subalgebra.algebraMap_mem _
        (⟨σ r, map_mem_laurentSubalgebra hσ r.2⟩ : laurentSubalgebra ℤ ℚ))
      exact (congrArg _ (Algebra.algebraMap_eq_smul_one r)).trans
        ((Uq.fieldChange_smul hσ _ 1).trans
          ((congrArg _ (map_one _)).trans (Algebra.algebraMap_eq_smul_one _).symm))
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy

end Image

end SharedLemmasB
