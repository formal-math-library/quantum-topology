/-
The coproduct of Lusztig's quantum group on the binomials of the torus.
-/
import Canon.Lemmas.QuantumGroup.FullForm.Specialize

/-!
# The Hopf structure of Lusztig's quantum group on generators
-/

open scoped TensorProduct

noncomputable section

/-- The coproduct of a base change `S ⊗[R] A`: if `Δ a = ∑ i, u i ⊗ v i`, then
`Δ (b ⊗ a) = ∑ i, (b ⊗ u i) ⊗ (1 ⊗ v i)`. -/
theorem TensorProduct.comul_tmul_eq_sum {R S A ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring A] [Bialgebra R A] (s : Finset ι) (u v : ι → A) {a : A}
    (h : Coalgebra.comul (R := R) a = ∑ i ∈ s, u i ⊗ₜ[R] v i) (b : S) :
    Coalgebra.comul (R := S) (b ⊗ₜ[R] a) = ∑ i ∈ s, (b ⊗ₜ[R] u i) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] v i) := by
  rw [TensorProduct.comul_tmul, h, tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : b ⊗ₜ[R] v i = b • ((1 : S) ⊗ₜ[R] v i) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  have h₂ : b ⊗ₜ[R] u i = b • ((1 : S) ⊗ₜ[R] u i) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [CommSemiring.comul_apply, AlgebraTensorModule.tensorTensorTensorComm_tmul, h₁, h₂,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']

namespace QuantumGroup

open KBinomial Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {R : LatticeDatum C Λ}

namespace Uq

/-- A coproduct in the full form can be read off in the generic quantum group. -/
theorem comul_fullForm_eq_sum {ι : Type*} (s : Finset ι)
    (u v : ι → fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R)
    (x : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R)
    (h : Coalgebra.comul (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) R) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) R)) :
    Coalgebra.comul (R := genericLaurent ℚ) x = ∑ i ∈ s, u i ⊗ₜ[genericLaurent ℚ] v i := by
  have := isScalarTower (genericLaurent ℚ) (genericParameter ℚ) R
  have := Subalgebra.flat_of_isDedekindDomain (RatFunc ℚ)
    (fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R)
  apply (fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R).tensorVal_injective
    (K := RatFunc ℚ)
  rw [map_sum]
  refine (Subalgebra.tensorVal_comulOfFractionRing
    (fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) _ x).trans h

/-- The counit of the full form is the restriction of that of the generic quantum group. -/
theorem algebraMap_counit_fullForm
    (x : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) :
    algebraMap (genericLaurent ℚ) (RatFunc ℚ) (Coalgebra.counit (R := genericLaurent ℚ) x) =
      Coalgebra.counit (R := RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  have := isScalarTower (genericLaurent ℚ) (genericParameter ℚ) R
  exact Subalgebra.algebraMap_counitOfFractionRing
    (fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) counit_mem_range_fullForm x

end Uq

namespace LusztigUq

variable (R) (q : ℂˣ)

theorem ofFullForm_K (μ : Λ) :
    ofFullForm R q ⟨Uq.K _ _ R μ, lusztigFormOver_le_fullFormOver (K_mem_lusztigForm μ)⟩ =
      K R q μ :=
  rfl

theorem comul_K (μ : Λ) : Coalgebra.comul (R := ℂ) (K R q μ) = K R q μ ⊗ₜ[ℂ] K R q μ := by
  rw [← ofRestricted_K, ← CoalgHomClass.map_comp_comul_apply, RestrictedUq.comul_K]
  exact TensorProduct.map_tmul _ _ _ _

theorem counit_K (μ : Λ) : Coalgebra.counit (R := ℂ) (K R q μ) = 1 := by
  rw [← ofRestricted_K, CoalgHomClass.counit_comp_apply, RestrictedUq.counit_K]

/-- The coproduct of Lusztig's quantum group on the elements of the full form. -/
theorem comul_ofFullForm {ι : Type*} (s : Finset ι)
    (u v : ι → fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R)
    {x : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R}
    (h : Coalgebra.comul (R := genericLaurent ℚ) x = ∑ i ∈ s, u i ⊗ₜ[genericLaurent ℚ] v i) :
    Coalgebra.comul (R := ℂ) (ofFullForm R q x) =
      ∑ i ∈ s, ofFullForm R q (u i) ⊗ₜ[ℂ] ofFullForm R q (v i) := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  have h1 : Coalgebra.comul (R := ℂ)
      (A := ℂ ⊗[genericLaurent ℚ] fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R)
      ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] x) =
    ∑ i ∈ s, ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] u i) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] v i) :=
    TensorProduct.comul_tmul_eq_sum (S := ℂ) s u v h 1
  have h2 : Coalgebra.comul (R := ℂ) (ofFullForm R q x) =
    ∑ i ∈ s, ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] u i) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] v i) := h1
  have h3 : (∑ i ∈ s, ofFullForm R q (u i) ⊗ₜ[ℂ] ofFullForm R q (v i)) =
    ∑ i ∈ s, ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] u i) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] v i) := rfl
  exact h2.trans h3.symm

/-- The coproduct of Lusztig's quantum group on the binomials of the torus is given by Vandermonde's
identity. -/
theorem comul_binom (μ : Λ) (n : ℕ) :
    Coalgebra.comul (R := ℂ) (binom R q μ n) = ∑ j ∈ Finset.range (n + 1),
      (K R q μ ^ j * binom R q μ (n - j)) ⊗ₜ[ℂ] (K R q (-μ) ^ (n - j) * binom R q μ j) := by
  let κ : Λ → fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R := fun μ =>
    ⟨Uq.K _ _ R μ, lusztigFormOver_le_fullFormOver (K_mem_lusztigForm μ)⟩
  let β : ℕ → fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R := fun n =>
    ⟨_, kBinom_mem_fullFormOver μ n⟩
  have h := comul_fullForm_eq_sum (Finset.range (n + 1)) (fun j => κ μ ^ j * β (n - j))
    (fun j => κ (-μ) ^ (n - j) * β j) (β n)
      (comul_kBinom_K (fun m hm => genericParameter_pow_ne_one ℚ hm) μ n)
  refine (comul_ofFullForm R q _ _ _ h).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_mul, map_mul, map_pow, map_pow, ofFullForm_K, ofFullForm_K]
  rfl

/-- The counit of Lusztig's quantum group on the elements of the full form. -/
theorem counit_ofFullForm (x : fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) :
    letI := fieldSpecializationAlgebra ℚ ℂ q
    Coalgebra.counit (R := ℂ) (ofFullForm R q x) =
      algebraMap (genericLaurent ℚ) ℂ (Coalgebra.counit (R := genericLaurent ℚ) x) := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  have h : Coalgebra.counit (R := ℂ) ((1 : ℂ) ⊗ₜ[genericLaurent ℚ] x) =
      algebraMap (genericLaurent ℚ) ℂ (Coalgebra.counit (R := genericLaurent ℚ) x) := by
    rw [TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def, mul_one]
  exact h

/-- The counit of the binomial `[K_μ; 0 choose n]` is `1` for `n = 0` and `0` otherwise. -/
theorem counit_binom (μ : Λ) (n : ℕ) :
    Coalgebra.counit (R := ℂ) (binom R q μ n) = if n = 0 then 1 else 0 := by
  let := fieldSpecializationAlgebra ℚ ℂ q
  have h : Coalgebra.counit (R := genericLaurent ℚ)
      (⟨_, kBinom_mem_fullFormOver μ n⟩ :
        fullFormOver (genericLaurent ℚ) (genericParameter ℚ) R) = if n = 0 then 1 else 0 := by
    refine IsFractionRing.injective (genericLaurent ℚ) (RatFunc ℚ)
      ((algebraMap_counit_fullForm _).trans ((counit_kBinom_K μ n).trans ?_))
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  refine (counit_ofFullForm R q _).trans ((congrArg _ h).trans ?_)
  split_ifs
  · exact map_one _
  · exact map_zero _

end LusztigUq

end QuantumGroup

end
