import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Graded.Bialgebra
import Canon.Published5.FilteredBialgebra

/-!
# Filtered bases of bialgebras

The filtered bases of `GarsideBaxter.FiniteGeneration.Pointed.FilteredBasis` are those of
`Published5.IsFilteredBasis`.

## Main statements

* `Published5.above_tensor_eq_tensorAntidiagonal`: the weight filtration of a tensor square.
* `Published5.isFilteredBasis_iff_exists_filteredBasis`: the two notions agree.
-/

open TensorProduct Coalgebra

namespace Published5

open GarsideBaxter.FiniteGeneration.Pointed

/-- The weight filtration of the tensor square of a weighted basis is the filtration that the
weight filtration of the space induces on the tensor square. -/
theorem above_tensor_eq_tensorAntidiagonal {k M σ : Type*} [Field k] [AddCommGroup M] [Module k M]
    (B : WeightedBasis k M σ) (n : ℕ) :
    (B.tensor B).above n = Submodule.tensorAntidiagonal B.above n := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun pq hpq => Submodule.map₂_le.2 ?_)
  · rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    change n ≤ B.weight i + B.weight j at hij
    rw [WeightedBasis.tensor_basis]
    refine Submodule.mem_iSup_of_mem (min (B.weight i) n, n - min (B.weight i) n)
      (Submodule.mem_iSup_of_mem (by omega) (Submodule.apply_mem_map₂ _ ?_ ?_))
    · exact B.basis_mem_above (min_le_left _ _)
    · exact B.basis_mem_above (by omega)
  · intro x hx y hy
    rw [← hpq]
    exact WeightedBasis.tmul_mem_above hx hy

variable {k A σ : Type*} [Field k] [Ring A] [Bialgebra k A]

/-- **A basis with weights underlies a filtered basis in the sense of `GarsideBaxter` if and only if
it is a filtered basis in the sense of `Published5`.** -/
theorem isFilteredBasis_iff_exists_filteredBasis (b : Module.Basis σ k A) (w : σ → ℕ) :
    IsFilteredBasis b w ↔ ∃ D : FilteredBasis k A σ, D.basis = b ∧ D.weight = w := by
  constructor
  · intro h
    let B : WeightedBasis k A σ := ⟨b, w⟩
    refine ⟨{ B with
      mul_mem := fun i j => h.mul_le _ _
        (Submodule.mul_mem_mul (B.basis_mem_above le_rfl) (B.basis_mem_above le_rfl))
      comul_mem := fun i => ?_
      counit_eq_zero := h.counit_eq_zero }, rfl, rfl⟩
    rw [above_tensor_eq_tensorAntidiagonal]
    exact h.comul_mem _ _ (B.basis_mem_above le_rfl)
  · rintro ⟨D, rfl, rfl⟩
    refine {
      one_mem := ?_
      mul_le := fun p q => Submodule.mul_le.2 fun a ha b hb => D.isFiltered_mul.apply_mem
        (WeightedBasis.tmul_mem_above ha hb)
      comul_mem := fun n a ha => ?_
      counit_eq_zero := D.counit_eq_zero }
    · change (1 : A) ∈ D.toWeightedBasis.above 0
      rw [D.toWeightedBasis.above_zero]
      trivial
    · have h := D.isFiltered_comul.apply_mem ha
      rwa [above_tensor_eq_tensorAntidiagonal] at h

end Published5
