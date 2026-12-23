/-
The members of the canonical basis of the tensor product of a lowest and a highest weight module are
determined by their leading terms.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Support
import Canon.Lemmas.QuantumGroup.LowestHighest.CanonicalElement
import Canon.Lemmas.Tilting.Ribbon.TensorBar

/-!
# Uniqueness of the canonical basis of the tensor product

The bar map of the tensor product of a lowest and a highest weight module fixes a tensor
`b ξ ⊗ b' η` modulo tensors whose first factor has a smaller height.  So a vector that is fixed by
the bar map and is a combination of these tensors with coefficients in `q ℤ[q]` vanishes, and at
most one vector is the member of the canonical basis attached to `b` and `b'`.

## Main definitions and results

* `QuantumGroup.LowestHighest.lowSpace`: the tensors whose first factor has a small height.
* `QuantumGroup.LowestHighest.IsCanonicalElement.unique`: the uniqueness.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open IntegrableModule (smul_vector_mem_weightSpace)
open IntegrableModule.RootForm (vector polarization raiseHom_mem_weightSpace
  raiseHom_eq_zero_of_not_le polarization_eq_zero_of_mem_weightSpace quasiRBarCoeff_zero)

variable {I : Type*} (C : CartanDatum I) (n n' : I → ℕ)

/-- The span of the tensors whose first factor is a vector of height less than `N`. -/
noncomputable def lowSpace (N : ℕ) : Submodule (RatFunc ℚ) (Space C n n') :=
  Submodule.span (RatFunc ℚ) {z | ∃ ν : I →₀ ℕ, ν.degree < N ∧
    ∃ x ∈ IntegrableModule.RootForm.weightSpace C n ν, ∃ y, z = x ⊗ₜ[RatFunc ℚ] y}

/-- The operators `∑ b⁺ ⊗ (b*)⁺` of nonzero weight lower the height of the first factor. -/
theorem canonicalPair_tmul_mem_lowSpace {κ ν : I →₀ ℕ} (hκ : κ ≠ 0)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ν)
    (y : IntegrableModule.RootForm C n') :
    canonicalPair C n n' κ (x ⊗ₜ[RatFunc ℚ] y) ∈ lowSpace C n n' ν.degree := by
  by_cases hle : κ ≤ ν
  · obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C κ
    rw [canonicalPair, ← hs]
    clear hs
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, LinearMap.zero_apply]
      exact zero_mem _
    | tmul a b =>
      rw [TensorProduct.map_tmul, raisePair_tmul, TensorProduct.map_tmul]
      refine Submodule.subset_span ⟨ν - κ, ?_, _, raiseHom_mem_weightSpace C n a.2 hx, _, rfl⟩
      have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add] at h1
      have h2 : κ.degree ≠ 0 := fun h0 => hκ ((Finsupp.degree_eq_zero_iff κ).1 h0)
      omega
    | add s t hs ht =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact add_mem hs ht
  · rw [canonicalPair_tmul_eq_zero C n n' κ x y fun a ha =>
      raiseHom_eq_zero_of_not_le C n hle ha hx]
    exact zero_mem _

/-- The quasi-R-matrix fixes a tensor modulo tensors whose first factor has a smaller height. -/
theorem quasiR_tmul_sub_mem_lowSpace {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ν) (y : IntegrableModule.RootForm C n') :
    quasiR C n n' (x ⊗ₜ[RatFunc ℚ] y) - x ⊗ₜ[RatFunc ℚ] y ∈ lowSpace C n n' ν.degree := by
  classical
  have h0 : canonicalPair C n n' 0 (x ⊗ₜ[RatFunc ℚ] y) = x ⊗ₜ[RatFunc ℚ] y := by
    rw [canonicalPair, LusztigAlgebraB.canonicalElement_zero, raisePair_tmul, map_one, map_one,
      TensorProduct.map_one, Module.End.one_apply]
  have hfin := finite_support_canonicalPair C n n' (IntegrableModule.Carrier.quasiRBarCoeff C)
    (x ⊗ₜ[RatFunc ℚ] y)
  rw [quasiR_apply, finsum_eq_sum_of_support_subset (s := insert 0 hfin.toFinset) _
    (by rw [Finset.coe_insert, hfin.coe_toFinset]; exact Set.subset_insert _ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _),
    quasiRBarCoeff_zero, one_smul, h0,
    add_sub_cancel_left]
  exact sum_mem fun κ hκ => Submodule.smul_mem _ _
    (canonicalPair_tmul_mem_lowSpace C n n' (Finset.ne_of_mem_erase hκ) hx y)

/-- Tensors whose first factor has a smaller height are orthogonal to those with a first factor of a
given height. -/
theorem tmul_polarization_eq_zero {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ IntegrableModule.RootForm.weightSpace C n ν) (y : IntegrableModule.RootForm C n')
    {z : Space C n n'} (hz : z ∈ lowSpace C n n' ν.degree) :
    LinearMap.BilinForm.tmul (polarization C n) (polarization C n') z (x ⊗ₜ[RatFunc ℚ] y) = 0 := by
  unfold lowSpace at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨ρ, hρ, a, ha, b, rfl⟩ := hz
    have h1 : ρ ≠ ν := fun h0 => hρ.ne (h0 ▸ rfl)
    rw [LinearMap.BilinForm.tensorDistrib_tmul,
      polarization_eq_zero_of_mem_weightSpace C n ha hx h1, smul_zero]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]

/-- The bar map fixes a tensor `b ξ ⊗ b' η` modulo tensors whose first factor has a smaller height.
-/
theorem bar_pairVector_sub_mem_lowSpace
    (r : {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} ×
      {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n' ≠ 0}) :
    bar C n n' (pairVector C n n' r) - pairVector C n n' r ∈
      lowSpace C n n' (degreeOf C ⟨r.1.1, r.1.2.1⟩).degree := by
  have hB := (LusztigAlgebraB.isCanonicalBasisUpToSign_canonicalBasis C).2.2.1
  rw [pairVector, bar_apply, barTensor_tmul, IntegrableModule.RootForm.bar_smul_vector,
    IntegrableModule.RootForm.bar_smul_vector, hB _ r.1.2.1, hB _ r.2.2.1]
  exact quasiR_tmul_sub_mem_lowSpace C n n' (smul_vector_mem_weightSpace C n
    (mem_weightSpace_degreeOf C ⟨r.1.1, r.1.2.1⟩)) _

/-- A vector that is fixed by the bar map and is a combination of the tensors `b ξ ⊗ b' η` with
coefficients in `q ℤ[q]` vanishes. -/
theorem eq_zero_of_mem_remainder {z : Space C n n'} (hz : z ∈ remainder C n n')
    (hbar : bar C n n' z = z) : z = 0 := by
  classical
  have h1 : z ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      (Set.range fun r => (RatFunc.X : RatFunc ℚ) • pairVector C n n' r) := by
    refine Submodule.span_le.2 ?_ hz
    rintro _ ⟨b, hb, b', hb', rfl⟩
    by_cases h1 : b • vector C n = 0
    · rw [h1, TensorProduct.zero_tmul, smul_zero]
      exact zero_mem _
    by_cases h2 : b' • vector C n' = 0
    · rw [h2, TensorProduct.tmul_zero, smul_zero]
      exact zero_mem _
    exact Submodule.subset_span ⟨(⟨b, hb, h1⟩, ⟨b', hb', h2⟩), rfl⟩
  obtain ⟨c, hc, rfl⟩ := Submodule.exists_linearCombination_eq_of_mem_span (K := RatFunc ℚ) h1
  by_contra hne
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image c.support
    (fun r => (degreeOf C ⟨r.1.1, r.1.2.1⟩).degree)
    (Finsupp.support_nonempty_iff.2 fun h0 => hne (by rw [h0, map_zero]))
  let M := (degreeOf C ⟨r.1.1, r.1.2.1⟩).degree
  let e : _ → RatFunc ℚ := fun s => ratFuncBar (c s * RatFunc.X) - c s * RatFunc.X
  have hmono : ∀ {k : ℕ}, k ≤ M → lowSpace C n n' k ≤ lowSpace C n n' M := fun hk =>
    Submodule.span_mono fun _ ⟨ν, hν, h⟩ => ⟨ν, hν.trans_le hk, h⟩
  have h2 : ∑ s ∈ c.support, e s • pairVector C n n' s ∈ lowSpace C n n' M := by
    have h3 : ∑ s ∈ c.support, e s • pairVector C n n' s =
        -∑ s ∈ c.support, ratFuncBar (c s * RatFunc.X) •
          (bar C n n' (pairVector C n n' s) - pairVector C n n' s) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at hbar
      rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib, ← hbar]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_smul, LinearMap.map_smulₛₗ, smul_sub, sub_smul]
      abel
    rw [h3]
    exact neg_mem (sum_mem fun s hs => Submodule.smul_mem _ _
      (hmono (hmax s hs) (bar_pairVector_sub_mem_lowSpace C n n' s)))
  have hw : ∀ s : {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧
      b • vector C n ≠ 0}, (s : LusztigAlgebraB C) • vector C n ∈
        IntegrableModule.RootForm.weightSpace C n (degreeOf C ⟨s.1, s.2.1⟩) := fun s =>
    smul_vector_mem_weightSpace C n (mem_weightSpace_degreeOf C ⟨s.1, s.2.1⟩)
  have h4 : ∑ s ∈ c.support with (degreeOf C ⟨s.1.1, s.1.2.1⟩).degree = M,
      e s • pairVector C n n' s ∈ lowSpace C n n' M := by
    rw [← Finset.sum_filter_add_sum_filter_not c.support
      fun s => (degreeOf C ⟨s.1.1, s.1.2.1⟩).degree = M] at h2
    refine (Submodule.add_mem_iff_left _ (sum_mem fun s hs => Submodule.smul_mem _ _ ?_)).1 h2
    rw [Finset.mem_filter] at hs
    exact Submodule.subset_span ⟨_, (hmax s hs.1).lt_of_ne hs.2, _, hw s.1, _, rfl⟩
  have h5 := (orthonormalAtZero_pairVector C n n').eq_zero_of_form_sum_self
    (c.support.filter fun s => (degreeOf C ⟨s.1.1, s.1.2.1⟩).degree = M) e (by
      conv_lhs => rw [map_sum]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_filter] at hs
      rw [map_smul, pairVector, tmul_polarization_eq_zero C n n' (hw s.1) _ (by rwa [hs.2]),
        smul_zero]) r (Finset.mem_filter.2 ⟨hr, rfl⟩)
  obtain ⟨y, hy⟩ := hc r
  have h6 : (y : RatFunc ℚ) = c r := hy
  have h7 := mem_regularAtZero_of_mem_adjoin_X y.2
  have h8 : (y : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (X_mem_laurentSubalgebra ℤ)) y.2
  rw [h6] at h7 h8
  have h9 : c r * RatFunc.X = 0 := by
    refine _root_.Crystal.eq_zero_of_mem_laurentSubalgebra_of_bar_mem
      (mem_laurentSubalgebra_rat_of_mem_int (mul_mem h8 (X_mem_laurentSubalgebra ℤ))) h7
      (mul_comm _ _) ?_
    rw [sub_eq_zero.1 h5]
    exact mul_mem h7 _root_.Crystal.X_mem_regularAtZero
  exact Finsupp.mem_support_iff.1 hr ((mul_eq_zero.1 h9).resolve_right RatFunc.X_ne_zero)

/-- **Uniqueness**: at most one vector is the member of the canonical basis attached to `b` and
`b'`. -/
theorem IsCanonicalElement.unique {b b' : LusztigAlgebraB C} {z z' : Space C n n'}
    (hz : IsCanonicalElement C n n' b b' z) (hz' : IsCanonicalElement C n n' b b' z') : z = z' := by
  refine sub_eq_zero.1 (eq_zero_of_mem_remainder C n n' ?_ ?_)
  · have h1 := _root_.sub_mem hz.sub_mem hz'.sub_mem
    rwa [sub_sub_sub_cancel_right] at h1
  · rw [map_sub, hz.bar_eq, hz'.bar_eq]

end LowestHighest

end QuantumGroup
