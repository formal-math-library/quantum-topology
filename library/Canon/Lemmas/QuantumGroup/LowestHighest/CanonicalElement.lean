/-
Elements of the canonical basis of the tensor product of a lowest and a highest weight module.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.Integral
import Canon.Lemmas.QuantumGroup.LowestHighest.Limit
import Canon.Lemmas.LinearAlgebra.SubringSpan

/-!
# The canonical basis of the tensor product of a lowest and a highest weight module

Let `V` be the tensor product of the lowest weight module of lowest weight `-n` and the highest
weight module of highest weight `n'`, with extremal vectors `ξ` and `η`.  The member `b ♦ b''` of
the canonical basis of `V`, for elements `b` and `b''` of the canonical basis of `f`, is the vector
that is fixed by the bar map of `V` and congruent to `b ξ ⊗ b'' η` modulo the `ℤ[q]`-span of the
vectors `q (b₁ ξ ⊗ b₂ η)`.

## Main definitions and results

* `QuantumGroup.LowestHighest.IsCanonicalElement`: these vectors.
* `QuantumGroup.LowestHighest.exists_isCanonicalElement`: an element of the canonical basis of `U̇`
  sends `ξ ⊗ η` to such a vector, in all these modules, with the same `b` and `b''`.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open Crystal (regularAtZero evalZero IsOrthonormalAtZero)
open IntegrableModule.RootForm (vector polarization
  linearIndependent_and_span_canonicalBasis_smul_vector)

variable {I : Type*} (C : CartanDatum I) (n n' : I → ℕ)

/-- The tensors `q (b ξ ⊗ b' η)` with `b` and `b'` in the canonical basis of `f`: their span over
`ℤ[q]`. -/
noncomputable def remainder :
    Submodule (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) (Space C n n') :=
  Submodule.span _ {z | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
    ∃ b' ∈ LusztigAlgebraB.canonicalBasis C,
      z = (RatFunc.X : RatFunc ℚ) • ((b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n'))}

/-- The vector `z` is the member of the canonical basis of the tensor product attached to two
members `b` and `b'` of the canonical basis of `f`: it is fixed by the bar map and is `b ξ ⊗ b' η`
plus a combination of the tensors `b₁ ξ ⊗ b₂ η` with coefficients in `q ℤ[q]`. -/
structure IsCanonicalElement (b b' : LusztigAlgebraB C) (z : Space C n n') : Prop where
  /-- The bar map fixes the vector. -/
  bar_eq : bar C n n' z = z
  /-- The leading term. -/
  sub_mem : z - (b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n') ∈ remainder C n n'

/-- The nonzero tensors `b ξ ⊗ b' η` with `b` and `b'` in the canonical basis of `f`. -/
noncomputable def pairVector
    (p : {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} ×
      {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n' ≠ 0}) :
    Space C n n' :=
  ((p.1 : LusztigAlgebraB C) • vector C n) ⊗ₜ[RatFunc ℚ] ((p.2 : LusztigAlgebraB C) • vector C n')

/-- The nonzero tensors `b ξ ⊗ b' η` are orthonormal at `q = 0`. -/
theorem orthonormalAtZero_pairVector :
    IsOrthonormalAtZero (LinearMap.BilinForm.tmul (polarization C n) (polarization C n'))
      (pairVector C n n') :=
  (orthonormalAtZero_smul_vector C n).tmul (orthonormalAtZero_smul_vector C n')

/-- The lattice is spanned by the nonzero tensors `b ξ ⊗ b' η`. -/
theorem lattice_le_span_range :
    lattice C n n' ≤ Submodule.span regularAtZero (Set.range (pairVector C n n')) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨b, hb, b', hb', rfl⟩
  by_cases h1 : b • vector C n = 0
  · rw [h1, TensorProduct.zero_tmul]
    exact zero_mem _
  by_cases h2 : b' • vector C n' = 0
  · rw [h2, TensorProduct.tmul_zero]
    exact zero_mem _
  exact Submodule.subset_span ⟨(⟨b, hb, h1⟩, ⟨b', hb', h2⟩), rfl⟩

/-- The integral form of the tensor product is spanned by the nonzero tensors `b ξ ⊗ b' η`. -/
theorem integralLattice_le_span_range :
    integralLattice C n n' ≤
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (pairVector C n n')) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [← (linearIndependent_and_span_canonicalBasis_smul_vector C n).2] at hx
  rw [← (linearIndependent_and_span_canonicalBasis_smul_vector C n').2] at hy
  refine TensorProduct.tmul_mem_of_mem_span ?_ hx hy
  rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩
  exact Submodule.subset_span ⟨(b, b'), rfl⟩

/-- The vectors `b v` with `b` in the canonical basis of `f` lie in the integral form. -/
theorem smul_vector_mem_integralForm (m : I → ℕ) {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) :
    b • vector C m ∈ IntegrableModule.RootForm.integralForm C m := by
  rw [← (linearIndependent_and_span_canonicalBasis_smul_vector C m).2]
  by_cases h0 : b • vector C m = 0
  · rw [h0]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨b, hb, h0⟩, rfl⟩

/-- A vector of the integral form that is congruent to `0` modulo `q` is a combination of the
tensors `b ξ ⊗ b' η` with coefficients in `q ℤ[q]`. -/
theorem mem_remainder {z : Space C n n'} (hz : z ∈ integralLattice C n n')
    (h0 : z ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n') : z ∈ remainder C n n' := by
  have h1 := (orthonormalAtZero_pairVector C n n').mem_span_X_smul
    (integralLattice_le_span_range C n n' hz)
    (by
      rw [Crystal.mem_X_smul_iff] at h0 ⊢
      exact lattice_le_span_range C n n' h0)
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨p, rfl⟩
  exact ⟨_, p.1.2.1, _, p.2.2.1, rfl⟩

/-- The bar map is compatible with the action of the free algebra on the letters `E_i`, `F_i`. -/
theorem bar_act (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)) (z : Space C n n') :
    bar C n n' (act C n n' a z) = act C n n' (LusztigFree.bar a) (bar C n n' z) := by
  induction a using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    rw [LusztigFree.bar_algebraMap, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, LinearMap.map_smulₛₗ]
  | grade1 s =>
    obtain ⟨e, i⟩ := s
    rw [LusztigFree.bar_ι]
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [act_ι_one, bar_actE]
    · rw [act_ι_neg_one, bar_actF]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

variable {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ)

/-- The bar involution of `U̇` is compatible with the bar map on the vectors `u (ξ ⊗ η)`. -/
theorem bar_onVac (hα : ∀ i j, h i (α j) = C.cartan i j) {lam : X}
    (hn : ∀ i, h i lam = (n' i : ℤ) - n i)
    (u : UdotOver.From C α h (RatFunc ℚ) Udot.indeterminate lam) :
    bar C n n' (onVac C n n' h α hα lam u) =
      onVac C n n' h α hα lam (Udot.barFrom C α h lam u) := by
  obtain ⟨a, rfl⟩ := UdotOver.mkFrom_surjective C α h (RatFunc ℚ) Udot.indeterminate lam u
  rw [Udot.barFrom_mkFrom, onVac_mkFrom C n n' h α hα hn, onVac_mkFrom C n n' h α hα hn, bar_act,
    bar_vac]

/-- A bar-invariant element of the integral form of `U̇` that sends `1 ⊗ 1` to a vector congruent to
`b ⊗ b'` modulo `q` sends `ξ ⊗ η` to the member of the canonical basis attached to `b` and `b'`. -/
theorem isCanonicalElement_onVac (hα : ∀ i j, h i (α j) = C.cartan i j) {lam mu : X}
    {β : AUdot.Hom C α h lam mu} (hβ : Udot.barFrom C α h lam β.1.1 = β.1.1)
    {b b' : LusztigAlgebraB C} (hb : b ∈ LusztigAlgebraB.canonicalBasis C)
    (hb' : b' ∈ LusztigAlgebraB.canonicalBasis C)
    (ht : Udot.TensorRep.toTensor C α h hα lam β.1.1 - b ⊗ₜ[RatFunc ℚ] b' ∈
      (RatFunc.X : RatFunc ℚ) • limitLattice C) (hn : ∀ i, h i lam = (n' i : ℤ) - n i) :
    IsCanonicalElement C n n' b b' (onVac C n n' h α hα lam β.1.1) := by
  refine ⟨by rw [bar_onVac C n n' α h hα hn, hβ], ?_⟩
  have h1 : onVac C n n' h α hα lam β.1.1 - (b • vector C n) ⊗ₜ[RatFunc ℚ] (b' • vector C n') ∈
      (RatFunc.X : RatFunc ℚ) • lattice C n n' := toSpace_sub_mem C n n' hb hb' ht
  exact mem_remainder C n n' (sub_mem (onVac_mem_integralLattice C n n' h α hα hn β)
    (Submodule.subset_span ⟨_, smul_vector_mem_integralForm C n hb, _,
      smul_vector_mem_integralForm C n' hb', rfl⟩)) h1

/-- **The canonical basis of `U̇` at the finite levels**: an element of the canonical basis of `U̇`
sends `ξ ⊗ η` to the member `b ♦ b'` of the canonical basis of the tensor product, for two members
`b` and `b'` of the canonical basis of `f` that do not depend on the weights `n` and `n'`. -/
theorem exists_isCanonicalElement {lam mu : X} {β : AUdot.Hom C α h lam mu}
    (hβ : β ∈ AUdot.canonicalBasis C α h lam mu) :
    ∃ b ∈ LusztigAlgebraB.canonicalBasis C, ∃ b' ∈ LusztigAlgebraB.canonicalBasis C,
      ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
        IsCanonicalElement C n n' b b' (onVac C n n' h α hβ.1 lam β.1.1) := by
  obtain ⟨b, hb, b', hb', ht⟩ := exists_toTensor_sub_mem C α h hβ.1 hβ
  exact ⟨b, hb, b', hb', fun n n' hn => isCanonicalElement_onVac C n n' α h hβ.1
    (congrArg Subtype.val hβ.2.1) hb hb' ht hn⟩

end LowestHighest

end QuantumGroup
