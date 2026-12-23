/-
Elements of `f ⊗ f` are detected by the tensor products of lowest and highest weight modules.
-/
import Canon.Lemmas.QuantumGroup.LowestHighest.CanonicalElement
import Canon.Lemmas.Crystal.Loop.Singular

/-!
# The tensor products of lowest and highest weight modules detect `f ⊗ f`

Fix a weight `lam`.  An element of `f ⊗ f` whose images in all tensor products of the lowest weight
module of lowest weight `-n` and the highest weight module of highest weight `n'`, with
`n' - n = lam`, are congruent to `0` modulo `q` is itself congruent to `0` modulo `q`; if the images
vanish, the element is `0`.

## Main results

* `QuantumGroup.LowestHighest.mem_X_smul_limitLattice`: congruences modulo `q` are detected.
* `QuantumGroup.LowestHighest.eq_zero_of_forall_toSpace_eq_zero`: elements are detected.
-/

open scoped TensorProduct Pointwise

namespace QuantumGroup

namespace LowestHighest

open Crystal (regularAtZero evalZero IsOrthonormalAtZero)
open IntegrableModule.RootForm (vector polarization)

variable {I : Type*} (C : CartanDatum I)

/-- A vector congruent to `0` modulo `q` has square length `0` at `q = 0`. -/
theorem evalZero_polarization_eq_zero (n n' : I → ℕ) {z : Space C n n'}
    (hz : z ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n') :
    evalZero (LinearMap.BilinForm.tmul (polarization C n) (polarization C n') z z) = 0 := by
  classical
  rw [Crystal.mem_X_smul_iff] at hz
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (lattice_le_span_range C n n' hz)
  have hG := orthonormalAtZero_pairVector C n n'
  have h1 := (Crystal.evalZero_bilin_sum_smul_self _ _ hG.regular hG.evalZero_eq_ite c.support
    (fun j => (c j : RatFunc ℚ)) fun j _ => (c j).2).1
  have e : (c.sum fun j a => a • pairVector C n n' j) =
    ∑ j ∈ c.support, ((c j : RatFunc ℚ)) • pairVector C n n' j := rfl
  rw [← e, hc] at h1
  have h2 : LinearMap.BilinForm.tmul (polarization C n) (polarization C n') z z = RatFunc.X *
      (RatFunc.X * LinearMap.BilinForm.tmul (polarization C n) (polarization C n')
        ((RatFunc.X : RatFunc ℚ)⁻¹ • z) ((RatFunc.X : RatFunc ℚ)⁻¹ • z)) := by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel_left₀ RatFunc.X_ne_zero, mul_inv_cancel_left₀ RatFunc.X_ne_zero]
  rw [h2, Crystal.evalZero_X_mul (mul_mem Crystal.X_mem_regularAtZero h1)]

/-- The members of the canonical basis of `f` are not `0`. -/
theorem ne_zero_of_mem_canonicalBasis {b : LusztigAlgebraB C}
    (hb : b ∈ LusztigAlgebraB.canonicalBasis C) : b ≠ 0 := fun h0 =>
  LusztigAlgebraB.form_self_ne_zero_of_mem_canonicalBasis C hb (by rw [h0, map_zero])

variable {X : Type*} [AddCommGroup X] (h : I → X →+ ℤ)

/-- A combination of the tensors `b ⊗ b'` with coefficients regular at `q = 0` and not all `0` there
is not congruent to `0` modulo `q` in the tensor product of a lowest and a highest weight module of
large weights. -/
theorem exists_toSpace_not_mem (lam : X) (s : Finset (BasisPair C)) (a : BasisPair C → RatFunc ℚ)
    (ha : ∀ p ∈ s, a p ∈ regularAtZero) (h0 : ∃ p ∈ s, evalZero (a p) ≠ 0) :
    ∃ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) ∧
      toSpace C n n' (∑ p ∈ s, a p • pairTensor C p) ∉
        (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  classical
  have hw : ∀ b : LusztigAlgebraB.canonicalBasis C,
      ∃ ν, (b : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C ν := fun b =>
    (LusztigAlgebraB.canonicalBasis_subset_signedBasis C b.2).1
  choose ν hν using hw
  let N : I → ℕ := fun i => ∑ p ∈ s, (ν p.1 i + ν p.2 i)
  let n : I → ℕ := fun i => N i + (-(h i lam)).toNat
  let n' : I → ℕ := fun i => N i + (h i lam).toNat
  have hN : ∀ p ∈ s, ∀ i, ν p.1 i + ν p.2 i ≤ N i := fun p hp i =>
    Finset.single_le_sum (f := fun p => ν p.1 i + ν p.2 i) (fun _ _ => Nat.zero_le _) hp
  refine ⟨n, n', fun i => ?_, fun hmem => ?_⟩
  · simp only [n, n']
    push_cast
    omega
  have h1 : ∀ p ∈ s, (p.1 : LusztigAlgebraB C) • vector C n ≠ 0 := fun p hp => by
    rw [Ne, IntegrableModule.RootForm.smul_vector_eq_zero_iff_of_le C n (η := ν p.1) (fun i => ?_)
      (hν p.1)]
    · exact ne_zero_of_mem_canonicalBasis C p.1.2
    · have := hN p hp i
      simp only [n]
      omega
  have h2 : ∀ p ∈ s, (p.2 : LusztigAlgebraB C) • vector C n' ≠ 0 := fun p hp => by
    rw [Ne, IntegrableModule.RootForm.smul_vector_eq_zero_iff_of_le C n' (η := ν p.2) (fun i => ?_)
      (hν p.2)]
    · exact ne_zero_of_mem_canonicalBasis C p.2.2
    · have := hN p hp i
      simp only [n']
      omega
  let v : BasisPair C → Space C n n' :=
    fun p => ((p.1 : LusztigAlgebraB C) • vector C n) ⊗ₜ[RatFunc ℚ]
      ((p.2 : LusztigAlgebraB C) • vector C n')
  have h3 : ∑ p ∈ s, a p • v p ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
    have h4 : ∑ p ∈ s, a p • (toSpace C n n' (pairTensor C p) - v p) ∈
        (RatFunc.X : RatFunc ℚ) • lattice C n n' := sum_mem fun p hp =>
      Submodule.smul_mem _ (⟨a p, ha p hp⟩ : regularAtZero)
        (toSpace_tmul_sub_mem C n n' p.1.2 p.2.2)
    have h5 := sub_mem hmem h4
    rw [map_sum, ← Finset.sum_sub_distrib] at h5
    refine (congrArg (· ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n')
      (Finset.sum_congr rfl fun p _ => ?_)).mp h5
    rw [map_smul, smul_sub, sub_sub_cancel]
  let f : s → {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0} ×
      {b : LusztigAlgebraB C // b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n' ≠ 0} :=
    fun p => (⟨p.1.1, p.1.1.2, h1 p.1 p.2⟩, ⟨p.1.2, p.1.2.2, h2 p.1 p.2⟩)
  have hf : Function.Injective f := fun p r hpr => by
    have e1 := congrArg (fun x => (x.1 : LusztigAlgebraB C)) hpr
    have e2 := congrArg (fun x => (x.2 : LusztigAlgebraB C)) hpr
    exact Subtype.ext (Prod.ext (Subtype.ext e1) (Subtype.ext e2))
  have hG := orthonormalAtZero_pairVector C n n'
  have h6 := (Crystal.evalZero_bilin_sum_smul_self _ (fun p : s => pairVector C n n' (f p))
    (fun _ _ => hG.regular _ _) (fun j k => by
      split_ifs with hjk
      exacts [hjk ▸ hG.diag _, hG.offDiag _ _ fun e => hjk (hf e)]) Finset.univ (fun p : s => a p)
    fun p _ => ha p p.2).2
  have h7 : ∑ p : s, a p • pairVector C n n' (f p) = ∑ p ∈ s, a p • v p :=
    Finset.sum_coe_sort s fun p => a p • v p
  rw [h7, evalZero_polarization_eq_zero C n n' h3] at h6
  obtain ⟨p, hp, hpne⟩ := h0
  exact hpne (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h6.symm ⟨p, hp⟩
      (Finset.mem_univ _)))

/-- A nonzero element of `f ⊗ f` becomes, after multiplication with a power of `q`, an element of
the lattice with a nonzero image modulo `q` in the tensor product of a lowest and a highest weight
module. -/
theorem exists_zpow_smul_mem (lam : X) {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ≠ 0) :
    ∃ k : ℤ, (RatFunc.X : RatFunc ℚ) ^ k • t ∈ limitLattice C ∧
      ∃ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) ∧
        toSpace C n n' ((RatFunc.X : RatFunc ℚ) ^ k • t) ∉
          (RatFunc.X : RatFunc ℚ) • lattice C n n' := by
  have h1 : t ∈ Submodule.span (RatFunc ℚ) (Set.range (pairTensor C)) := by
    rw [span_range_canonicalBasis_tmul]
    trivial
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h1
  have h2 : ∃ p ∈ c.support, c p ≠ 0 := by
    by_contra hall
    push Not at hall
    refine ht (hc ▸ Finset.sum_eq_zero fun p hp => ?_)
    dsimp only
    rw [hall p hp, zero_smul]
  obtain ⟨k, hk, hk0⟩ := Crystal.exists_X_zpow_mul_mem_regularAtZero c.support c h2
  have h3 : (RatFunc.X : RatFunc ℚ) ^ k • t =
      ∑ p ∈ c.support, (RatFunc.X ^ k * c p) • pairTensor C p := by
    rw [← hc, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_smul _ _ _
  refine ⟨k, ?_, ?_⟩
  · rw [h3]
    exact sum_mem fun p hp => Submodule.smul_mem _ (⟨_, hk p hp⟩ : regularAtZero)
      (Submodule.subset_span ⟨p, rfl⟩)
  · rw [h3]
    exact exists_toSpace_not_mem C h lam c.support (fun p => RatFunc.X ^ k * c p) hk hk0

/-- An element of `f ⊗ f` whose images in the tensor products of a lowest and a highest weight
module are congruent to `0` modulo `q` is congruent to `0` modulo `q`. -/
theorem mem_X_smul_limitLattice (lam : X)
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) →
      toSpace C n n' t ∈ (RatFunc.X : RatFunc ℚ) • lattice C n n') :
    t ∈ (RatFunc.X : RatFunc ℚ) • limitLattice C := by
  by_cases h0 : t = 0
  · rw [h0]
    exact zero_mem _
  obtain ⟨k, hk, n, n', hn, hk'⟩ := exists_zpow_smul_mem C h lam h0
  have h1 : k ≤ -1 := by
    by_contra hneg
    refine hk' ?_
    rw [map_smul]
    exact Crystal.X_zpow_smul_mem_X_smul _ (by omega) (ht n n' hn)
  have h2 : t = (RatFunc.X : RatFunc ℚ) • ((RatFunc.X : RatFunc ℚ) ^ (-k - 1) •
      ((RatFunc.X : RatFunc ℚ) ^ k • t)) := by
    rw [smul_smul, smul_smul, ← zpow_one_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]
    have h3 : 1 + (-k - 1) + k = 0 := by ring
    rw [h3, zpow_zero, one_smul]
  rw [h2]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _
    (⟨_, Crystal.X_zpow_mem_regularAtZero (by omega)⟩ : regularAtZero) hk)

/-- An element of `f ⊗ f` whose images in the tensor products of a lowest and a highest weight
module vanish is `0`. -/
theorem eq_zero_of_forall_toSpace_eq_zero (lam : X)
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : ∀ n n' : I → ℕ, (∀ i, h i lam = (n' i : ℤ) - n i) → toSpace C n n' t = 0) : t = 0 := by
  by_contra h0
  obtain ⟨k, -, n, n', hn, hk'⟩ := exists_zpow_smul_mem C h lam h0
  refine hk' ?_
  rw [map_smul, ht n n' hn, smul_zero]
  exact zero_mem _

end LowestHighest

end QuantumGroup
