/-
The ranks of the weight spaces determine the multiplicities of the modules `V_n`.
-/
import Canon.Lemmas.RepresentationRing.Semisimple
import Mathlib.Data.Nat.Dist

/-!
# Characters of representations of `U_h(sl₂)`

Let `h` be the operator of the generator `H` on a free module `V` of finite rank over `ℚ⟦X⟧`.  In a
basis of weight vectors, the rank of a weight space of `V` is the number of basis vectors of this
weight.  So in a direct sum of modules `V_n`, the number of summands `V_k` is the difference of the
ranks of the weight spaces of `k` and `k + 2`.  Hence the multiplicities of a decomposition are
determined by `V`, and we find those of the tensor product of `V_m` and `V_n`.

## Main results

* `ComparisonTheorems.RepresentationRing.finrank_weightSpace`: the rank of a weight space.
* `ComparisonTheorems.RepresentationRing.exists_equiv_summands`: uniqueness of the multiplicities.
* `ComparisonTheorems.RepresentationRing.exists_equiv_of_basis_prod`: the Clebsch–Gordan multiplicities.
-/

open PowerSeries QuantumSl2 QuantumSl2.UhRibbon

noncomputable section

namespace ComparisonTheorems.RepresentationRing

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V] {h : Module.End ℚ⟦X⟧ V}

section Basis

variable {ι : Type*} (b : Module.Basis ι ℚ⟦X⟧ V) {w : ι → ℤ}

/-- A weight space is spanned by the basis vectors of this weight. -/
theorem weightSpace_eq_span (hb : ∀ i, b i ∈ weightSpace h (w i)) (l : ℤ) :
    weightSpace h l = Submodule.span ℚ⟦X⟧ (Set.range fun i : {i // w i = l} => b i) := by
  have hrange : (Set.range fun i : {i // w i = l} => b i) = b '' {i | w i = l} := by
    rw [Set.image_eq_range]
    rfl
  rw [hrange]
  refine le_antisymm (fun x hx => b.mem_span_image.2 fun i hi => ?_)
    (Submodule.span_le.2 ?_)
  · rw [mem_weightSpace] at hx
    have hrepr : ∀ y, b.repr (h y) i = (w i : ℚ⟦X⟧) * b.repr y i := fun y => by
      have key : Finsupp.lapply i ∘ₗ b.repr.toLinearMap ∘ₗ h =
          (w i : ℚ⟦X⟧) • (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) := b.ext fun j => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
          mem_weightSpace.1 (hb j), map_smul, b.repr_self, Finsupp.lapply_apply, smul_eq_mul]
        rcases eq_or_ne j i with rfl | hij
        · rfl
        · rw [Finsupp.single_eq_of_ne' hij, mul_zero, mul_zero]
      exact LinearMap.congr_fun key y
    have h1 := hrepr x
    rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at h1
    have h2 := congrArg constantCoeff (h1.resolve_right (Finsupp.mem_support_iff.1 hi))
    rw [map_sub, map_intCast, map_intCast, map_zero, sub_eq_zero] at h2
    exact_mod_cast h2.symm
  · rintro _ ⟨i, rfl, rfl⟩
    exact hb i

/-- **The character**: the rank of a weight space is the number of basis vectors of this weight. -/
theorem finrank_weightSpace [Fintype ι] (hb : ∀ i, b i ∈ weightSpace h (w i)) (l : ℤ) :
    Module.finrank ℚ⟦X⟧ (weightSpace h l) = Fintype.card {i // w i = l} := by
  rw [weightSpace_eq_span b hb]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

end Basis

/-! ### Direct sums of modules `V_n` -/

/-- The number of the basis vectors of `V_n` of weight `k ≥ 0`. -/
theorem sum_weight_eq (n k : ℕ) : (∑ j : Fin (n + 1), if (n : ℤ) - 2 * (j : ℕ) = k then 1 else 0) =
    if k ≤ n ∧ n % 2 = k % 2 then 1 else 0 := by
  by_cases hk : k ≤ n ∧ n % 2 = k % 2
  · rw [if_pos hk, Finset.sum_eq_single ⟨(n - k) / 2, by omega⟩]
    · rw [if_pos (by dsimp only; omega)]
    · exact fun j _ hj => if_neg fun h' => hj (Fin.ext (by dsimp only; omega))
    · simp
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun j _ => if_neg fun h' => hk (by omega)

section Decomposition

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}
  (Φ : V ≃ₗ[ℚ⟦X⟧] ((i : ι) → Fin (n i + 1) → ℚ⟦X⟧))

/-- The rank of the weight space of `k ≥ 0` in a direct sum of modules `V_n`. -/
theorem finrank_weightSpace_of_equiv
    (hΦ : ∀ x i, Φ (h x) i = (repGen (n i) (0, .H)).mulVec (Φ x i)) (k : ℕ) :
    Module.finrank ℚ⟦X⟧ (weightSpace h k) =
      ∑ i, if k ≤ n i ∧ n i % 2 = k % 2 then 1 else 0 := by
  classical
  let b := (Pi.basis fun i => Pi.basisFun ℚ⟦X⟧ (Fin (n i + 1))).map Φ.symm
  have hb : ∀ x, b x ∈ weightSpace h ((n x.1 : ℤ) - 2 * (x.2 : ℕ)) := fun ⟨i, j⟩ => by
    rw [mem_weightSpace]
    refine Φ.injective (funext fun i' => funext fun j' => ?_)
    rw [hΦ, repGen_H_mulVec, map_smul, Module.Basis.map_apply, Φ.apply_symm_apply, Pi.basis_apply,
      Pi.basisFun_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne i' i with rfl | hi
    · rw [Pi.single_eq_same]
      rcases eq_or_ne j' j with rfl | hj
      · rfl
      · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
    · rw [Pi.single_eq_of_ne hi, Pi.zero_apply, mul_zero, mul_zero]
  rw [finrank_weightSpace b hb, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => sum_weight_eq (n i) k

/-- The number of the summands `V_k` is the difference of the ranks of two weight spaces. -/
theorem card_summands [DecidableEq ι]
    (hΦ : ∀ x i, Φ (h x) i = (repGen (n i) (0, .H)).mulVec (Φ x i)) (k : ℕ) :
    Fintype.card {i // n i = k} + Module.finrank ℚ⟦X⟧ (weightSpace h (k + 2)) =
      Module.finrank ℚ⟦X⟧ (weightSpace h k) := by
  have h2 := finrank_weightSpace_of_equiv Φ hΦ (k + 2)
  rw [Nat.cast_add, Nat.cast_ofNat] at h2
  rw [h2, finrank_weightSpace_of_equiv Φ hΦ k, Fintype.card_subtype, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

/-- **Uniqueness of the multiplicities**: two decompositions of a representation into modules `V_n`
have the same summands up to a permutation. -/
theorem exists_equiv_summands {κ : Type*} [Fintype κ] {m : κ → ℕ}
    (Ψ : V ≃ₗ[ℚ⟦X⟧] ((i : κ) → Fin (m i + 1) → ℚ⟦X⟧))
    (hΦ : ∀ x i, Φ (h x) i = (repGen (n i) (0, .H)).mulVec (Φ x i))
    (hΨ : ∀ x i, Ψ (h x) i = (repGen (m i) (0, .H)).mulVec (Ψ x i)) :
    ∃ σ : ι ≃ κ, ∀ i, m (σ i) = n i := by
  classical
  have hcard : ∀ k, Fintype.card {i // n i = k} = Fintype.card {i // m i = k} := fun k =>
    Nat.add_right_cancel ((card_summands Φ hΦ k).trans (card_summands Ψ hΨ k).symm)
  exact ⟨Equiv.ofFiberEquiv fun k => Fintype.equivOfCardEq (hcard k), Equiv.ofFiberEquiv_map _⟩

end Decomposition

/-! ### The tensor product of `V_m` and `V_n` -/

/-- The number of the pairs of basis vectors of `V_m` and `V_n` of total weight `k ≥ 0`. -/
theorem sum_weight_prod_eq (m n k : ℕ) :
    (∑ x : Fin (m + 1) × Fin (n + 1),
      if ((m : ℤ) - 2 * (x.1 : ℕ)) + ((n : ℤ) - 2 * (x.2 : ℕ)) = k then 1 else 0) =
    if k ≤ m + n ∧ (m + n) % 2 = k % 2 then min m ((m + n - k) / 2) + 1 - ((m + n - k) / 2 - n)
      else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hk : k ≤ m + n ∧ (m + n) % 2 = k % 2
  · rw [if_pos hk]
    set s := (m + n - k) / 2 with hs
    have hrow : ∀ i : Fin (m + 1), (∑ j : Fin (n + 1),
        if ((m : ℤ) - 2 * (i : ℕ)) + ((n : ℤ) - 2 * (j : ℕ)) = k then 1 else 0) =
        if (i : ℕ) ∈ Finset.Icc (s - n) (min m s) then 1 else 0 := fun i => by
      by_cases hi : (i : ℕ) ∈ Finset.Icc (s - n) (min m s)
      · have hi' := Finset.mem_Icc.1 hi
        rw [if_pos hi, Finset.sum_eq_single ⟨s - i, by omega⟩]
        · rw [if_pos (by dsimp only; omega)]
        · exact fun j _ hj => if_neg fun h' => hj (Fin.ext (by dsimp only; omega))
        · simp
      · rw [if_neg hi]
        exact Finset.sum_eq_zero fun j _ => if_neg fun h' => hi (Finset.mem_Icc.2 (by omega))
    rw [Finset.sum_congr rfl fun i _ => hrow i,
      Fin.sum_univ_eq_sum_range (fun i => if i ∈ Finset.Icc (s - n) (min m s) then 1 else 0),
      ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2, Nat.card_Icc]
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg fun h' => hk (by omega)

/-- **The Clebsch–Gordan multiplicities**: let `V` have a basis of weight vectors with the weights
of `V_m ⊗ V_n`.  Every decomposition of `V` into modules `V_k` has the summands `V_|m - n|`,
`V_(|m - n| + 2)`, …, `V_(m + n)`. -/
theorem exists_equiv_of_basis_prod {m n : ℕ}
    (b : Module.Basis (Fin (m + 1) × Fin (n + 1)) ℚ⟦X⟧ V)
    (hb : ∀ x, b x ∈ weightSpace h (((m : ℤ) - 2 * (x.1 : ℕ)) + ((n : ℤ) - 2 * (x.2 : ℕ))))
    {ι : Type*} [Fintype ι] {k : ι → ℕ} (Φ : V ≃ₗ[ℚ⟦X⟧] ((i : ι) → Fin (k i + 1) → ℚ⟦X⟧))
    (hΦ : ∀ x i, Φ (h x) i = (repGen (k i) (0, .H)).mulVec (Φ x i)) :
    ∃ σ : Fin (min m n + 1) ≃ ι, ∀ j, k (σ j) = Nat.dist m n + 2 * j := by
  classical
  have hrank : ∀ l : ℕ, Module.finrank ℚ⟦X⟧ (weightSpace h l) =
      if l ≤ m + n ∧ (m + n) % 2 = l % 2 then min m ((m + n - l) / 2) + 1 - ((m + n - l) / 2 - n)
        else 0 := fun l => by
    rw [finrank_weightSpace b hb, Fintype.card_subtype, Finset.card_filter, sum_weight_prod_eq]
  have hcard : ∀ l, Fintype.card {j : Fin (min m n + 1) // Nat.dist m n + 2 * (j : ℕ) = l} =
      Fintype.card {i // k i = l} := fun l => by
    have h1 := card_summands Φ hΦ l
    have h2 := hrank (l + 2)
    rw [Nat.cast_add, Nat.cast_ofNat] at h2
    rw [h2, hrank l] at h1
    have h3 : Fintype.card {j : Fin (min m n + 1) // Nat.dist m n + 2 * (j : ℕ) = l} =
        if Nat.dist m n ≤ l ∧ l ≤ m + n ∧ (m + n) % 2 = l % 2 then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]
      unfold Nat.dist
      by_cases hl : m - n + (n - m) ≤ l ∧ l ≤ m + n ∧ (m + n) % 2 = l % 2
      · rw [if_pos hl, Finset.sum_eq_single ⟨(l - (m - n + (n - m))) / 2, by omega⟩]
        · rw [if_pos (by dsimp only; omega)]
        · exact fun j _ hj => if_neg fun h' => hj (Fin.ext (by dsimp only; omega))
        · simp
      · rw [if_neg hl]
        exact Finset.sum_eq_zero fun j _ => if_neg fun h' => hl (by omega)
    rw [h3]
    unfold Nat.dist
    by_cases hl : l ≤ m + n ∧ (m + n) % 2 = l % 2
    · obtain ⟨s, hs⟩ : ∃ s, m + n = l + 2 * s := ⟨(m + n - l) / 2, by omega⟩
      rw [if_pos hl, show (m + n - l) / 2 = s by omega,
        show (m + n - (l + 2)) / 2 = s - 1 by omega] at h1
      clear h2 h3 hrank hΦ hb
      rcases le_total m n with hmn | hmn <;> split_ifs at h1 ⊢ <;> omega
    · rw [if_neg hl, Nat.add_eq_zero_iff] at h1
      rw [h1.1, if_neg fun h' => hl h'.2]
  exact ⟨Equiv.ofFiberEquiv fun l => Fintype.equivOfCardEq (hcard l), Equiv.ofFiberEquiv_map _⟩

/-- The weights of the tensors of two bases of weight vectors. -/
theorem tensorProduct_mem_weightSpace {W : Type*} [AddCommGroup W] [Module ℚ⟦X⟧ W]
    {h' : Module.End ℚ⟦X⟧ W} {ι κ : Type*} (b : Module.Basis ι ℚ⟦X⟧ V) (b' : Module.Basis κ ℚ⟦X⟧ W)
    {w : ι → ℤ} {w' : κ → ℤ} (hb : ∀ i, b i ∈ weightSpace h (w i))
    (hb' : ∀ i, b' i ∈ weightSpace h' (w' i)) (x : ι × κ) :
    b.tensorProduct b' x ∈ weightSpace (h.rTensor W + h'.lTensor V) (w x.1 + w' x.2) := by
  rw [mem_weightSpace, Module.Basis.tensorProduct_apply', LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, mem_weightSpace.1 (hb x.1),
    mem_weightSpace.1 (hb' x.2), ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul,
    ← Int.cast_add]

/-- The weights of the standard basis of `V_n`. -/
theorem repGen_H_mulVec_basisFun (n : ℕ) (i : Fin (n + 1)) :
    (repGen n (0, .H)).mulVec (Pi.basisFun ℚ⟦X⟧ (Fin (n + 1)) i) =
      (((n : ℤ) - 2 * (i : ℕ) : ℤ) : ℚ⟦X⟧) • Pi.basisFun ℚ⟦X⟧ (Fin (n + 1)) i := by
  ext j : 1
  rw [repGen_H_mulVec, Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hj
  · rfl
  · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]

end ComparisonTheorems.RepresentationRing

end
