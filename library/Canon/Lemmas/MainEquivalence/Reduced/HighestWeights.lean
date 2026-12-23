import Canon.Lemmas.MainEquivalence.DeepCoweights.CartanMatrix
import Canon.Lemmas.MainEquivalence.Reduced.FundamentalRep

/-!
# Simple roots in terms of highest weights

The simple roots are combinations of the highest weights of representations, each of which is
orthogonal to all simple coroots but one. The coefficients are the Cartan matrix up to positive
multiples of its columns.

## Main results

* `HopfAlgebra.CellDatum.eq_sum_weightMatrix`
* `HopfAlgebra.CellDatum.weightMatrix_nonpos`
* `HopfAlgebra.CellDatum.nonneg_of_weightMatrix`
* `HopfAlgebra.CellDatum.exists_forall_lt_sub_weight`: coweights near a deep vector.
-/

noncomputable section

universe u

namespace HopfAlgebra.CellDatum

variable {k H : Type u} {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i))

/-- The entries of the Cartan matrix. -/
theorem cartanMatrix_apply_eq_coroot' (i j : b.support) :
    b.cartanMatrix i j = D.P.coroot' j (D.P.root i) :=
  D.P.algebraMap_pairingIn ℤ (i : ι) (j : ι)

/-- The coefficients off the diagonal are not positive. -/
theorem weightMatrix_nonpos [Finite ι] {i j : b.support} (h : i ≠ j) : weightMatrix V i j ≤ 0 := by
  have h1 := b.cartanMatrix_le_zero_of_ne i j h
  rw [cartanMatrix_apply_eq_coroot'] at h1
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h1)
    (by exact_mod_cast (V j).coroot'_pos.le)

/-- The coefficients on the diagonal are at most two. -/
theorem weightMatrix_self_le (i : b.support) : weightMatrix V i i ≤ 2 := by
  have h1 : (1 : ℚ) ≤ D.P.coroot' i ((V i).weight 0) := by exact_mod_cast (V i).coroot'_pos
  have h2 : D.P.coroot' i (D.P.root i) = 2 := D.P.root_coroot_two i
  rw [weightMatrix, h2]
  exact div_le_self (by norm_num) h1

/-- The matrix of coefficients is monotone. -/
theorem nonneg_of_weightMatrix [Finite ι] {v : b.support → ℚ}
    (h : ∀ i, v i < 0 → 0 ≤ ∑ j, weightMatrix V i j * v j) : 0 ≤ v := by
  have hc (j : b.support) : (0 : ℚ) < D.P.coroot' j ((V j).weight 0) := by
    exact_mod_cast (V j).coroot'_pos
  have h1 := MainEquivalence.nonneg_of_cartanMatrix_mulVec b
    (fun j ↦ v j / D.P.coroot' j ((V j).weight 0)) fun i hi ↦ by
      refine (h i (neg_of_div_neg_left hi (hc i).le)).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      change _ = (b.cartanMatrix i j : ℚ) * (v j / _)
      rw [cartanMatrix_apply_eq_coroot', weightMatrix, div_mul_eq_mul_div, mul_div_assoc]
  exact fun j ↦ by simpa using (le_div_iff₀ (hc j)).1 (h1 j)

/-- **Simple roots in terms of highest weights**, after a coweight. -/
theorem eq_sum_weightMatrix [Finite ι] (μ : X →+ ℤ) (i : b.support) :
    (μ (D.P.root i) : ℚ) = ∑ j, weightMatrix V i j * μ ((V j).weight 0) := by
  classical
  choose N hN hN' using fun j ↦ (V j).exists_nsmul_mem
  let c (j : b.support) : ℤ := D.P.coroot' j ((V j).weight 0)
  have hc (j) : 0 < c j := (V j).coroot'_pos
  let K : ℤ := ∏ j, N j * c j
  have hK : 0 < K := Finset.prod_pos fun j _ ↦ mul_pos (by exact_mod_cast hN j) (hc j)
  let a (j : b.support) : ℤ := D.P.coroot' j (D.P.root i) * ∏ l ∈ Finset.univ.erase j, N l * c l
  have ha (j) : a j * N j * c j = K * D.P.coroot' j (D.P.root i) := by
    have h1 : K = (N j * c j) * ∏ l ∈ Finset.univ.erase j, N l * c l :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
    rw [h1]
    ring
  have hy : K • D.P.root i - ∑ j, a j • N j • (V j).weight 0 = 0 := by
    refine b.eq_zero_of_forall_coroot'_eq_zero (sub_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ ?_)) fun l hl ↦ ?_
    · exact (AddSubgroup.closure_le (D.P.rootSpan ℤ).toAddSubgroup).2 Submodule.subset_span (hN' j)
    · have h1 (j : b.support) : a j * (N j * D.P.coroot' l ((V j).weight 0)) =
          if j = ⟨l, hl⟩ then K * D.P.coroot' l (D.P.root i) else 0 := by
        split_ifs with h
        · subst h
          exact (mul_assoc _ _ _).symm.trans (ha ⟨l, hl⟩)
        · rw [(V j).coroot'_eq_zero l hl fun h' ↦ h (Subtype.ext h'.symm), mul_zero, mul_zero]
      simp only [map_sub, map_sum, map_zsmul, map_nsmul, smul_eq_mul, nsmul_eq_mul, h1]
      simp
  have h1 := congrArg μ hy
  simp only [map_sub, map_sum, map_zsmul, map_nsmul, map_zero, sub_eq_zero, smul_eq_mul] at h1
  have hK' : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
  refine mul_left_cancel₀ hK' ?_
  rw [← Int.cast_mul, h1, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : (c j : ℚ) ≠ 0 := by exact_mod_cast (hc j).ne'
  have h3 : (a j * N j * c j : ℚ) = K * D.P.coroot' j (D.P.root i) := by exact_mod_cast ha j
  change _ = K * (D.P.coroot' j (D.P.root i) / (c j : ℚ) * _)
  rw [← mul_assoc, ← mul_div_assoc, ← h3, mul_div_cancel_right₀ _ h2]
  simp [mul_assoc]

/-- **Deep vectors.** If the values of a coweight on the simple roots are bounded below and those on
the highest weights are at most a vector that is deep in the dominant cone, then those on the other
weights are much smaller. -/
theorem exists_forall_lt_sub_weight [Finite ι] {c : ℤ} (hc : 0 ≤ c) (A : ℤ) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ μ : X →+ ℤ, (∀ i ∈ b.support, -c ≤ μ (D.P.root i)) →
        (∀ i, μ ((V i).weight 0) ≤ θ i) → ∀ i, ∀ p ≠ 0, A < θ i - μ ((V i).weight p) := by
  classical
  choose m hm hm' using fun (i : b.support) (p : {p : Fin (n i + 1) // p ≠ 0}) ↦
    (V i).exists_eq_add p p.2
  let B : ℤ := ∑ i, ∑ p, ∑ j ∈ b.support, m i p j
  let K : ℤ := c * B + max A 0 + 1
  refine ⟨3 * K, fun θ hθ μ hμ hμ' i p hp ↦ ?_⟩
  let M := m i ⟨p, hp⟩
  have hM : ∑ j ∈ b.support, (M j : ℤ) ≤ B := by
    have h1 := Finset.single_le_sum (f := fun p ↦ ∑ j ∈ b.support, (m i p j : ℤ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ ⟨p, hp⟩)
    exact h1.trans (Finset.single_le_sum (f := fun i ↦ ∑ p, ∑ j ∈ b.support, (m i p j : ℤ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  have h1 : μ ((V i).weight 0) = μ ((V i).weight p) + ∑ j ∈ b.support, M j * μ (D.P.root j) := by
    rw [hm' i ⟨p, hp⟩, map_add, map_sum]
    simp [M]
  -- the other simple roots cannot spoil the value
  have h0 (j) (hj : j ∈ b.support) : 0 ≤ M j * (μ (D.P.root j) + c) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hμ j hj])
  have hS : ∑ j ∈ b.support, M j * (μ (D.P.root j) + c) ≤
      ∑ j ∈ b.support, M j * μ (D.P.root j) + c * B := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    nlinarith
  have h2 : μ (D.P.root i) ≤ ∑ j ∈ b.support, M j * μ (D.P.root j) + c * B := by
    have h3 := Finset.single_le_sum h0 i.2
    have h4 : (1 : ℤ) ≤ M i := by exact_mod_cast hm i ⟨p, hp⟩
    nlinarith [hμ i i.2]
  have h3 := (Finset.sum_nonneg h0).trans hS
  rcases le_total K (μ (D.P.root i)) with h4 | h4
  · have := hμ' i
    have := le_max_left A 0
    omega
  · have h5 : 3 * K - μ (D.P.root i) ≤ 2 * (θ i - μ ((V i).weight 0)) := by
      have h6 : ∑ j, weightMatrix V i j * (θ j - μ ((V j).weight 0)) ≤
          weightMatrix V i i * (θ i - μ ((V i).weight 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_le_iff_nonpos_right]
        refine Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
          (weightMatrix_nonpos V (Finset.ne_of_mem_erase hj).symm) (sub_nonneg.2 ?_)
        exact_mod_cast hμ' j
      simp only [mul_sub, Finset.sum_sub_distrib, ← eq_sum_weightMatrix] at h6
      have h7 : (μ ((V i).weight 0) : ℚ) ≤ θ i := by exact_mod_cast hμ' i
      have h8 : (3 * K - μ (D.P.root i) : ℚ) ≤ 2 * (θ i - μ ((V i).weight 0)) := by
        nlinarith [hθ i, weightMatrix_self_le V i]
      exact_mod_cast h8
    have := le_max_left A 0
    omega

end HopfAlgebra.CellDatum

end
