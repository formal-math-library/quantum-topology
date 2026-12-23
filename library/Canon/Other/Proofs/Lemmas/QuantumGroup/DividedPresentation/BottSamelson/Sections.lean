import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.RaisingMul

/-!
# Sections of the constant bundle

A family `P a` of linear maps on the algebra on divided powers, the coefficients of `t ^ a`, is
regular at infinity if `∑ (-1) ^ q P (k + q) (e ^ (q) u)` vanishes whenever `u`, read as a lowering
element on a highest vector of weight `l`, has weight `μ < k`. Such a family is `exp (t f)` of its
constant term: `P a u = P 0 (f ^ (a) u)`. Conversely those families are regular if they kill
`integrableKernel C R l`, by `sum_x_mul_raising_mem_integrableKernel`.

## Main statements

* `Canon.DividedPresentation.eq_comp_mulLeft_of_regular`: the uniqueness of sections.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R] {M : Type*}
  [AddCommGroup M] [Module R M]

namespace DividedPresentation

/-- The coefficient of a power of `t` in the second chart, with `B` terms of the exponential. -/
private def polar (l : I → ℕ) (i : I) (P : ℕ → DividedPresentation C R →ₗ[R] M) (B : ℕ) (k : ℤ) :
    DividedPresentation C R →ₗ[R] M :=
  ∑ q ∈ range B, if 0 ≤ k + q then
    (-1 : ℤ) ^ q • (P (k + q).toNat).comp (raising (fun j => (l j : ℤ)) i q) else 0

private lemma polar_apply (l : I → ℕ) (i : I) (P : ℕ → DividedPresentation C R →ₗ[R] M) (B : ℕ)
    (k : ℤ) (u : DividedPresentation C R) : polar l i P B k u = ∑ q ∈ range B,
      (-1 : ℤ) ^ q • if 0 ≤ k + q then
        P (k + q).toNat (raising (fun j => (l j : ℤ)) i q u) else 0 := by
  rw [polar, LinearMap.sum_apply]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- The second chart determines the first. -/
private lemma sum_polar_raising (l : I → ℕ) (i : I) (P : ℕ → DividedPresentation C R →ₗ[R] M)
    {lam : I →₀ ℕ} {w : DividedPresentation C R} (hw : w ∈ weightPiece C R lam) {B m₁ : ℕ}
    (hB : lam i < B) (hm : lam i < m₁) (k : ℤ) :
    ∑ m ∈ range m₁, polar l i P B (k + m) (raising (fun j => (l j : ℤ)) i m w) =
      if 0 ≤ k then P k.toNat w else 0 := by
  have hsum : ∑ m ∈ range m₁, polar l i P B (k + m) (raising (fun j => (l j : ℤ)) i m w) =
      ∑ j ∈ range (lam i + 1), ∑ q ∈ range (j + 1), (((-1 : ℤ) ^ q * (j.choose q : ℤ))) •
        if 0 ≤ k + j then P (k + j).toNat (raising (fun j => (l j : ℤ)) i j w) else 0 := by
    simp only [polar_apply, ← sum_product', sum_sigma']
    refine Finset.sum_bij_ne_zero (fun mq _ _ => ⟨mq.1 + mq.2, mq.2⟩) (fun mq hmq h => ?_)
      (fun a _ _ b _ _ e => ?_) (fun jq hjq h => ?_) fun mq _ h => ?_
    · refine mem_sigma.2 ⟨mem_range.2 ?_, mem_range.2 (by dsimp only; omega)⟩
      by_contra hlt
      refine h ?_
      rw [raising_raising, raising_eq_zero_of_lt _
        (show lam i < mq.2 + mq.1 by dsimp only at hlt; omega) hw]
      simp
    · simp only [Sigma.mk.injEq, heq_eq_eq] at e
      exact Prod.ext (by omega) e.2
    · obtain ⟨j, q⟩ := jq
      simp only [mem_sigma, mem_range] at hjq
      refine ⟨(j - q, q), mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩,
        fun h0 => h ?_, Sigma.ext (by dsimp only; omega) HEq.rfl⟩
      dsimp only at h0 ⊢
      rw [raising_raising, show q + (j - q) = j by omega, map_nsmul,
        show k + (j - q : ℕ) + q = k + j by omega] at h0
      refine Eq.trans ?_ h0
      split_ifs <;> simp [mul_smul, ← natCast_zsmul, Nat.choose_symm (show q ≤ j by omega)]
    · dsimp only
      rw [raising_raising, map_nsmul, show (k + mq.1) + mq.2 = k + (mq.1 + mq.2 : ℕ) by omega,
        add_comm mq.2 mq.1]
      split_ifs <;> simp [mul_smul, ← natCast_zsmul, ← Nat.choose_symm_add]
  rw [hsum, sum_eq_single 0 (fun j _ hj => by
    rw [← sum_smul, Int.alternating_sum_range_choose_of_ne hj, zero_smul]) (by simp)]
  simp [raising_zero]

/-- A regular family is the exponential of its constant term. -/
theorem eq_comp_mulLeft_of_regular (l : I → ℕ) (i : I)
    {P : ℕ → DividedPresentation C R →ₗ[R] M}
    (hreg : ∀ (ν : I →₀ ℕ), ∀ u ∈ weightPiece C R ν, ∀ k : ℤ,
      stringWeight C (fun j => (l j : ℤ)) i ν < k → ∑ q ∈ range (ν i + 1), (-1 : ℤ) ^ q •
        (if 0 ≤ k + q then P (k + q).toNat (raising (fun j => (l j : ℤ)) i q u) else 0) = 0)
    (a : ℕ) (u : DividedPresentation C R) : P a u = P 0 (x i a * u) := by
  classical
  set L : I → ℤ := fun j => (l j : ℤ) with hL
  induction u using induction_weightPiece with
  | add u v hu hv => rw [map_add, mul_add, map_add, hu, hv]
  | piece ν v hv =>
  -- the twist by `exp (-t f)` is constant
  have key : ∀ a : ℕ, 0 < a → ∀ ν, ∀ v ∈ weightPiece C R ν,
      ∑ s ∈ range (a + 1), (-1 : ℤ) ^ s • P (a - s) (x i s * v) = 0 := by
    intro a ha ν v hv
    set μ := stringWeight C L i ν with hμ
    set N := a + ν i + μ.natAbs + 1 with hN
    set m₁ := N + ν i + 1 with hm₁
    have hpiece : ∀ s, x i s * v ∈ weightPiece C R (Finsupp.single i s + ν) := fun s =>
      mul_mem_weightPiece (x_mem_weightPiece i s) hv
    have h1 : ∑ s ∈ range (a + 1), (-1 : ℤ) ^ s • P (a - s) (x i s * v) =
        ∑ s ∈ range N, (-1 : ℤ) ^ s • ∑ m ∈ range m₁,
          polar l i P m₁ ((a : ℤ) - s + m) (raising L i m (x i s * v)) := by
      refine (sum_congr rfl fun s hs => ?_).trans
        (sum_subset (range_subset_range.2 (by omega)) fun s hs hs' => ?_)
      · have := mem_range.1 hs
        rw [sum_polar_raising l i P (hpiece s) (by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega) (by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega), if_pos (by omega),
          show ((a : ℤ) - s).toNat = a - s by omega]
      · rw [mem_range] at hs hs'
        rw [sum_polar_raising l i P (hpiece s) (by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega) (by
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega), if_neg (by omega),
          smul_zero]
    have h2 : ∀ s ∈ range N, (-1 : ℤ) ^ s • ∑ m ∈ range m₁,
        polar l i P m₁ ((a : ℤ) - s + m) (raising L i m (x i s * v)) =
        ∑ t ∈ range (s + 1), ∑ q ∈ range (ν i + 1),
          ((-1 : ℤ) ^ s * Ring.choose (μ + q - (s - t : ℕ)) t) •
            polar l i P m₁ ((a : ℤ) + q - (s - t : ℕ))
              (x i (s - t) * raising L i q v) := by
      intro s hs
      have hs' := mem_range.1 hs
      simp only [raising_x_mul_self L i s _ hv, map_sum, map_zsmul, smul_sum, smul_smul]
      rw [← sum_product', sum_sigma']
      refine Finset.sum_bij_ne_zero (fun mt _ _ => (mt.2, mt.1 - mt.2)) (fun mt hmt h => ?_)
        (fun b hb _ b' hb' _ e => ?_) (fun tq htq h => ?_) fun mt hmt h => ?_
      · obtain ⟨m, t⟩ := mt
        simp only [mem_sigma, mem_range] at hmt
        refine mem_product.2 ⟨mem_range.2 (by dsimp only; omega), mem_range.2 ?_⟩
        by_contra hlt
        refine h ?_
        rw [raising_eq_zero_of_lt L (show ν i < m - t by dsimp only at hlt; omega) hv, mul_zero,
          map_zero, smul_zero]
      · obtain ⟨m, t⟩ := b
        obtain ⟨m', t'⟩ := b'
        simp only [mem_sigma, mem_range] at hb hb'
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, e⟩ := e
        obtain rfl : m = m' := by omega
        rfl
      · obtain ⟨t, q⟩ := tq
        simp only [mem_product, mem_range] at htq
        refine ⟨⟨q + t, t⟩, mem_sigma.2 ⟨mem_range.2 (by dsimp only; omega),
          mem_range.2 (by dsimp only; omega)⟩, fun h0 => h ?_, Prod.ext rfl (by dsimp only; omega)⟩
        refine Eq.trans ?_ h0
        dsimp only
        rw [show q + t - t = q by omega,
          show μ + ((q + t : ℕ) : ℤ) - s = μ + q - (s - t : ℕ) by omega,
          show (a : ℤ) - s + ((q + t : ℕ) : ℤ) = (a : ℤ) + q - (s - t : ℕ) by omega]
      · obtain ⟨m, t⟩ := mt
        simp only [mem_sigma, mem_range] at hmt
        dsimp only
        rw [show μ + ((m - t : ℕ) : ℤ) - (s - t : ℕ) = μ + m - s by omega,
          show (a : ℤ) + ((m - t : ℕ) : ℤ) - (s - t : ℕ) = (a : ℤ) - s + m by omega]
    rw [h1, sum_congr rfl h2]
    have h3 : ∀ s ∈ range N, ∀ t ∈ range (s + 1), ∑ q ∈ range (ν i + 1),
        ((-1 : ℤ) ^ s * Ring.choose (μ + q - (s - t : ℕ)) t) •
          polar l i P m₁ ((a : ℤ) + q - (s - t : ℕ)) (x i (s - t) * raising L i q v) =
        (fun t b : ℕ => ∑ q ∈ range (ν i + 1), ((-1 : ℤ) ^ (b + t) * Ring.choose (μ + q - b) t) •
          polar l i P m₁ ((a : ℤ) + q - b) (x i b * raising L i q v)) t (s - t) := by
      intro s _ t ht
      have := mem_range.1 ht
      simp only [show s - t + t = s by omega]
    rw [sum_congr rfl fun s hs => sum_congr rfl (h3 s hs)]
    refine (sum_range_diag_flip N fun t b : ℕ => ∑ q ∈ range (ν i + 1),
      ((-1 : ℤ) ^ (b + t) * Ring.choose (μ + q - b) t) •
        polar l i P m₁ ((a : ℤ) + q - b) (x i b * raising L i q v)).trans ?_
    rw [sum_comm' (s := range N) (t := fun t => range (N - t)) (t' := range N)
      (s' := fun b => range (N - b)) (fun t b => by simp only [mem_range]; omega)]
    refine sum_eq_zero fun b hb => ?_
    rw [sum_comm]
    refine sum_eq_zero fun q hq => ?_
    have hq' := mem_range.1 hq
    have hb' := mem_range.1 hb
    rw [← sum_smul]
    by_cases hX : 0 < μ + q - b
    · obtain ⟨X, hX'⟩ : ∃ X : ℕ, (X : ℤ) = μ + q - b := ⟨(μ + q - b).toNat, by omega⟩
      rw [← hX']
      have hz : ∑ t ∈ range (N - b), (-1 : ℤ) ^ (b + t) * Ring.choose (X : ℤ) t = 0 := by
        simp only [pow_add, mul_assoc, ← mul_sum, Ring.choose_natCast]
        rw [← sum_subset (range_subset_range.2 (show X + 1 ≤ N - b by omega)) fun t ht ht' => by
            rw [mem_range] at ht'
            rw [Nat.choose_eq_zero_of_lt (show X < t by omega)]
            simp,
          Int.alternating_sum_range_choose_of_ne (by omega), mul_zero]
      rw [hz, zero_smul]
    · have hw : x i b * raising L i q v ∈
          weightPiece C R (Finsupp.single i b + (ν - Finsupp.single i q)) :=
        mul_mem_weightPiece (x_mem_weightPiece i b) (raising_mem_weightPiece L
          (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))) hv)
      have hsw : stringWeight C L i (Finsupp.single i b + (ν - Finsupp.single i q)) =
          μ + 2 * q - 2 * b := by
        have hν := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (show q ≤ ν i by omega))
        rw [hμ]
        conv_rhs => rw [← hν]
        rw [stringWeight, stringWeight, Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ b c => by push_cast; ring), Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ b c => by push_cast; ring)]
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), C.a_self]
        ring
      have hz : polar l i P m₁ ((a : ℤ) + q - b) (x i b * raising L i q v) = 0 := by
        refine Eq.trans ?_ (hreg _ _ hw ((a : ℤ) + q - b) (by rw [hsw]; omega))
        rw [polar_apply]
        refine (sum_subset (range_subset_range.2 ?_) fun p _ hp => ?_).symm
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · rw [mem_range] at hp
          rw [raising_eq_zero_of_lt _ (by omega) hw, map_zero, ite_self, smul_zero]
      rw [hz, smul_zero]
  induction a using Nat.strong_induction_on generalizing ν v with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [isDividedFamily_x.zero, one_mul]
  have h := key a ha ν v hv
  rw [sum_range_succ', pow_zero, one_smul, Nat.sub_zero, isDividedFamily_x.zero, one_mul] at h
  have hrest : ∀ s ∈ range a, (-1 : ℤ) ^ (s + 1) • P (a - (s + 1)) (x i (s + 1) * v) =
      ((-1 : ℤ) ^ (s + 1) * (a.choose (s + 1) : ℤ)) • P 0 (x i a * v) := by
    intro s hs
    have := mem_range.1 hs
    rw [ih _ (by omega) _ _ (mul_mem_weightPiece (x_mem_weightPiece i (s + 1)) hv), ← mul_assoc,
      isDividedFamily_x.mul, show a - (s + 1) + (s + 1) = a by omega,
      Nat.choose_symm (by omega), smul_mul_assoc, map_nsmul, mul_smul, natCast_zsmul]
  rw [sum_congr rfl hrest, ← sum_smul] at h
  have halt := Int.alternating_sum_range_choose_of_ne (n := a) (by omega)
  rw [sum_range_succ', pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one] at halt
  rw [eq_neg_of_add_eq_zero_left halt, neg_one_smul] at h
  exact (neg_add_eq_zero.1 h).symm

end DividedPresentation

end Canon

end
