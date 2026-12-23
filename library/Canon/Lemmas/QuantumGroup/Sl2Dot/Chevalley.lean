/-
The relations of `Uext` after exchanging `E` with `F` and `K` with `K⁻¹`, with or without signs.
-/
import Canon.Lemmas.QuantumGroup.Sl2Dot.Semilinear

/-!
# The relations of `Uext` with `E` and `F` exchanged

The generators of `QuantumGroup.Sl2Dot.Uext` satisfy its defining relations, at the same value
of `q`, after `E` and `F` are exchanged, `K` and `K⁻¹` are exchanged, and every idempotent `1_n`
is replaced by `1_{-n}` (`rels_swap`).  This is what makes the Chevalley involution a ring
endomorphism of `Uext`.  The same holds when `E` goes to `-F` and `F` to `-E` (`rels_neg_swap`),
the other common normalisation of that involution, and the resulting ring endomorphism also maps
the integral form of `U̇` into itself (`mem_integralForm_of_incl_eq_semilinearEnd_neg_swap`).
-/

namespace QuantumGroup.Sl2Dot

open IdemSl2 (semilinearLift)

/-- The generators of `Uext` satisfy the relations at `q` once `E` and `F` are exchanged, `K` and
`K⁻¹` are exchanged, and each idempotent `1_n` is replaced by `1_{-n}`. -/
theorem rels_swap : IdemSl2.IdemRel q F E Kinv K (fun n => idem (-n)) := by
  have h := rels_inv_swap.inv (inv_ne_zero q_ne_zero)
  rwa [inv_inv] at h

/-- The generators of `Uext` satisfy the relations at `q` once `E` is replaced by `-F` and `F` by
`-E`, `K` and `K⁻¹` are exchanged, and each idempotent `1_n` is replaced by `1_{-n}`. -/
theorem rels_neg_swap : IdemSl2.IdemRel q (-F) (-E) Kinv K (fun n => idem (-n)) where
  k_mul_k' := rels_swap.k_mul_k'
  k'_mul_k := rels_swap.k'_mul_k
  k_mul_e := by rw [mul_neg Kinv F, neg_mul F Kinv, smul_neg, rels_swap.k_mul_e]
  k_mul_f := by rw [mul_neg Kinv E, neg_mul E Kinv, smul_neg, rels_swap.k_mul_f]
  e_mul_f := by
    rw [neg_mul_neg F E, neg_mul_neg E F]
    exact rels_swap.e_mul_f
  p_mul_p := rels_swap.p_mul_p
  k_mul_p := rels_swap.k_mul_p
  p_mul_k := rels_swap.p_mul_k
  e_mul_p n := by rw [neg_mul F, mul_neg _ F, rels_swap.e_mul_p]
  f_mul_p n := by rw [neg_mul E, mul_neg _ E, rels_swap.f_mul_p]

/-- The divided power of `-x` is `(-1)^a` times the divided power of `x`. -/
theorem divPow_neg (x : Uext) (a : ℕ) :
    dividedPowerB qUnit (-x) a = (-1) ^ a * dividedPowerB qUnit x a := by
  rw [divPow_eq, divPow_eq, neg_pow x, mul_smul_comm]

/-- An element of `U̇` that is `q^k (-1)^a E^(a) 1_m` or `q^k (-1)^a F^(a) 1_m` lies in the
integral form: it is a generator or the negative of a generator. -/
theorem mem_integralForm_of_incl_eq_neg_one_pow (k : ℤ) (a : ℕ) (m : ℤ) (y : Udot)
    (hy : Udot.incl y = q ^ k • ((-1) ^ a * dividedPowerB qUnit E a * idem m) ∨
      Udot.incl y = q ^ k • ((-1) ^ a * dividedPowerB qUnit F a * idem m)) :
    y ∈ integralForm := by
  rcases neg_one_pow_eq_or Uext a with h | h
  · simp only [h, one_mul] at hy
    exact NonUnitalSubring.subset_closure ⟨k, a, m, hy⟩
  · have h1 : -y ∈ integralForm :=
      NonUnitalSubring.subset_closure ⟨k, a, m, by
        rw [map_neg]
        refine hy.imp (fun h2 => ?_) (fun h2 => ?_)
        · rw [h2, h, neg_one_mul, neg_mul, smul_neg, neg_neg]
        · rw [h2, h, neg_one_mul, neg_mul, smul_neg, neg_neg]⟩
    have h2 := neg_mem h1
    rwa [neg_neg] at h2

section semilinearEnd

variable (σ : RatFunc ℚ →+* RatFunc ℚ) (g : Gen → Uext)
  (hw : ∀ ⦃x y : FreeAlgebra (RatFunc ℚ) Gen⦄, Rel x y →
    semilinearLift σ g x = semilinearLift σ g y)

/-- If `semilinearEnd` sends `E` to `-F` and `F` to `-E`, sends every idempotent to an
idempotent, and `σ q = q`, then an element of `U̇` that is the image under `semilinearEnd` of an
element of the integral form lies in the integral form. -/
theorem mem_integralForm_of_incl_eq_semilinearEnd_neg_swap (hσ : σ q = q)
    (hE : g (Sum.inl 0) = -F) (hF : g (Sum.inl 1) = -E)
    (hidem : ∀ n : ℤ, ∃ m : ℤ, g (Sum.inr n) = idem m) {x : Udot} (hx : x ∈ integralForm) :
    ∀ y : Udot, Udot.incl y = semilinearEnd σ g hw (Udot.incl x) → y ∈ integralForm := by
  have hfact : ∀ a : ℕ, σ (qFact q a) = qFact q a := fun a => by rw [IdemSl2.map_qFact, hσ]
  have hzpow : ∀ k : ℤ, σ (q ^ k) = q ^ k := fun k => by rw [map_zpow₀, hσ]
  induction hx using NonUnitalSubring.closure_induction with
  | mem x hx =>
    intro y hy
    obtain ⟨k, a, n, hx | hx⟩ := hx
    · obtain ⟨m, hm⟩ := hidem n
      refine mem_integralForm_of_incl_eq_neg_one_pow k a m y (Or.inr ?_)
      rw [hy, hx, semilinearEnd_smul, map_mul,
        semilinearEnd_divPow_of_map_qFact σ g hw (hfact a), semilinearEnd_E, semilinearEnd_idem,
        hm, hzpow, hE, divPow_neg]
    · obtain ⟨m, hm⟩ := hidem n
      refine mem_integralForm_of_incl_eq_neg_one_pow k a m y (Or.inl ?_)
      rw [hy, hx, semilinearEnd_smul, map_mul,
        semilinearEnd_divPow_of_map_qFact σ g hw (hfact a), semilinearEnd_F, semilinearEnd_idem,
        hm, hzpow, hF, divPow_neg]
  | zero =>
    intro y hy
    rw [map_zero, map_zero] at hy
    rw [Udot.incl_injective (hy.trans (map_zero Udot.incl).symm)]
    exact zero_mem _
  | add x₁ x₂ _ _ h₁ h₂ =>
    intro y hy
    obtain ⟨y₁, hy₁⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₁))
    obtain ⟨y₂, hy₂⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₂))
    have h : y = y₁ + y₂ := by
      apply Udot.incl_injective
      rw [hy, map_add, map_add, map_add, hy₁, hy₂]
    rw [h]
    exact add_mem (h₁ y₁ hy₁) (h₂ y₂ hy₂)
  | neg x₁ _ h₁ =>
    intro y hy
    obtain ⟨y₁, hy₁⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₁))
    have h : y = -y₁ := by
      apply Udot.incl_injective
      rw [hy, map_neg, map_neg, map_neg, hy₁]
    rw [h]
    exact neg_mem (h₁ y₁ hy₁)
  | mul x₁ x₂ _ _ h₁ h₂ =>
    intro y hy
    obtain ⟨y₁, hy₁⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₁))
    obtain ⟨y₂, hy₂⟩ := Udot.exists_incl_eq
      (semilinearEnd_mem_idemIdeal σ g hw hidem (Udot.incl_mem x₂))
    have h : y = y₁ * y₂ := by
      apply Udot.incl_injective
      rw [hy, map_mul, map_mul, map_mul, hy₁, hy₂]
    rw [h]
    exact NonUnitalSubring.mul_mem _ (h₁ y₁ hy₁) (h₂ y₂ hy₂)

end semilinearEnd

end QuantumGroup.Sl2Dot
