import Canon.Lemmas.LambdaLattice.MultiStep

/-!
# Jones projections that are twisted by an element of the second row

In the λ-lattice of an object `X`, the first two Jones projections are the projections `d⁻¹ J₁` and
`d⁻¹ J₂` of a standard solution. If they are `t⁻¹ J₁ k` and `c⁻¹ k⁻¹ J₂` instead, the element `k` is
a scalar up to sign.
-/

namespace Links5

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)
  {k k' J₁ J₂ : 𝔄} {t c : ℂ}

/-- An element that twists the second Jones projection lies in the second row. -/
theorem mem_alg_one_two_of_twist (hk : k ∈ L.alg 0 2) (hk' : k * k' = 1)
    (hJ₂ : J₂ ∈ L.alg 1 3) (h₂ : L.e 2 = c⁻¹ • (k' * J₂)) : k ∈ L.alg 1 2 := by
  have h1 : k * L.e 2 = c⁻¹ • J₂ := by
    rw [h₂, mul_smul_comm, ← mul_assoc, hk', one_mul]
  have h2 := congrArg (L.cond 0 2) h1
  rw [L.cond_mul_of_mem_left hk, L.cond_e 0 2 (by omega), mul_smul_comm, mul_one, map_smul] at h2
  have h3 : L.cond 0 2 J₂ ∈ L.alg 1 2 := by
    rw [← L.cond_of_mem hJ₂, L.cond_cond 0 2 1 3 (by omega) (by omega) (by omega)]
    exact L.cond_mem 1 2 J₂
  have h4 := SMulMemClass.smul_mem ((L.modulus : ℂ)⁻¹ ^ 2)⁻¹ (SMulMemClass.smul_mem c⁻¹ h3)
  rwa [← h2, smul_smul, inv_mul_cancel₀ L.inv_modulus_sq_ne_zero, one_smul] at h4

omit [StarRing 𝔄] [StarModule ℂ 𝔄] in
/-- Scalars with the same multiple of a non-zero element are equal. -/
private theorem eq_of_algebraMap_mul_eq {e a : 𝔄} {p q : ℂ} (he : e ≠ 0)
    (h1 : algebraMap ℂ 𝔄 p * e = a) (h2 : a = q • e) : p = q := by
  rw [← h1, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2
  have h3 : (p - q) • e = 0 := by rw [sub_smul, h2, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right he)

/-- The trace on `A 1 2`, by an element that twists the first Jones projection. -/
theorem tr_eq_of_twist (h₁ : L.e 1 = t⁻¹ • (J₁ * k)) {x : 𝔄} (hx : x ∈ L.alg 1 2) {s : ℂ}
    (hs : J₁ * (k * x) * J₁ = s • J₁) : L.tr x = t⁻¹ * s := by
  have h2 := L.e_mul_mul_e' 1 2 le_rfl le_rfl x hx
  rw [L.cond_eq_algebraMap_tr le_rfl] at h2
  refine eq_of_algebraMap_mul_eq (L.e_ne_zero le_rfl) h2.symm ?_
  have h3 : J₁ * k * x * (J₁ * k) = s • (J₁ * k) := by
    rw [← mul_assoc, ← smul_mul_assoc, ← hs, mul_assoc J₁ k x]
  rw [h₁, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h3, smul_smul, smul_smul, smul_smul]
  ring_nf

/-- If `J₁` and `J₂` give the same scalars on `A 1 2`, the square of an element that twists the two
Jones projections is a scalar. -/
theorem smul_mul_self_of_twist (ht : t ≠ 0) (hc : c ≠ 0) (hk : k ∈ L.alg 1 2) (hk' : k * k' = 1)
    (h₁ : L.e 1 = t⁻¹ • (J₁ * k)) (h₂ : L.e 2 = c⁻¹ • (k' * J₂))
    (h : ∀ x ∈ L.alg 1 2, ∃ s : ℂ, J₁ * x * J₁ = s • J₁ ∧ J₂ * x * J₂ = s • J₂) :
    c • (k * k) = t • 1 := by
  refine L.eq_of_tr_mul_eq (SMulMemClass.smul_mem c (mul_mem hk hk))
    (SMulMemClass.smul_mem t (one_mem (L.alg 1 2))) fun x hx => ?_
  obtain ⟨s, hs₁, hs₂⟩ := h (k * x) (mul_mem hk hx)
  have h3 : L.tr (k * x * k) = c⁻¹ * s := by
    have h4 := L.e_mul_mul_e 1 2 le_rfl (k * x * k) (mul_mem (mul_mem hk hx) hk)
    rw [L.cond_eq_algebraMap_tr le_rfl] at h4
    refine eq_of_algebraMap_mul_eq (L.e_ne_zero (by omega)) h4.symm ?_
    have h5 : k' * J₂ * (k * x * k) * (k' * J₂) = s • (k' * J₂) := by
      rw [← mul_smul_comm, ← hs₂]
      simp only [mul_assoc]
      rw [← mul_assoc k k', hk', one_mul]
    rw [h₂, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h5, smul_smul, smul_smul, smul_smul]
    ring_nf
  rw [smul_mul_assoc, smul_mul_assoc, one_mul, map_smul, map_smul, mul_assoc, L.tr_mul_comm k, h3,
    tr_eq_of_twist L h₁ hx hs₁, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ hc,
    mul_inv_cancel_left₀ ht]

end Links5
