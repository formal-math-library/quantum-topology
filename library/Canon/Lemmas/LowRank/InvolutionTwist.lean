import Canon.Lemmas.Algebra.RootOfUnityAutomorphism
import Canon.Lemmas.LowRank.GaloisFixed

/-!
# Twists along an involutive Galois permutation

Let `N`, `S`, `d`, `θ` be congruence data.  The square of a field automorphism `ψ` permutes the
entries of `t = θ / γ`, which are roots of unity, by the Galois permutation of `ψ`
(`ModularData.IsCongruenceData.pow_two_pow_apply_div_gamma`).  Let the Galois permutation `π` of
an automorphism `σ` be an involution, and let every Galois permutation be `1`, `π` or a square
root of `π`.  Then (`ModularData.IsCongruenceData.theta_perm_trichotomy`) one of the following
holds for all labels `y` at once: `θ (π y) = θ y`, or `θ (π y) ^ 2 = θ y ^ 2`, or
`θ (π y) ^ 5 = θ y ^ 5`.

The eighth power of every automorphism fixes the numbers `t y`, so their orders divide `480`.

* If the Galois permutation of some `φ` is a square root of `π` and `φ` raises the roots of unity
  of order `480` to the power `v`, then `t (π y) = t y ^ v ^ 4`, and `240` divides `v ^ 4 - 1`:
  the squares agree.
* Otherwise the fourth power of every automorphism fixes the `t y`, and their orders divide
  `240`.  For an automorphism that raises these roots to the power `11`, the square raises them
  to the power `121`: the squares agree, or the orders divide `120`.  Then an automorphism that
  raises to the power `7`, with square `49`, shows that the fifth powers agree or that the orders
  divide `24`; and the square of an automorphism fixes the roots of unity of order `24`, so
  `t (π y) = t y`.
-/

namespace ModularData

/-- Twice the fourth power of a number prime to `480` is `2` modulo `480`. -/
private theorem pow_four_mul_two_mod {v : ℕ} (hv : v.Coprime 480) : v ^ 4 * 2 % 480 = 2 := by
  have key : ∀ r < 480, Nat.Coprime r 480 → r ^ 4 * 2 % 480 = 2 := by decide +kernel
  have h1 : Nat.Coprime (v % 480) 480 := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hv
  have h2 := key (v % 480) (Nat.mod_lt _ (by norm_num)) h1
  rw [Nat.mul_mod, Nat.pow_mod]
  rw [Nat.mul_mod] at h2
  simpa using h2

/-- The square of a number prime to `24` is `1` modulo `24`. -/
private theorem pow_two_mod {v : ℕ} (hv : v.Coprime 24) : v ^ 2 % 24 = 1 := by
  have key : ∀ r < 24, Nat.Coprime r 24 → r ^ 2 % 24 = 1 := by decide +kernel
  have h1 : Nat.Coprime (v % 24) 24 := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hv
  have h2 := key (v % 24) (Nat.mod_lt _ (by norm_num)) h1
  rw [Nat.pow_mod]
  exact h2

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The powers of the square of a field automorphism permute the entries of `θ / γ` by the
powers of its Galois permutation. -/
theorem pow_two_pow_apply_div_gamma (h : IsCongruenceData N dual one S d θ D γ)
    (ψ : ℂ ≃+* ℂ) (k : ℕ) (y : I) :
    ((ψ ^ 2) ^ k) (θ y / γ) = θ ((h.perm ψ ^ k) y) / γ := by
  have h2 : ∀ z, (ψ ^ 2) z = ψ (ψ z) := fun z => by rw [pow_two, RingAut.mul_apply]
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, RingAut.mul_apply, h2, h.galois_perm_twist, ih, pow_succ,
      Equiv.Perm.mul_apply]

/-- Let the Galois permutation `π` of a field automorphism be an involution, and let every
Galois permutation be the identity, `π` or a square root of `π`.  Then `π` fixes the twists, or
fixes their squares, or fixes their fifth powers. -/
theorem theta_perm_trichotomy (h : IsCongruenceData N dual one S d θ D γ) (σ : ℂ ≃+* ℂ)
    (hσ : h.perm σ ^ 2 = 1)
    (hall : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ = 1 ∨ h.perm ψ = h.perm σ ∨ h.perm ψ ^ 2 = h.perm σ) :
    (∀ y, θ (h.perm σ y) = θ y) ∨ (∀ y, θ (h.perm σ y) ^ 2 = θ y ^ 2) ∨
      ∀ y, θ (h.perm σ y) ^ 5 = θ y ^ 5 := by
  have hγ := h.gamma_ne_zero
  suffices key : (∀ y, θ (h.perm σ y) / γ = θ y / γ) ∨
      (∀ y, (θ (h.perm σ y) / γ) ^ 2 = (θ y / γ) ^ 2) ∨
      ∀ y, (θ (h.perm σ y) / γ) ^ 5 = (θ y / γ) ^ 5 by
    rcases key with k | k | k
    · exact Or.inl fun y => (div_left_inj' hγ).mp (k y)
    · refine Or.inr (Or.inl fun y => ?_)
      have := k y
      rw [div_pow, div_pow] at this
      exact (div_left_inj' (pow_ne_zero 2 hγ)).mp this
    · refine Or.inr (Or.inr fun y => ?_)
      have := k y
      rw [div_pow, div_pow] at this
      exact (div_left_inj' (pow_ne_zero 5 hγ)).mp this
  have ht0 : ∀ y, θ y / γ ≠ 0 := fun y => div_ne_zero (h.pre.hθ0 y) hγ
  have hfour : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ ^ 4 = 1 := fun ψ => by
    rcases hall ψ with e | e | e
    · rw [e, one_pow]
    · rw [e, show 4 = 2 * 2 from rfl, pow_mul, hσ, one_pow]
    · rw [show 4 = 2 * 2 from rfl, pow_mul, e, hσ]
  have h480 : ∀ y, (θ y / γ) ^ 480 = 1 := fun y => by
    obtain ⟨m, hm, hm'⟩ := h.exists_twist_div_pow_eq_one y
    refine Complex.pow_eq_one_of_forall_ringEquiv_pow_eight hm hm' fun φ => ?_
    rw [show 8 = 2 * 4 from rfl, pow_mul, h.pow_two_pow_apply_div_gamma, hfour,
      Equiv.Perm.one_apply]
  by_cases hA : ∃ φ : ℂ ≃+* ℂ, h.perm φ ^ 2 = h.perm σ
  · -- some Galois permutation is a square root of `π`
    obtain ⟨φ, hφ⟩ := hA
    obtain ⟨v, hv, hφv⟩ := Complex.exists_coprime_forall_map_eq_pow φ (M := 480) (by norm_num)
    refine Or.inr (Or.inl fun y => ?_)
    have h1 := Complex.ringAut_pow_apply_eq_pow φ (hφv _ (h480 y)) 4
    rw [show 4 = 2 * 2 from rfl, pow_mul, h.pow_two_pow_apply_div_gamma, hφ] at h1
    rw [h1, ← pow_mul, pow_eq_pow_mod _ (h480 y), pow_four_mul_two_mod hv]
  · -- every Galois permutation is the identity or `π`
    have hB : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ = 1 ∨ h.perm ψ = h.perm σ := fun ψ => by
      rcases hall ψ with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ⟨ψ, e⟩ hA
    have htwo : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ ^ 2 = 1 := fun ψ => by
      rcases hB ψ with e | e
      · rw [e, one_pow]
      · rw [e, hσ]
    have hsq : ∀ (ψ : ℂ ≃+* ℂ) (y : I), (ψ ^ 2) (θ y / γ) = θ (h.perm ψ y) / γ := fun ψ y => by
      have := h.pow_two_pow_apply_div_gamma ψ 1 y
      rwa [pow_one, pow_one] at this
    have h240 : ∀ y, (θ y / γ) ^ 240 = 1 := fun y => by
      obtain ⟨m, hm, hm'⟩ := h.exists_twist_div_pow_eq_one y
      refine Complex.pow_eq_one_of_forall_ringEquiv_pow_four hm hm' fun φ => ?_
      rw [show 4 = 2 * 2 from rfl, pow_mul, h.pow_two_pow_apply_div_gamma, htwo,
        Equiv.Perm.one_apply]
    -- an automorphism that raises the roots of unity of order `240` to the power `11`
    obtain ⟨ψ, hψ⟩ := Complex.exists_ringEquiv_forall_map_eq_pow (M := 240) (u := 11)
      (by norm_num) (by norm_num)
    have h11 : ∀ y, θ (h.perm ψ y) / γ = (θ y / γ) ^ 121 := fun y => by
      have h1 := Complex.ringAut_pow_apply_eq_pow ψ (hψ _ (h240 y)) 2
      rw [hsq] at h1
      exact h1
    rcases hB ψ with e | e
    swap
    · refine Or.inr (Or.inl fun y => ?_)
      rw [← e, h11, ← pow_mul, pow_eq_pow_mod _ (h240 y)]
    have h120 : ∀ y, (θ y / γ) ^ 120 = 1 := fun y => by
      have h1 := h11 y
      rw [e, Equiv.Perm.one_apply] at h1
      have h2 : (θ y / γ) ^ 120 * (θ y / γ) = 1 * (θ y / γ) := by
        rw [← pow_succ, one_mul]
        exact h1.symm
      exact mul_right_cancel₀ (ht0 y) h2
    -- an automorphism that raises the roots of unity of order `120` to the power `7`
    obtain ⟨φ, hφ⟩ := Complex.exists_ringEquiv_forall_map_eq_pow (M := 120) (u := 7)
      (by norm_num) (by norm_num)
    have h7 : ∀ y, θ (h.perm φ y) / γ = (θ y / γ) ^ 49 := fun y => by
      have h1 := Complex.ringAut_pow_apply_eq_pow φ (hφ _ (h120 y)) 2
      rw [hsq] at h1
      exact h1
    rcases hB φ with e' | e'
    swap
    · refine Or.inr (Or.inr fun y => ?_)
      rw [← e', h7, ← pow_mul, pow_eq_pow_mod _ (h120 y)]
    have h24 : ∀ y, (θ y / γ) ^ 24 = 1 := fun y => by
      have h1 := h7 y
      rw [e', Equiv.Perm.one_apply] at h1
      have h2 : (θ y / γ) ^ 48 * (θ y / γ) = 1 * (θ y / γ) := by
        rw [← pow_succ, one_mul]
        exact h1.symm
      have h3 := mul_right_cancel₀ (ht0 y) h2
      have h4 : (θ y / γ) ^ 24 * ((θ y / γ) ^ 48) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_add]
        exact h120 y
      rwa [h3, one_pow, mul_one] at h4
    -- the automorphism `σ` itself
    obtain ⟨u, hu, hσu⟩ := Complex.exists_coprime_forall_map_eq_pow σ (M := 24) (by norm_num)
    refine Or.inl fun y => ?_
    have h1 := Complex.ringAut_pow_apply_eq_pow σ (hσu _ (h24 y)) 2
    rw [hsq, pow_eq_pow_mod _ (h24 y), pow_two_mod hu, pow_one] at h1
    exact h1

end IsCongruenceData

end ModularData
