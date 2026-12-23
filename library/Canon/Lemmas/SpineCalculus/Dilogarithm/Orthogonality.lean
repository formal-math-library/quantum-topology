/-
Orthogonality relations of the symmetrised quantum dilogarithm.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Symmetry

/-!
# Orthogonality relations

Symmetrised dilogarithms of opposite sign and opposite charge, at the same roots, are inverse
matrices: contracting two such tetrahedra along two faces gives Kronecker symbols.  These relations
give those of lune and bubble.

## Main results

* `SpineCalculus.Dilogarithm.dilogEntry_orthogonal_upper`: contraction along the faces opposite to
  `v₂` and `v₀`.
* `SpineCalculus.Dilogarithm.dilogEntry_orthogonal_lower`: contraction along the faces opposite to
  `v₃` and `v₁`.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable {N : ℕ} [NeZero N] {u v : ℂ}

/-- The shifted `ω` of the inverse dilogarithm against `ω`. -/
theorem omega_shift_mul (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (n : ZMod N) :
    omega N (u * chi N (-1)) v 1 n * (1 - u) = omega N u v 1 n * (1 - u * chi N n) := by
  induction n using zmod_induction with
  | h0 => simp [omega_zero]
  | hs n ih =>
    have a := omega_rec (curve_shift hc) hv (n + 1)
    have b := omega_rec hc hv (n + 1)
    rw [add_sub_cancel_right, mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel_comm_assoc] at a
    rw [add_sub_cancel_right] at b
    refine mul_right_cancel₀ (one_sub_ne_zero (pow_ne_one hc hv) n) ?_
    linear_combination (1 - u) * a + v * ih - (1 - u * chi N n) * b

/-- A sum of roots of unity against a product of fewer linear factors than their order vanishes. -/
theorem sum_chi_mul_prod_eq_zero (u : ℂ) (j : ℕ) :
    ∀ m : ZMod N, (∀ s ≤ j, m + (s : ℕ) ≠ 0) →
      ∑ n, chi N (m * n) * ∏ l ∈ range j, (1 - u * chi N (n - (l + 1 : ℕ))) = 0 := by
  induction j with
  | zero =>
    intro m hm
    simp_rw [range_zero, prod_empty, mul_one, mul_comm m]
    rw [sum_chi_mul, if_neg (by simpa using hm 0 le_rfl)]
  | succ j ih =>
    intro m hm
    have e : ∀ n, chi N (m * n) * ∏ l ∈ range (j + 1), (1 - u * chi N (n - (l + 1 : ℕ))) =
        chi N (m * n) * ∏ l ∈ range j, (1 - u * chi N (n - (l + 1 : ℕ))) -
          u * chi N (-(j + 1 : ℕ)) *
            (chi N ((m + 1) * n) * ∏ l ∈ range j, (1 - u * chi N (n - (l + 1 : ℕ)))) := fun n => by
      rw [prod_range_succ, add_mul m 1 n, one_mul, AddChar.map_add_eq_mul,
        sub_eq_add_neg n ((j + 1 : ℕ) : ZMod N), AddChar.map_add_eq_mul]
      ring
    rw [sum_congr rfl fun n _ => e n, sum_sub_distrib, ← mul_sum,
      ih m fun s hs => hm s (hs.trans j.le_succ),
      ih (m + 1) fun s hs => by simpa [add_comm, add_left_comm] using hm (s + 1) (by omega)]
    ring

/-- The sum of `1 / (1 - u ζ ^ n)` over the residues, times `1 - u ^ N`, is `N`. -/
theorem sum_inv_one_sub_mul (hu : u ^ N ≠ 1) :
    (∑ n, (1 - u * chi N n)⁻¹) * (1 - u ^ N) = N := by
  have e : ∀ n : ZMod N, (1 - u * chi N n)⁻¹ * (1 - u ^ N) =
      ∑ j ∈ range N, u ^ j * chi N (n * (j : ℕ)) := fun n => by
    rw [inv_mul_eq_iff_eq_mul₀ (one_sub_ne_zero hu n)]
    have h := mul_neg_geom_sum (u * chi N n) N
    rw [mul_pow u, chi_pow_card, mul_one] at h
    rw [← h]
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (j : ZMod N)]
  rw [sum_mul, sum_congr rfl fun n _ => e n, sum_comm]
  simp_rw [← mul_sum, sum_chi_mul]
  rw [sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [if_neg fun h => ?_, mul_zero]
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h) (not_le.2 (mem_range.1 hj))
  · exact fun h => absurd (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne N))) h

/-- The sum behind orthogonality: `[u]` times the correlation of `ω` with the inverse of its
shift is the Kronecker symbol. -/
theorem geomMean_mul_sum_omega (hc : u ^ N + v ^ N = 1) (hv : v ≠ 0) (k : ZMod N) :
    geomMean N u * ∑ n, chi N (-(k * n)) *
        (omega N u v 1 (n - k) / omega N (u * chi N (-1)) v 1 n) = if k = 0 then 1 else 0 := by
  have hu := pow_ne_one hc hv
  have hne := one_sub_ne_zero hu
  have hu1 : 1 - u ≠ 0 := by simpa using hne 0
  have hω := omega_ne_zero hc hv
  have hω' := omega_ne_zero (curve_shift hc) hv
  have base : ∀ n, omega N u v 1 n / omega N (u * chi N (-1)) v 1 n =
      (1 - u) * (1 - u * chi N n)⁻¹ := fun n => by
    have h := omega_shift_mul hc hv n
    field_simp [hne n, hω' n]
    linear_combination -h
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m < N ∧ (m : ZMod N) = k :=
    ⟨_, k.val_lt, ZMod.natCast_zmod_val k⟩
  rcases m with _ | j
  · simp only [Nat.cast_zero, zero_mul, neg_zero, AddChar.map_zero_eq_one, one_mul, sub_zero,
      base, ← mul_sum, if_true, geomMean]
    have h := sum_inv_one_sub_mul hu
    rw [← mul_neg_geom_sum] at h
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq (Nat.cast_ne_zero.2 (NeZero.ne N))]
    linear_combination h
  · have hk : ((j + 1 : ℕ) : ZMod N) ≠ 0 := fun h => by
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd j.succ_pos h) (not_le.2 hm)
    have step : ∀ n : ZMod N,
        omega N u v 1 (n - (j + 1 : ℕ)) / omega N (u * chi N (-1)) v 1 n =
          (1 - u) / v ^ (j + 1) * ∏ l ∈ range j, (1 - u * chi N (n - (l + 1 : ℕ))) := fun n => by
      have hdesc : omega N u v 1 (n - (j + 1 : ℕ)) * v ^ (j + 1) =
          omega N u v 1 n * ∏ l ∈ range (j + 1), (1 - u * chi N (n - (l : ℕ))) := by
        refine mul_right_cancel₀ (chi_ne_zero (-(n * ((j + 1 : ℕ) : ZMod N)))) ?_
        rw [omega_sub_natCast hc hv, mul_assoc,
          show chi N (-(n * ((j + 1 : ℕ) : ZMod N))) = ∏ _l ∈ range (j + 1), chi N (-n) by
            rw [prod_const, card_range, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg,
              mul_comm n],
          ← prod_mul_distrib]
        refine congrArg _ (prod_congr rfl fun l _ => ?_)
        rw [sub_mul, one_mul, mul_assoc, ← AddChar.map_add_eq_mul]
        ring_nf
      have h := omega_shift_mul hc hv n
      rw [prod_range_succ' (fun l => 1 - u * chi N (n - (l : ℕ))), Nat.cast_zero, sub_zero]
        at hdesc
      field_simp [hω' n, pow_ne_zero (j + 1) hv]
      linear_combination hdesc - (∏ l ∈ range j, (1 - u * chi N (n - (l + 1 : ℕ)))) * h
    rw [if_neg hk, sum_congr rfl fun n _ => by rw [step n, mul_left_comm, ← neg_mul], ← mul_sum,
      sum_chi_mul_prod_eq_zero u j _ fun s hs h => ?_, mul_zero, mul_zero]
    rw [neg_add_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

section Charged

variable {q : Fin 3 → ℂ} {P P' : Prop} [Decidable P] [Decidable P'] {c₀ c₁ : ℤ}

omit [NeZero N] in
/-- Opposite charges have inverse scalars. -/
theorem chargeScalar_mul_neg (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0) (h2 : q 2 ≠ 0) :
    chargeScalar N q c₀ c₁ * chargeScalar N q (-c₀) (-c₁) = 1 := by
  rw [chargeScalar, chargeScalar, ← mul_pow, mul_mul_mul_comm,
    ← zpow_add₀ (div_ne_zero (neg_ne_zero.2 h1) h2),
    ← zpow_add₀ (div_ne_zero (neg_ne_zero.2 h2) h0), add_neg_cancel, add_neg_cancel]
  simp

variable (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h0 : q 0 ≠ 0) (h1 : q 1 ≠ 0)
  (h2 : q 2 ≠ 0) (hP : P) (hP' : ¬ P')

include hN hq h0 h1 h2 hP hP'

/-- Two tetrahedra of opposite sign and charge glued along the faces opposite to `v₂` and `v₀`:
the contraction over `γ, δ` is the identity. -/
theorem dilogEntry_orthogonal_upper (α β α' β' : ZMod N) :
    ∑ γ, ∑ δ, dilogEntry N P q c₀ c₁ α β γ δ * dilogEntry N P' q (-c₀) (-c₁) α' β' γ δ =
      if α = α' ∧ β = β' then 1 else 0 := by
  simp only [dilogEntry_pos_eq hP, dilogEntry_neg_eq hP']
  set u := -(q 1) / q 2
  set v := -(q 0) / q 2
  have hc : u ^ N + v ^ N = 1 := curve_of_roots hN hq h2
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h2
  have hv : v ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h2
  have hH : dilogH N u⁻¹ ≠ 0 := dilogH_ne_zero (inv_ne_zero hu) (by
    rw [inv_pow, ne_eq, inv_eq_one]; exact pow_ne_one hc hv)
  by_cases hb : β = β'
  swap
  · rw [if_neg fun h => hb h.2]
    refine sum_eq_zero fun γ _ => sum_eq_zero fun δ _ => ?_
    split_ifs with e e'
    · exact absurd (e.symm.trans e') hb
    all_goals simp
  subst hb
  have hf := chargeScalar_mul_neg (N := N) (c₀ := c₀) (c₁ := c₁) h0 h1 h2
  set s := half N * (c₀ : ZMod N)
  set r := half N * (c₁ : ZMod N)
  set K := chi N (r * (α' - α) + (α - α') * (β - s - α') + half N * (α ^ 2 - α' ^ 2)) with hK
  calc _ = ∑ γ, K * geomMean N u * (chi N (-((α - α') * (γ - s - α'))) *
        (omega N u v 1 (γ - s - α' - (α - α')) /
          omega N (u * chi N (-1)) v 1 (γ - s - α'))) := by
        refine sum_congr rfl fun γ _ => ?_
        rw [sum_eq_single (β - γ) (fun δ _ h => mul_eq_zero_of_left
          (if_neg fun e => h (by linear_combination e)) _) (fun h => absurd (mem_univ _) h),
          if_pos (by ring), if_pos (by ring)]
        simp only [Int.cast_neg, mul_neg, ← sub_eq_add_neg]
        have e : chi N (r * (γ - α) + α * (β - γ) + half N * α ^ 2) *
            chi N (-r * (γ - α') - α' * (β - γ) - half N * α' ^ 2) =
            K * chi N (-((α - α') * (γ - s - α'))) := by
          rw [hK, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
          ring_nf
        rw [show γ - s - α = γ - s - α' - (α - α') by ring]
        set X := omega N u v 1 (γ - s - α' - (α - α'))
        set Y := omega N (u * chi N (-1)) v 1 (γ - s - α')
        set E₁ := chi N (r * (γ - α) + α * (β - γ) + half N * α ^ 2)
        set E₂ := chi N (-r * (γ - α') - α' * (β - γ) - half N * α' ^ 2)
        linear_combination (chargeScalar N q c₀ c₁ * chargeScalar N q (-c₀) (-c₁) *
          geomMean N u * X * Y⁻¹ * E₁ * E₂) * mul_inv_cancel₀ hH +
          (chargeScalar N q c₀ c₁ * chargeScalar N q (-c₀) (-c₁) *
          geomMean N u * X * Y⁻¹) * e + (geomMean N u * X * Y⁻¹ * K *
          chi N (-((α - α') * (γ - s - α')))) * hf
    _ = _ := by
        rw [← mul_sum, Fintype.sum_equiv (Equiv.subRight (s + α'))
          (fun γ => chi N (-((α - α') * (γ - s - α'))) *
            (omega N u v 1 (γ - s - α' - (α - α')) /
              omega N (u * chi N (-1)) v 1 (γ - s - α')))
          (fun n => chi N (-((α - α') * n)) *
            (omega N u v 1 (n - (α - α')) / omega N (u * chi N (-1)) v 1 n))
          (fun γ => by simp [sub_sub]), mul_assoc, geomMean_mul_sum_omega hc hv]
        by_cases h : α = α'
        · subst h
          simp [hK]
        · simp [h, sub_eq_zero]

/-- Two tetrahedra of opposite sign and charge glued along the faces opposite to `v₃` and `v₁`:
the contraction over `α, β` is the identity. -/
theorem dilogEntry_orthogonal_lower (γ δ γ' δ' : ZMod N) :
    ∑ α, ∑ β, dilogEntry N P q c₀ c₁ α β γ δ * dilogEntry N P' q (-c₀) (-c₁) α β γ' δ' =
      if γ = γ' ∧ δ = δ' then 1 else 0 := by
  set A : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
    of fun i j => dilogEntry N P q c₀ c₁ i.1 i.2 j.1 j.2
  set B : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
    of fun j i => dilogEntry N P' q (-c₀) (-c₁) i.1 i.2 j.1 j.2
  have h : A * B = 1 := by
    ext i i'
    simp only [mul_apply, A, B, of_apply, Fintype.sum_prod_type,
      dilogEntry_orthogonal_upper hN hq h0 h1 h2 hP hP', one_apply, Prod.ext_iff]
  have h' := Matrix.ext_iff.2 (mul_eq_one_comm.1 h) (γ', δ') (γ, δ)
  simp only [mul_apply, A, B, of_apply, Fintype.sum_prod_type, one_apply, Prod.ext_iff] at h'
  simpa [mul_comm, eq_comm] using h'

end Charged

end SpineCalculus.Dilogarithm

end
