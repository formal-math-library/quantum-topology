/-
Tetrahedral symmetries of the symmetrised quantum dilogarithm.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge
import Canon.Lemmas.SpineCalculus.Dilogarithm.CyclicDeterminant

/-!
# Tetrahedral symmetries of the symmetrised quantum dilogarithm

The three transpositions of adjacent vertices of a charged tetrahedron with positive
`b`-orientation act on the symmetrised dilogarithm by the matrices `S`, `T` of a projective
representation of `SL (2, ℤ)` and their inverses, up to a `2N`-th root of unity that does not
depend on the indices.  Its `N`-th power is `((-1) ^ c) ^ p` for the charge `c` of the pair of
edges that stays, so that it is a sign given by the charges.

## Main definitions

* `SpineCalculus.Dilogarithm.kerT`, `kerTInv`, `kerS`, `kerSInv`: the four matrices.

## Main results

* `SpineCalculus.Dilogarithm.dilogEntry_swap01_exact`, `dilogEntry_swap12`, `dilogEntry_swap23`;
  `dilogEntry_swap01` forgets the sign.
-/

noncomputable section

open Finset QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

variable (N : ℕ) [NeZero N]

/-- The positive square root of `N` as a complex number. -/
def rootN : ℂ := ((Real.sqrt N : ℝ) : ℂ)

/-- The phase `ν = (-1) ^ p g (1) / |g (1)|`, with `|g (1)| = N ^ (1 / 2)`.  With this sign the
braid relation and the tetrahedral symmetries hold up to `N`-th roots of unity and the signs of the
charges. -/
def nu : ℂ := (-1) ^ (N / 2) * dilogG N 1 / rootN N

/-- The matrix `T` with entries `ν ζ ^ (m ^ 2 / 2) δ (m + n)`. -/
def kerT : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun m n => if m + n = 0 then nu N * chi N (half N * m ^ 2) else 0

/-- The inverse of the matrix `T`. -/
def kerTInv : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun m n => if m + n = 0 then (nu N)⁻¹ * chi N (-(half N * m ^ 2)) else 0

/-- The matrix `S` with entries `N ^ (-1 / 2) ζ ^ (mn)`. -/
def kerS : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun m n => chi N (m * n) / rootN N

/-- The inverse of the matrix `S`. -/
def kerSInv : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun m n => chi N (-(m * n)) / rootN N

variable {N}

omit [NeZero N] in
/-- The root of `N` squares to `N`. -/
theorem rootN_mul_self : rootN N * rootN N = N := by
  rw [rootN, ← Complex.ofReal_mul, Real.mul_self_sqrt N.cast_nonneg, Complex.ofReal_natCast]

/-- The root of `N` is not zero. -/
theorem rootN_ne_zero : rootN N ≠ 0 := fun h => by
  simpa [h, NeZero.ne N, eq_comm] using rootN_mul_self (N := N)

/-- The phase `ν` is not zero. -/
theorem nu_ne_zero : nu N ≠ 0 :=
  div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) dilogG_one_ne_zero)
    rootN_ne_zero

/-- A sum against `T` has one term. -/
theorem sum_kerT (m : ZMod N) (F : ZMod N → ℂ) :
    ∑ n, kerT N m n * F n = nu N * chi N (half N * m ^ 2) * F (-m) := by
  rw [sum_eq_single (-m) (fun n _ hn => by
    simp [kerT, show m + n ≠ 0 from fun h => hn (eq_neg_of_add_eq_zero_right h)]) (by simp)]
  simp [kerT]

/-- A sum against the inverse of `T` has one term. -/
theorem sum_kerTInv (m : ZMod N) (F : ZMod N → ℂ) :
    ∑ n, kerTInv N m n * F n = (nu N)⁻¹ * chi N (-(half N * m ^ 2)) * F (-m) := by
  rw [sum_eq_single (-m) (fun n _ hn => by
    simp [kerTInv, show m + n ≠ 0 from fun h => hn (eq_neg_of_add_eq_zero_right h)]) (by simp)]
  simp [kerTInv]

variable {q : Fin 3 → ℂ} {c₀ c₁ : ℤ}

/-- The entries of the symmetrised dilogarithm of a positive tetrahedron, in the two ratios. -/
theorem dilogEntry_pos_eq {pos : Prop} [Decidable pos] (hp : pos) (α β γ δ : ZMod N) :
    dilogEntry N pos q c₀ c₁ α β γ δ =
      if γ + δ = β then
        chargeScalar N q c₀ c₁ * dilogH N (-(q 1) / q 2)⁻¹ *
          chi N (half N * c₁ * (γ - α) + α * δ + half N * α ^ 2) *
          omega N (-(q 1) / q 2) (-(q 0) / q 2) 1 (γ - half N * c₀ - α)
      else 0 := by
  simp only [dilogEntry, chargeKernel, matrixDilog, if_pos hp, ← half.eq_def, ← mul_assoc]
  by_cases h : γ + δ = β
  · rw [if_pos h, if_pos (by rw [← h]; ring), omega_eq_ratio,
      show q 1 / -q 2 = -(q 1) / q 2 by ring, show q 0 / -q 2 = -(q 0) / q 2 by ring,
      show -q 2 / q 1 = (-(q 1) / q 2)⁻¹ by rw [inv_div, div_neg, neg_div],
      chargeScalar]
    simp only [chi, AddChar.map_add_eq_mul]
    ring
  · rw [if_neg h, if_neg fun e => h (by linear_combination e), mul_zero]

/-- The entries of the symmetrised dilogarithm of a negative tetrahedron, in the two ratios. -/
theorem dilogEntry_neg_eq {pos : Prop} [Decidable pos] (hp : ¬ pos) (α β γ δ : ZMod N) :
    dilogEntry N pos q c₀ c₁ α β γ δ =
      if γ + δ = β then
        chargeScalar N q c₀ c₁ * (geomMean N (-(q 1) / q 2) / dilogH N (-(q 1) / q 2)⁻¹) *
          chi N (half N * c₁ * (γ - α) - α * δ - half N * α ^ 2) /
          omega N (-(q 1) / q 2 * chi N (-1)) (-(q 0) / q 2) 1 (γ + half N * c₀ - α)
      else 0 := by
  simp only [dilogEntry, chargeKernel, matrixDilogInv, if_neg hp, ← half.eq_def, ← geomMean.eq_def,
    ← mul_assoc]
  by_cases h : γ + δ = β
  · rw [if_pos h, if_pos (by rw [← h]; ring), omega_eq_ratio,
      show q 1 / -q 2 = -(q 1) / q 2 by ring, show q 0 / -q 2 = -(q 0) / q 2 by ring,
      show q 1 / ZMod.stdAddChar (1 : ZMod N) / -q 2 = -(q 1) / q 2 * chi N (-1) by
        rw [AddChar.map_neg_eq_inv]; ring,
      show -q 2 / q 1 = (-(q 1) / q 2)⁻¹ by rw [inv_div, div_neg, neg_div],
      show half N * (c₁ : ZMod N) * (γ - α) - α * δ - half N * α ^ 2 =
        half N * (c₁ : ZMod N) * (γ - α) + (-(α * δ) - half N * α ^ 2) by ring,
      AddChar.map_add_eq_mul, chargeScalar]
    ring
  · rw [if_neg h, if_neg fun e => h (by linear_combination e), mul_zero]

omit [NeZero N] in
/-- The curve of the ratios of three `N`-th roots of numerators. -/
theorem curve_of_roots (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h2 : q 2 ≠ 0) :
    (-(q 1) / q 2) ^ N + (-(q 0) / q 2) ^ N = 1 := by
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h2), hN.neg_pow, hN.neg_pow]
  linear_combination -hq

omit [NeZero N] in
/-- A power of a power of `-1` is its own `N`-th power for odd `N`. -/
theorem neg_one_zpow_pow_pow (hN : Odd N) (m : ℤ) (k : ℕ) :
    (((-1 : ℂ) ^ m) ^ k) ^ N = ((-1 : ℂ) ^ m) ^ k := by
  rcases Int.even_or_odd m with h | h
  · rw [h.neg_one_zpow, one_pow, one_pow]
  · rw [h.neg_one_zpow, ← pow_mul, mul_comm, pow_mul, hN.neg_one_pow]

/-- The scalars of the transpositions `(01)` and `(23)` agree up to the sign of the charge `c₀`
and an `N`-th root of unity. -/
theorem scalar_swap01 (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0)
    (h : ∀ i, q i ≠ 0) (c₀ c₁ : ℤ) :
    ∃ c : ℂ, c ^ N = ((-1 : ℂ) ^ c₀) ^ (N / 2) ∧
      chargeScalar N ![q 0, q 2, q 1] c₀ (1 - c₀ - c₁) *
        (geomMean N (-(q 1) / q 2)⁻¹ / dilogH N (-(q 1) / q 2)) =
      c * (chargeScalar N q c₀ c₁ * dilogH N (-(q 1) / q 2)⁻¹) := by
  have hc := curve_of_roots hN hq (h 2)
  set u := -(q 1) / q 2 with hu
  set b := -(q 2) / q 0 with hb
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 1)) (h 2)
  have hb0 : b ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 2)) (h 0)
  have hu1 : u ^ N ≠ 1 := pow_ne_one hc (div_ne_zero (neg_ne_zero.2 (h 0)) (h 2))
  have hf : chargeScalar N ![q 0, q 2, q 1] c₀ (1 - c₀ - c₁) =
      ((-1 : ℂ) ^ c₀) ^ (N / 2) * (u ^ (N / 2) * chargeScalar N q c₀ c₁) := by
    simp only [chargeScalar, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    rw [show -q 2 / q 1 = u⁻¹ by rw [hu, inv_div, div_neg, neg_div],
      show -q 1 / q 0 = (-1) * (u * b) by
        rw [hu, hb, neg_one_mul]; field_simp [h 2],
      inv_zpow', mul_zpow, mul_zpow, ← hu, ← hb, ← mul_pow, ← mul_pow]
    congr 1
    rw [show - -(1 - c₀ - c₁) = 1 + -c₁ + -c₀ by ring, zpow_add₀ hu0, zpow_add₀ hu0, zpow_one]
    have : u ^ (-c₀) * u ^ c₀ = 1 := by rw [← zpow_add₀ hu0, neg_add_cancel, zpow_zero]
    linear_combination (u * u ^ (-c₁) * ((-1) ^ c₀) * b ^ c₀) * this
  have hgm : geomMean N u⁻¹ = u⁻¹ ^ (N / 2) * (u⁻¹ ^ (N / 2) * geomMean N u) := by
    rw [geomMean, geomMean, ← mul_assoc, ← pow_add, ← mul_div_assoc, mul_sum,
      show N / 2 + N / 2 = N - 1 by obtain ⟨p, hp⟩ := hN; omega, ← sum_range_reflect]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [show u ^ k = u⁻¹⁻¹ ^ k by rw [inv_inv], inv_pow u⁻¹,
      ← pow_sub₀ _ (inv_ne_zero hu0) (by omega)]
  rw [hf, mul_assoc]
  obtain ⟨c, hcp, hcc⟩ := (dilogH_mul_dilogH_inv hN hu0 hu1).symm
  refine ⟨((-1 : ℂ) ^ c₀) ^ (N / 2) * c, by
    rw [mul_pow, hcp, mul_one, neg_one_zpow_pow_pow hN], ?_⟩
  rw [mul_assoc (((-1 : ℂ) ^ c₀) ^ (N / 2)) c]
  congr 1
  have hH := dilogH_ne_zero hu0 hu1
  have hup : u ^ (N / 2) * u⁻¹ ^ (N / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
  rw [hgm, mul_div_assoc', div_eq_iff hH]
  linear_combination (chargeScalar N q c₀ c₁) * hcc +
    (chargeScalar N q c₀ c₁ * u⁻¹ ^ (N / 2) * geomMean N u) * hup

/-- The transposition `(01)` of a positive tetrahedron acts by `T`, up to an `N`-th root of the
sign `((-1) ^ c₀) ^ p`. -/
theorem dilogEntry_swap01_exact {P P' : Prop} [Decidable P] [Decidable P'] (hP : P) (hP' : ¬ P')
    (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (c₀ c₁ : ℤ) :
    ∃ c : ℂ, c ^ N = ((-1 : ℂ) ^ c₀) ^ (N / 2) ∧ ∀ α β γ δ : ZMod N,
      dilogEntry N P' ![q 0, q 2, q 1] c₀ (1 - c₀ - c₁) α δ γ β =
        c * ∑ a, ∑ g, kerTInv N α a * kerT N γ g * dilogEntry N P q c₀ c₁ a β g δ := by
  obtain ⟨c, hc, hcc⟩ := scalar_swap01 hN hq h c₀ c₁
  set s := half N * (c₀ : ZMod N) with hs
  refine ⟨c * chi N (half N * (s ^ 2 - s)), ?_, fun α β γ δ => ?_⟩
  · rw [mul_pow, hc, chi_pow_card, mul_one]
  simp only [mul_assoc (kerTInv N α _), ← mul_sum, sum_kerTInv, sum_kerT]
  rw [dilogEntry_neg_eq hP', dilogEntry_pos_eq hP]
  by_cases hd : γ + β = δ
  swap
  · rw [if_neg hd, if_neg fun e => hd (by linear_combination -e)]
    simp
  rw [if_pos hd, if_pos (by rw [← hd]; ring)]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  have hc0 := curve_of_roots hN hq (h 2)
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 1)) (h 2)
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 0)) (h 2)
  have e1 : -q 2 / q 1 = u⁻¹ := by rw [hu, inv_div, div_neg, neg_div]
  have e2 : -q 0 / q 1 = -v / u := by rw [hu, hv]; field_simp [h 1, h 2]
  rw [e1, e2, inv_inv, show -γ - half N * (c₀ : ZMod N) - -α = -(γ + s - α) by ring, ← hs,
    div_eq_mul_inv _ (omega N (u⁻¹ * chi N (-1)) (-v / u) 1 (γ + s - α)),
    ← omega_neg_mul hN hc0 hu0 hv0, hcc]
  set W := omega N u v 1 (-(γ + s - α))
  have hx : chi N (half N * (((1 - c₀ - c₁ : ℤ) : ZMod N)) * (γ - α) - α * β - half N * α ^ 2) *
      chi N (half N * ((γ + s - α) ^ 2 - (γ + s - α))) =
      chi N (half N * (s ^ 2 - s)) * (chi N (-(half N * α ^ 2)) * (chi N (half N * γ ^ 2) *
        chi N (half N * (c₁ : ZMod N) * (-γ - -α) + -α * δ + half N * (-α) ^ 2))) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    subst hd
    rw [hs]
    linear_combination ((γ - α) * (half N * (c₀ : ZMod N)) - α * γ) * half_mul_two hN
  have hn : (nu N)⁻¹ * nu N = 1 := inv_mul_cancel₀ nu_ne_zero
  linear_combination (c * chargeScalar N q c₀ c₁ * dilogH N u⁻¹ * W) * hx -
    (c * chargeScalar N q c₀ c₁ * dilogH N u⁻¹ * W * chi N (half N * (s ^ 2 - s)) *
      chi N (-(half N * α ^ 2)) * chi N (half N * γ ^ 2) *
      chi N (half N * (c₁ : ZMod N) * (-γ - -α) + -α * δ + half N * (-α) ^ 2)) * hn

/-- The transposition `(01)` of a positive tetrahedron acts by `T`, up to a `2N`-th root of
unity. -/
theorem dilogEntry_swap01 {P P' : Prop} [Decidable P] [Decidable P'] (hP : P) (hP' : ¬ P')
    (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (c₀ c₁ : ℤ) :
    ∃ c : ℂ, c ^ (2 * N) = 1 ∧ ∀ α β γ δ : ZMod N,
      dilogEntry N P' ![q 0, q 2, q 1] c₀ (1 - c₀ - c₁) α δ γ β =
        c * ∑ a, ∑ g, kerTInv N α a * kerT N γ g * dilogEntry N P q c₀ c₁ a β g δ := by
  obtain ⟨c, hc, H⟩ := dilogEntry_swap01_exact hP hP' hN hq h c₀ c₁
  refine ⟨c, ?_, H⟩
  rw [mul_comm 2 N, pow_mul, hc]
  rcases Int.even_or_odd c₀ with h | h <;> simp [h.neg_one_zpow, ← pow_mul]

/-- The transposition `(23)` of a positive tetrahedron acts by `S`. -/
theorem dilogEntry_swap23 {P P' : Prop} [Decidable P] [Decidable P'] (hP : P) (hP' : ¬ P')
    (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (c₀ c₁ : ℤ) :
    ∃ c : ℂ, c ^ N = ((-1 : ℂ) ^ c₀) ^ (N / 2) ∧ ∀ α β γ δ : ZMod N,
      dilogEntry N P' ![q 0, q 2, q 1] c₀ (1 - c₀ - c₁) γ β α δ =
        c * ∑ b, ∑ d, kerSInv N β b * kerS N δ d * dilogEntry N P q c₀ c₁ α b γ d := by
  obtain ⟨c, hc, hcc⟩ := scalar_swap01 hN hq h c₀ c₁
  set s := half N * (c₀ : ZMod N) with hs
  refine ⟨c * chi N (half N * (s ^ 2 - s)), ?_, fun α β γ δ => ?_⟩
  · rw [mul_pow, hc, chi_pow_card, mul_one]
  set K := chargeScalar N q c₀ c₁ * dilogH N (-(q 1) / q 2)⁻¹ *
    chi N (half N * (c₁ : ZMod N) * (γ - α) + half N * α ^ 2 - β * γ) *
    omega N (-(q 1) / q 2) (-(q 0) / q 2) 1 (γ - half N * c₀ - α) with hK
  have hsum : ∑ b, ∑ d, kerSInv N β b * kerS N δ d * dilogEntry N P q c₀ c₁ α b γ d =
      if α + δ = β then K else 0 := by
    rw [sum_comm]
    have inner : ∀ d, ∑ b, kerSInv N β b * kerS N δ d * dilogEntry N P q c₀ c₁ α b γ d =
        K / N * chi N (d * (α + δ - β)) := fun d => by
      rw [sum_eq_single (γ + d) (fun b _ hb => by
        rw [dilogEntry_pos_eq hP, if_neg (Ne.symm hb), mul_zero]) (by simp),
        dilogEntry_pos_eq hP, if_pos rfl, kerS, kerSInv, of_apply, of_apply, div_mul_div_comm,
        rootN_mul_self, hK]
      have e : chi N (-(β * (γ + d))) * chi N (δ * d) *
          chi N (half N * (c₁ : ZMod N) * (γ - α) + α * d + half N * α ^ 2) =
          chi N (half N * (c₁ : ZMod N) * (γ - α) + half N * α ^ 2 - β * γ) *
            chi N (d * (α + δ - β)) := by
        simp only [← AddChar.map_add_eq_mul]
        congr 1
        ring
      linear_combination (chargeScalar N q c₀ c₁ * dilogH N (-(q 1) / q 2)⁻¹ *
        omega N (-(q 1) / q 2) (-(q 0) / q 2) 1 (γ - half N * c₀ - α) / N) * e
    rw [sum_congr rfl fun d _ => inner d, ← mul_sum, sum_chi_mul]
    simp only [sub_eq_zero, mul_ite, mul_zero,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne N) : (N : ℂ) ≠ 0)]
  rw [hsum, dilogEntry_neg_eq hP']
  by_cases hd : α + δ = β
  swap
  · rw [if_neg hd, if_neg hd]
    simp
  rw [if_pos hd, if_pos hd, hK]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  have hc0 := curve_of_roots hN hq (h 2)
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 1)) (h 2)
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 0)) (h 2)
  have e1 : -q 2 / q 1 = u⁻¹ := by rw [hu, inv_div, div_neg, neg_div]
  have e2 : -q 0 / q 1 = -v / u := by rw [hu, hv]; field_simp [h 1, h 2]
  rw [e1, e2, inv_inv, show γ - half N * (c₀ : ZMod N) - α = -(α + s - γ) by rw [hs]; ring, ← hs,
    div_eq_mul_inv _ (omega N (u⁻¹ * chi N (-1)) (-v / u) 1 (α + s - γ)),
    ← omega_neg_mul hN hc0 hu0 hv0, hcc]
  set W := omega N u v 1 (-(α + s - γ))
  have hx : chi N (half N * (((1 - c₀ - c₁ : ℤ) : ZMod N)) * (α - γ) - γ * δ - half N * γ ^ 2) *
      chi N (half N * ((α + s - γ) ^ 2 - (α + s - γ))) =
      chi N (half N * (s ^ 2 - s)) *
        chi N (half N * (c₁ : ZMod N) * (γ - α) + half N * α ^ 2 - β * γ) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    subst hd
    rw [hs]
    linear_combination ((α - γ) * (half N * (c₀ : ZMod N)) - α * γ) * half_mul_two hN
  linear_combination (c * chargeScalar N q c₀ c₁ * dilogH N u⁻¹ * W) * hx

/-- The transposition `(12)` of a positive tetrahedron acts by `S` and `T`. -/
theorem dilogEntry_swap12 {P P' : Prop} [Decidable P] [Decidable P'] (hP : P) (hP' : ¬ P')
    (hN : Odd N) (hq : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (h : ∀ i, q i ≠ 0) (c₀ c₁ : ℤ) :
    ∃ c : ℂ, c ^ N = ((-1 : ℂ) ^ c₁) ^ (N / 2) ∧ ∀ α β γ δ : ZMod N,
      dilogEntry N P' ![q 2, q 1, q 0] (1 - c₀ - c₁) c₁ α γ β δ =
        c * ∑ a, ∑ d, kerSInv N α a * kerT N δ d * dilogEntry N P q c₀ c₁ a β γ d := by
  have hc0 := curve_of_roots hN hq (h 2)
  set u := -(q 1) / q 2 with hu
  set v := -(q 0) / q 2 with hv
  have hu0 : u ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 1)) (h 2)
  have hv0 : v ≠ 0 := div_ne_zero (neg_ne_zero.2 (h 0)) (h 2)
  set C := gaussFourier N u v 0 * omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N) with hC
  obtain ⟨c, hc, hcc⟩ := gaussFourier_constant hN hc0 hu0 hv0
  set f := chargeScalar N q c₀ c₁
  refine ⟨((-1 : ℂ) ^ c₁) ^ (N / 2) * c⁻¹ * chi N (half N * (half N * (c₁ : ZMod N)) ^ 2), ?_,
    fun α β γ δ => ?_⟩
  · rw [mul_pow, mul_pow, inv_pow, hc, inv_one, mul_one, chi_pow_card, mul_one,
      neg_one_zpow_pow_pow hN]
  -- the two ratios of the transposed tetrahedron
  have e1 : -q 1 / q 0 = -u / v := by rw [hu, hv]; field_simp [h 0, h 2]
  have e2 : -q 2 / q 0 = v⁻¹ := by rw [hv, inv_div, div_neg, neg_div]
  have hb0 : v⁻¹ ≠ 0 := inv_ne_zero hv0
  have hf : chargeScalar N ![q 2, q 1, q 0] (1 - c₀ - c₁) c₁ =
      ((-1 : ℂ) ^ c₁) ^ (N / 2) * (v ^ (N / 2) * f) := by
    simp only [chargeScalar, f, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    rw [e1, e2, ← hu, show -q 0 / q 2 = v from hv.symm, ← mul_pow, ← mul_pow]
    congr 1
    rw [show -u / v = (-1) * u * v⁻¹ by ring, mul_zpow, mul_zpow,
      show (1 : ℤ) - c₀ - c₁ = 1 + -c₁ + -c₀ by ring, zpow_add₀ hv0, zpow_add₀ hv0, zpow_one,
      inv_zpow' v c₀, inv_zpow' v (-c₁), neg_neg,
      show (-1 : ℂ) ^ (-c₁) = (-1) ^ c₁ by rw [zpow_neg, ← inv_zpow, inv_neg_one]]
    have : v ^ c₁ * v ^ (-c₁) = 1 := by rw [← zpow_add₀ hv0, add_neg_cancel, zpow_zero]
    linear_combination ((-1 : ℂ) ^ c₁ * u ^ (-c₁) * v * v ^ (-c₀)) * this
  simp only [mul_assoc (kerSInv N α _), ← mul_sum, sum_kerT]
  rw [dilogEntry_neg_eq hP']
  by_cases hd : β + δ = γ
  swap
  · rw [if_neg hd]
    rw [sum_eq_zero fun a _ => ?_, mul_zero]
    rw [dilogEntry_pos_eq hP, if_neg fun e => hd (by linear_combination -e), mul_zero, mul_zero]
  rw [if_pos hd, hf]
  simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
  rw [e1, show -q 2 / q 0 = v⁻¹ from e2]
  set L := α + δ + half N * (c₁ : ZMod N) with hL
  set m := γ - half N * (c₀ : ZMod N) with hm
  set E := half N * δ ^ 2 + half N * (c₁ : ZMod N) * γ - L * m + half N * m ^ 2 with hE
  have hsum : ∑ a, kerSInv N α a *
      (nu N * chi N (half N * δ ^ 2) * dilogEntry N P q c₀ c₁ a β γ (-δ)) =
      f * dilogH N u⁻¹ * (nu N / rootN N) * chi N E * gaussFourier N u v (L - m) := by
    rw [gaussFourier, mul_sum]
    refine Fintype.sum_equiv (Equiv.subLeft m) _ _ fun a => ?_
    rw [dilogEntry_pos_eq hP, if_pos (by rw [← hd]; ring), kerSInv, of_apply, ← hu, ← hv, ← hm]
    simp only [Equiv.subLeft_apply]
    have e : chi N (-(α * a)) * chi N (half N * δ ^ 2) *
        chi N (half N * (c₁ : ZMod N) * (γ - a) + a * -δ + half N * a ^ 2) =
        chi N E * chi N (half N * (m - a) ^ 2 + (L - m) * (m - a)) := by
      simp only [← AddChar.map_add_eq_mul]
      congr 1
      rw [hE, hL]
      linear_combination (m * a - m ^ 2) * half_mul_two hN
    linear_combination (f * dilogH N u⁻¹ * omega N u v 1 (m - a) * nu N / rootN N) * e
  rw [hsum]
  have hG := gaussFourier_mul_omega hN hc0 hv0 (L - m)
  rw [← hC] at hG
  have hk : half N - (L - m) = β + half N * ((1 - c₀ - c₁ : ℤ) : ZMod N) - α := by
    push_cast
    rw [hL, hm, ← hd]
    ring
  rw [← hk]
  set W := omega N (-u / v * chi N (-1)) v⁻¹ 1 (half N - (L - m))
  have hW : W ≠ 0 := omega_ne_zero (curve_shift (curve_dual hN hc0 hv0)) hb0 _
  set K := chi N (half N * (half N * (c₁ : ZMod N)) ^ 2)
  have hx : chi N (half N * (c₁ : ZMod N) * (β - α) - α * δ - half N * α ^ 2) *
      chi N (half N * (L - m) ^ 2) = K * chi N E := by
    simp only [K, ← AddChar.map_add_eq_mul]
    congr 1
    rw [hE, hL]
    subst hd
    linear_combination ((α + δ) * (half N * (c₁ : ZMod N)) + α * δ -
      (α + δ + half N * (c₁ : ZMod N)) * m) * half_mul_two hN
  have hH : dilogH N (-u / v)⁻¹ ≠ 0 := dilogH_ne_zero
    (inv_ne_zero (div_ne_zero (neg_ne_zero.2 hu0) hv0)) (by
      rw [inv_pow, ne_eq, inv_eq_one]
      exact pow_ne_one (curve_dual hN hc0 hv0) hb0)
  have hnu : nu N / rootN N = (-1) ^ (N / 2) * dilogG N 1 / N := by
    rw [nu, div_div, rootN_mul_self]
  have hc1 : c ≠ 0 := by
    rintro rfl
    simp [NeZero.ne N] at hc
  have hvp : v ^ (N / 2) * v⁻¹ ^ (N / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hv0, one_pow]
  rw [hnu]
  rw [div_eq_iff hW]
  rw [← hC] at hcc
  set X := chi N (half N * (c₁ : ZMod N) * (β - α) - α * δ - half N * α ^ 2)
  set σ := ((-1 : ℂ) ^ c₁) ^ (N / 2)
  set H' := dilogH N (-u / v)⁻¹
  refine mul_right_cancel₀ (mul_ne_zero hc1 hH) ?_
  calc _ = σ * v ^ (N / 2) * f * X * (c * geomMean N (-u / v)) * (H' * H'⁻¹) := by ring
    _ = σ * f * X * dilogH N u⁻¹ * ((-1) ^ (N / 2) * dilogG N 1 / N) * H' * C *
        (v ^ (N / 2) * v⁻¹ ^ (N / 2)) := by
        rw [← hcc, mul_inv_cancel₀ hH]; ring
    _ = σ * f * X * dilogH N u⁻¹ * ((-1) ^ (N / 2) * dilogG N 1 / N) * H' *
        (gaussFourier N u v (L - m) * chi N (half N * (L - m) ^ 2) * W) := by
        rw [hvp, mul_one, hG]
    _ = σ * (c⁻¹ * c) * f * X * dilogH N u⁻¹ * ((-1) ^ (N / 2) * dilogG N 1 / N) * H' *
        (gaussFourier N u v (L - m) * chi N (half N * (L - m) ^ 2) * W) := by
        rw [inv_mul_cancel₀ hc1, mul_one]
    _ = σ * c⁻¹ * c * f * dilogH N u⁻¹ * ((-1) ^ (N / 2) * dilogG N 1 / N) * H' * W *
        gaussFourier N u v (L - m) * (X * chi N (half N * (L - m) ^ 2)) := by ring
    _ = _ := by rw [hx]; ring

end SpineCalculus.Dilogarithm

end
