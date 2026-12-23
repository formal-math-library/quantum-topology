import Canon.Lemmas.Algebra.RootOfUnityOrder
import Canon.Lemmas.LowRank.HardCoreFourDouble
import Canon.Lemmas.LowRank.InvolutionTwist

/-!
# Modular data of rank four with a Galois three-cycle: the corner of the `S`-matrix

Let `N`, `S`, `d`, `θ` be congruence data on four self-dual labels, and let the Galois
permutation of a field automorphism `σ` move the unit to `x`, `x` to `y` and `y` to the unit,
and fix the fourth label `z`.  With two signs `a`, `b` the rows of `S` are `(1, d x, d y, d z)`,
`(d x, a d y, b, a b d z)`, `(d y, b, a b d x, a d z)` and `(d z, a b d z, a d z, S z z)`
(`ModularData.IsCongruenceData.exists_sign_of_three_cycle`).  This file shows that `S z z = 0`
unless `θ x = θ y = 1`
(`ModularData.IsCongruenceData.S_eq_zero_of_card_eq_four_of_three_cycle_of_theta`).

Every Galois permutation commutes with the three-cycle, so it fixes `z` and maps the unit to
the unit, `x` or `y`.  Hence `n = S z z / d z` is an integer, `D² = (d z)² (3 + n²)` by the
orthogonality of the rows, and `t z = θ z / γ` has order dividing `24`.  With
`T = t 1 + t x + t y` and `T'` the sum of the inverses, the entries `(z, z)` of the relations
`s t⁻¹ s = t s t` and `s t s = t⁻¹ s t⁻¹` read `d z (T' + n² / t z) = n D (t z)²` and
`d z (T + n² t z) = n D / (t z)²`.  The numbers `t 1`, `t x`, `t y` form an orbit of the squares
of the field automorphisms, and `Complex.add_add_eq_zero_or_mul_eq_two_of_orbit` leaves three
cases.

* The three are equal: then `θ x = θ y = 1`.
* `T' = 0`: then `n = 0`, or `n d z = D (t z)³`, whose eighth power is `n⁸ = (3 + n²)⁴`.
* `T T' = 2`: the product of the two relations is `n³ D c = d z (2 n⁴ + 3 n² - 2)` with
  `c = (t z)³ + (t z)⁻³`, and `c² ∈ {0, 2, 4}`; the square,
  `(2 m² + 3 m - 2)² = m³ (m + 3) c²` with `m = n²`, has no solution in integers.
-/

namespace ModularData

open Finset Matrix

/-- The sum of the cubes of a root of unity of order dividing `24` and of its inverse is `0`
or a square root of `2` or of `4`. -/
private theorem cube_add_cube_inv {t i : ℂ} (ht : t ^ 24 = 1) (hti : t * i = 1) :
    t ^ 3 + i ^ 3 = 0 ∨ (t ^ 3 + i ^ 3) ^ 2 = 2 ∨ (t ^ 3 + i ^ 3) ^ 2 = 4 := by
  have ht0 : t ≠ 0 := fun h0 => by rw [h0] at ht; norm_num at ht
  have hi : i = t⁻¹ := eq_inv_of_mul_eq_one_right hti
  have key : (t ^ 3 + i ^ 3) * ((t ^ 3 + i ^ 3) ^ 2 - 2) * ((t ^ 3 + i ^ 3) ^ 2 - 4) = 0 := by
    rw [hi]
    field_simp
    linear_combination (t ^ 6 - 1) * ht
  rcases mul_eq_zero.mp key with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h1))

/-- The equation `(2 m² + 3 m - 2)² = m³ (m + 3) c` has no solution in integers `m ≥ 0` for
`c = 0`, `2`, `4`. -/
private theorem false_of_sq_eq {m : ℤ} (hm : 0 ≤ m) {c2 : ℤ} (hc : c2 = 0 ∨ c2 = 2 ∨ c2 = 4)
    (h : (2 * m ^ 2 + 3 * m - 2) ^ 2 = m ^ 3 * (3 + m) * c2) : False := by
  rcases hc with rfl | rfl | rfl
  · have h1 : (2 * m - 1) * (m + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp h1 with h2 | h2 <;> omega
  · have h1 : m ≤ 1 := by nlinarith [mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm]
    interval_cases m <;> norm_num at h
  · have h1 : m ^ 2 - 12 * m + 4 = 0 := by linear_combination h
    have h2 : m ≤ 12 := by nlinarith
    interval_cases m <;> norm_num at h1

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- The `S`-matrix of congruence data for which a Galois permutation moves the unit to `x`,
`x` to `y` and `y` to the unit, and fixes `z`: the entries on `x`, `y`, `z` are dimensions up
to two signs. -/
theorem exists_sign_of_three_cycle (h : IsCongruenceData N dual one S d θ D γ) {σ : ℂ ≃+* ℂ}
    {x y z : I} (h1 : h.perm σ one = x) (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (h4 : h.perm σ z = z) :
    ∃ a b : ℂ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ S x x = a * d y ∧ S x y = b ∧
      S y y = a * b * d x ∧ S x z = a * b * d z ∧ S y z = a * d z := by
  have hε := h.sign_eq_one_or σ
  have hσ := h.galois_perm σ
  have hsq : ∀ v, h.sign σ v * h.sign σ v = 1 := fun v => by
    rcases hε v with e | e <;> rw [e] <;> norm_num
  have hdz := h.pre.hd z
  have g1 := h.galois_S_one hε hσ x
  rw [h1, h2] at g1
  have g2 := h.galois_S_one hε hσ y
  rw [h1, h3, h.pre.hd1, mul_one] at g2
  have g3 := h.galois_S_one hε hσ z
  rw [h1, h4] at g3
  have g4 := h.galois_symm hσ x y
  rw [h3, h2, h.pre.hone] at g4
  have g5 := h.galois_symm hσ x z
  rw [h4, h2, g3] at g5
  have g6 := h.galois_symm hσ y z
  rw [h4, h3, h.pre.hsymm one z, h.pre.hone] at g6
  have hyz : S y z = h.sign σ one * h.sign σ x * d z := by
    linear_combination (-h.sign σ x) * g5 - S y z * hsq x
      + (h.sign σ x * h.sign σ one * d z) * hsq z
  have hz : h.sign σ one * h.sign σ z
      = h.sign σ one * h.sign σ x * (h.sign σ one * h.sign σ y) := by
    rw [hyz] at g6
    have h' : (h.sign σ z * (h.sign σ one * h.sign σ x) - h.sign σ y) * d z = 0 := by
      linear_combination g6
    have h'' := (mul_eq_zero.mp h').resolve_right hdz
    linear_combination (h.sign σ one * h.sign σ one * h.sign σ x) * h''
      - (h.sign σ one * h.sign σ z * h.sign σ x * h.sign σ x) * hsq one
      - (h.sign σ one * h.sign σ z) * hsq x
  refine ⟨h.sign σ one * h.sign σ x, h.sign σ one * h.sign σ y, ?_, ?_, g1, g2, ?_, ?_, hyz⟩
  · rcases hε one with e | e <;> rcases hε x with e' | e' <;> rw [e, e'] <;> norm_num
  · rcases hε one with e | e <;> rcases hε y with e' | e' <;> rw [e, e'] <;> norm_num
  · linear_combination (-h.sign σ x) * g4 - S y y * hsq x
      - (h.sign σ x * h.sign σ y * d x) * hsq one
  · rw [g3, hz]

/-- Congruence data on four self-dual labels for which a Galois permutation moves the unit to
`x`, `x` to `y` and `y` to the unit, and fixes `z`, have `S z z = 0`, unless the twists of `x`
and `y` are `1`. -/
theorem S_eq_zero_of_card_eq_four_of_three_cycle_of_theta
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 4)
    (hsd : ∀ v, dual v = v) {σ : ℂ ≃+* ℂ} {x y z : I}
    (hx : x ≠ one) (hy : y ≠ one) (hz : z ≠ one) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : h.perm σ one = x) (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (h4 : h.perm σ z = z) (hequal : θ x = 1 → θ y = 1 → False) : S z z = 0 := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f x + f y + f z :=
    sum_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hfour : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = z :=
    eq_or_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hD := h.D_ne_zero
  have hdz := h.pre.hd z
  have hγ := h.gamma_ne_zero
  obtain ⟨a, b, ha, hb, -, -, -, hxz', hyz'⟩ := h.exists_sign_of_three_cycle h1 h2 h3 h4
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hbb : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  -- every Galois permutation commutes with the three-cycle
  have hcomm : ∀ (ψ : ℂ ≃+* ℂ) (w : I), h.perm σ (h.perm ψ w) = h.perm ψ (h.perm σ w) :=
    fun ψ w => Equiv.Perm.congr_fun (h.perm_comm σ ψ) w
  have hfix : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ z = z := fun ψ => by
    have hc := hcomm ψ z
    rw [h4] at hc
    rcases hfour (h.perm ψ z) with e | e | e | e
    · rw [e, h1] at hc
      exact absurd hc hx
    · rw [e, h2] at hc
      exact absurd hc hxy.symm
    · rw [e, h3] at hc
      exact absurd hc hy.symm
    · exact e
  have horb : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ one = one ∨ h.perm ψ one = x ∨ h.perm ψ one = y :=
    fun ψ => by
      rcases hfour (h.perm ψ one) with e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd ((h.perm ψ).injective (e.trans (hfix ψ).symm)) hz.symm
  have hcube : ∀ ψ : ℂ ≃+* ℂ, h.perm ψ (h.perm ψ (h.perm ψ one)) = one := fun ψ => by
    have hρx : h.perm ψ x = h.perm σ (h.perm ψ one) := by rw [hcomm, h1]
    have hρy : h.perm ψ y = h.perm σ (h.perm ψ x) := by rw [hcomm, h2]
    rcases horb ψ with e | e | e
    · rw [e, e, e]
    · rw [e, h2] at hρx
      rw [hρx, h3] at hρy
      rw [e, hρx, hρy]
    · rw [e, h3] at hρx
      rw [hρx, h1] at hρy
      rw [e, hρy, hρx]
  -- the column of `z`
  obtain ⟨n, hn⟩ := h.exists_int_eq_div_dim hfix z
  have hzz : S z z = n * d z := by
    rw [← hn, div_mul_cancel₀ _ hdz]
  have hS1 : ∀ v, S one v = d v := fun v => by rw [h.pre.hsymm, h.pre.hone]
  have hzx : S z x = a * b * d z := by rw [h.pre.hsymm, hxz']
  have hzy : S z y = a * d z := by rw [h.pre.hsymm, hyz']
  have hR : D ^ 2 = d z ^ 2 * (3 + n ^ 2) := by
    have R := h.sum_S_mul_S z z
    rw [hsum, hsd, if_pos rfl] at R
    simp only [hS1, hxz', hyz', hzx, hzy, hzz, h.pre.hone] at R
    linear_combination -R + (d z ^ 2 * (1 + b * b)) * haa + (d z ^ 2) * hbb
  -- the entries `(z, z)` of the relations of the modular group
  have key : ∀ i0 ix iy iz tz : ℂ, d z / D * i0 * (d z / D)
      + a * b * d z / D * ix * (a * b * d z / D)
      + a * d z / D * iy * (a * d z / D) + n * d z / D * iz * (n * d z / D)
      = tz * tz * (n * d z / D) → d z * (i0 + ix + iy + n ^ 2 * iz) = n * D * tz ^ 2 := by
    intro i0 ix iy iz tz hraw
    field_simp at hraw
    linear_combination hraw - (d z * ix * b * b) * haa - (d z * ix) * hbb - (d z * iy) * haa
  have A := key _ _ _ _ _ (by
    have := h.sum_s_mul_inv_t_mul_s z z
    rw [hsum] at this
    simp only [hS1, hxz', hyz', hzx, hzy, hzz, h.pre.hone] at this
    exact this)
  have B := key _ _ _ _ _ (by
    have := h.sum_s_mul_t_mul_s z z
    rw [hsum, hsd] at this
    simp only [hS1, hxz', hyz', hzx, hzy, hzz, h.pre.hone] at this
    exact this)
  -- the twists
  have ht : ∀ v, θ v / γ ≠ 0 := fun v => div_ne_zero (h.pre.hθ0 v) hγ
  have htz : (θ z / γ) ^ 24 = 1 :=
    Complex.pow_twentyFour_eq_one_of_forall_apply_apply_eq (h.exists_twist_div_pow_eq_one z)
      fun τ => by rw [h.galois_perm_twist, hfix]
  have hti : θ z / γ * (θ z / γ)⁻¹ = 1 := mul_inv_cancel₀ (ht z)
  have hζ : ∃ m : ℕ, 0 < m ∧ ((θ one / γ)⁻¹) ^ m = 1 := by
    obtain ⟨m, hm, hm'⟩ := h.exists_twist_div_pow_eq_one one
    exact ⟨m, hm, by rw [inv_pow, hm', inv_one]⟩
  have hinv : ∀ (ψ : ℂ ≃+* ℂ) (v : I), ψ (ψ (θ v / γ)⁻¹) = (θ (h.perm ψ v) / γ)⁻¹ :=
    fun ψ v => by rw [map_inv₀, map_inv₀, h.galois_perm_twist]
  rcases Complex.add_add_eq_zero_or_mul_eq_two_of_orbit hζ (σ := σ)
      (ζ₁ := (θ x / γ)⁻¹) (ζ₂ := (θ y / γ)⁻¹) (by rw [hinv, h1]) (by rw [hinv, h2])
      (fun τ => by rw [hinv, hinv, hinv, hcube]) (fun τ => by
        rw [hinv]
        rcases horb τ with e | e | e <;> rw [e] <;> simp) with e | e | e
  · -- the three twists are equal
    exfalso
    have e1 : θ x / γ = θ one / γ := inv_injective e
    have hθx : θ x = 1 := by
      have := (div_left_inj' hγ).mp e1
      rwa [h.pre.hθ1] at this
    have hθy : θ y = 1 := by
      have e2 := congrArg (fun w => σ (σ w)) e1
      simp only [h.galois_perm_twist, h1, h2] at e2
      have := (div_left_inj' hγ).mp e2
      rwa [hθx] at this
    exact hequal hθx hθy
  · -- the sum of the three twists vanishes
    rw [e, zero_add] at A
    by_cases hn0 : (n : ℂ) = 0
    · rw [hzz, hn0, zero_mul]
    · exfalso
      have h' : (n : ℂ) * d z = D * (θ z / γ) ^ 3 := by
        have h'' : (n : ℂ) * ((n : ℂ) * d z - D * (θ z / γ) ^ 3) = 0 := by
          linear_combination (θ z / γ) * A - (n ^ 2 * d z) * hti
        have := (mul_eq_zero.mp h'').resolve_left hn0
        linear_combination this
      have h9 : ((n : ℂ) * d z) ^ 8 = (d z ^ 2 * (3 + (n : ℂ) ^ 2)) ^ 4 := by
        rw [h', mul_pow, ← pow_mul, htz, mul_one, ← hR, ← pow_mul]
      have h8 : (n : ℂ) ^ 8 = (3 + (n : ℂ) ^ 2) ^ 4 := by
        have h'' : d z ^ 8 * ((n : ℂ) ^ 8 - (3 + (n : ℂ) ^ 2) ^ 4) = 0 := by
          linear_combination h9
        have := (mul_eq_zero.mp h'').resolve_left (pow_ne_zero 8 hdz)
        linear_combination this
      have h8' : n ^ 8 = (3 + n ^ 2) ^ 4 := by exact_mod_cast h8
      have h10 : (n ^ 2) ^ 4 < (3 + n ^ 2) ^ 4 :=
        pow_lt_pow_left₀ (by linarith) (sq_nonneg n) (by norm_num)
      have h11 : (n ^ 2) ^ 4 = n ^ 8 := by ring
      linarith
  · -- the sum of the three twists has square norm `2`
    exfalso
    simp only [inv_inv] at e
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (θ z / γ) ^ 3 + (θ z / γ)⁻¹ ^ 3 := ⟨_, rfl⟩
    have E3 : (n : ℂ) ^ 3 * D * c = d z * (2 * (n : ℂ) ^ 4 + 3 * (n : ℂ) ^ 2 - 2) := by
      have h' : d z * ((n : ℂ) ^ 3 * D * c - d z * (2 * (n : ℂ) ^ 4 + 3 * (n : ℂ) ^ 2 - 2))
          = 0 := by
        rw [hc]
        linear_combination (-(d z ^ 2)) * e + (d z * (θ one / γ + θ x / γ + θ y / γ)) * A
          + (n * D * (θ z / γ) ^ 2 - n ^ 2 * d z * (θ z / γ)⁻¹) * B + (n : ℂ) ^ 2 * hR
          + (n ^ 2 * D ^ 2 * (θ z / γ * (θ z / γ)⁻¹ + 1) + n ^ 4 * d z ^ 2) * hti
      have := (mul_eq_zero.mp h').resolve_left hdz
      linear_combination this
    have K : (2 * (n : ℂ) ^ 4 + 3 * (n : ℂ) ^ 2 - 2) ^ 2
        = (n : ℂ) ^ 6 * (3 + (n : ℂ) ^ 2) * c ^ 2 := by
      have h' : d z ^ 2 * ((n : ℂ) ^ 6 * (3 + (n : ℂ) ^ 2) * c ^ 2
          - (2 * (n : ℂ) ^ 4 + 3 * (n : ℂ) ^ 2 - 2) ^ 2) = 0 := by
        linear_combination ((n : ℂ) ^ 3 * D * c
          + d z * (2 * (n : ℂ) ^ 4 + 3 * (n : ℂ) ^ 2 - 2)) * E3 - ((n : ℂ) ^ 6 * c ^ 2) * hR
      have := (mul_eq_zero.mp h').resolve_left (pow_ne_zero 2 hdz)
      linear_combination -this
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = n ^ 2 := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := hm ▸ sq_nonneg n
    have hmc : (m : ℂ) = (n : ℂ) ^ 2 := by rw [hm]; push_cast; ring
    have K' : (2 * (m : ℂ) ^ 2 + 3 * (m : ℂ) - 2) ^ 2 = (m : ℂ) ^ 3 * (3 + (m : ℂ)) * c ^ 2 := by
      rw [hmc]
      linear_combination K
    rcases cube_add_cube_inv htz hti with hc0 | hc2 | hc4
    · rw [← hc] at hc0
      rw [hc0] at K'
      exact false_of_sq_eq hm0 (c2 := 0) (Or.inl rfl) (by
        have : (2 * (m : ℂ) ^ 2 + 3 * (m : ℂ) - 2) ^ 2 = (m : ℂ) ^ 3 * (3 + (m : ℂ)) * (0 : ℤ) := by
          rw [K']; push_cast; ring
        exact_mod_cast this)
    · rw [← hc] at hc2
      rw [hc2] at K'
      exact false_of_sq_eq hm0 (c2 := 2) (Or.inr (Or.inl rfl)) (by
        have : (2 * (m : ℂ) ^ 2 + 3 * (m : ℂ) - 2) ^ 2 = (m : ℂ) ^ 3 * (3 + (m : ℂ)) * (2 : ℤ) := by
          rw [K']; push_cast; ring
        exact_mod_cast this)
    · rw [← hc] at hc4
      rw [hc4] at K'
      exact false_of_sq_eq hm0 (c2 := 4) (Or.inr (Or.inr rfl)) (by
        have : (2 * (m : ℂ) ^ 2 + 3 * (m : ℂ) - 2) ^ 2 = (m : ℂ) ^ 3 * (3 + (m : ℂ)) * (4 : ℤ) := by
          rw [K']; push_cast; ring
        exact_mod_cast this)

end IsCongruenceData

end ModularData
