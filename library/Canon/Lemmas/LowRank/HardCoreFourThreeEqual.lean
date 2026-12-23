import Canon.Lemmas.LowRank.HardCoreFourDouble
import Canon.Lemmas.LowRank.Invertible

/-!
# Modular data of rank four with a Galois cycle of length three: equal twists

Let `N`, `S`, `d`, `θ` be congruence data on four self-dual labels `1`, `x`, `y`, `z`, none of
which but the unit is invertible, whose `S`-matrix has the shape that a Galois permutation
`1 ↦ x ↦ y ↦ 1` fixing `z` forces: `S x x = a d y`, `S x y = b`, `S x z = a b d z` and
`S y z = a d z` with signs `a`, `b`.  This file excludes the case in which the twists of `x` and
`y` are `1`, as that of the unit
(`ModularData.IsCongruenceData.false_of_card_eq_four_of_three_cycle_of_theta_eq_one`).

For two different labels `u`, `v` among `1`, `x`, `y` the relation `s t⁻¹ s = t s t` and the
orthogonality of the rows of `S` give `((θ z)⁻¹ - 1) γ³ S u z S z v = D S u v`.  The pair
`(x, y)` gives `((θ z)⁻¹ - 1) γ³ (d z)² = D`, and then the pairs `(1, x)` and `(1, y)` give
`d x = a b` and `d y = a`.  So every character of the fusion rule has the value `a b` at `x`;
the Frobenius–Perron dimension is one of them, hence that of `x` is `1`, and `x` is invertible.
-/

namespace ModularData.IsCongruenceData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- **Equal twists on a Galois cycle of length three in rank four.**  Congruence data on four
self-dual labels `1`, `x`, `y`, `z`, none of which but the unit is invertible, with the
`S`-matrix of a Galois permutation `1 ↦ x ↦ y ↦ 1` that fixes `z`, do not have trivial twists at
`x` and `y`. -/
theorem false_of_card_eq_four_of_three_cycle_of_theta_eq_one
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 4)
    (hninv : ∀ x, x ≠ one → ∃ z, z ≠ one ∧ N x (dual x) z ≠ 0) (hsd : ∀ v, dual v = v)
    {x y z : I} (hx : x ≠ one) (hy : y ≠ one) (hz : z ≠ one) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hxx : S x x = a * d y) (hxy' : S x y = b) (hxz' : S x z = a * b * d z)
    (hyz' : S y z = a * d z) (hθx : θ x = 1) (hθy : θ y = 1) : False := by
  have hsum : ∀ f : I → ℂ, ∑ v, f v = f one + f x + f y + f z := fun f =>
    sum_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz f
  have hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = z :=
    eq_or_eq_of_card_eq_four hcard hx hy hz hxy.symm hxz.symm hyz
  have hγ := h.gamma_ne_zero
  have hD := h.D_ne_zero
  have hθz := h.pre.hθ0 z
  have hdz := h.pre.hd z
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb2 : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hb0 : b ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hox : S one x = d x := by rw [h.pre.hsymm, h.pre.hone]
  have hoy : S one y = d y := by rw [h.pre.hsymm, h.pre.hone]
  have hoz : S one z = d z := by rw [h.pre.hsymm, h.pre.hone]
  have hyx : S y x = b := by rw [h.pre.hsymm, hxy']
  have hzx : S z x = a * b * d z := by rw [h.pre.hsymm, hxz']
  have hzy : S z y = a * d z := by rw [h.pre.hsymm, hyz']
  -- the modular relation against orthogonality, for two labels with trivial twist
  have key : ∀ u v, u ≠ v → θ u = 1 → θ v = 1 →
      ((θ z)⁻¹ - 1) * γ ^ 3 * (S u z * S z v) = D * S u v := by
    intro u v huv hu hv
    have k := h.sum_s_mul_inv_t_mul_s u v
    have o := h.sum_S_mul_S u v
    rw [hsd, if_neg huv, hsum] at o
    rw [hsum, h.pre.hθ1, hθx, hθy, hu, hv] at k
    have k' : γ ^ 3 * (S u one * S one v + S u x * S x v + S u y * S y v)
        + γ ^ 3 * (θ z)⁻¹ * (S u z * S z v) = D * S u v := by
      have e : D * S u v = D ^ 2 * γ ^ 2 * (1 / γ * (1 / γ) * (S u v / D)) := by field_simp
      rw [e, ← k]
      field_simp
    linear_combination k' - γ ^ 3 * o
  have e1 := key x y hxy hθx hθy
  have e2 := key one x hx.symm h.pre.hθ1 hθx
  have e3 := key one y hy.symm h.pre.hθ1 hθy
  rw [hxz', hzy, hxy'] at e1
  rw [hoz, hzx, hox] at e2
  rw [hoz, hzy, hoy] at e3
  have hΛ : ((θ z)⁻¹ - 1) * γ ^ 3 * d z ^ 2 = D := by
    linear_combination b * e1 - ((θ z)⁻¹ - 1) * γ ^ 3 * d z ^ 2 * (a * a) * hb2
      - ((θ z)⁻¹ - 1) * γ ^ 3 * d z ^ 2 * ha2 + D * hb2
  have hdx : d x = a * b := by
    apply mul_left_cancel₀ hD
    linear_combination (-1) * e2 + a * b * hΛ
  have hdy : d y = a := by
    apply mul_left_cancel₀ hD
    linear_combination (-1) * e3 + a * hΛ
  -- every character takes the value `a * b` at `x`
  obtain ⟨j, hj, -⟩ := h.exists_fp_label h.one_le_fpdim h.fpdim_mul
  have hχ : S j x / d j = a * b := by
    rcases hmem j with e | e | e | e <;> rw [e]
    · rw [hox, h.pre.hd1, div_one, hdx]
    · rw [hxx, hdy, hdx, div_eq_iff (mul_ne_zero ha0 hb0)]
      linear_combination (-(a * a)) * hb2
    · rw [hyx, hdy, div_eq_iff ha0]
      linear_combination (-b) * ha2
    · rw [hzx, mul_div_assoc, div_self hdz, mul_one]
  have hgt : 1 < h.fpdim x := by
    refine lt_of_le_of_ne (h.one_le_fpdim x) fun e => ?_
    obtain ⟨w, hw, hN⟩ := hninv x hx
    exact hN ((h.isInvertibleLabel_iff_fpdim_eq_one x).mpr e.symm w hw)
  have h1 := hj x
  rw [hχ] at h1
  have h2 : h.fpdim x = 1 ∨ h.fpdim x = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num at h1
    · exact Or.inl (by exact_mod_cast h1.symm)
    · exact Or.inr (by exact_mod_cast h1.symm)
    · exact Or.inr (by exact_mod_cast h1.symm)
    · exact Or.inl (by exact_mod_cast h1.symm)
  rcases h2 with h2 | h2 <;> linarith

end ModularData.IsCongruenceData
