import Canon.Lemmas.QuantumTorus.DilogRatio

/-!
# Finite quantum dilogarithm ratios as explicit products

The ratios `dilogRatio q x s` written out as the products of their factors: for `s ≥ 0` the
product of the `1 + q ^ (2 a + 1) x`, `a = 0, …, s - 1`, and for `s < 0` the inverse of the
product of the `1 + q ^ (-(2 a + 1)) x`, `a = 0, …, -s - 1`.
-/

namespace Skein

variable {K : Type*} [CommRing K]

section Ring

variable {D : Type*} [Ring D] [Algebra K D]

/-- Two factors `1 + c x` and `1 + c' x` commute. -/
theorem commute_one_add_smul (c c' : K) (x : D) : Commute (1 + c • x) (1 + c' • x) :=
  (Commute.one_left _).add_left
    ((Commute.one_right _).add_right (((Commute.refl x).smul_left c).smul_right c'))

/-- The product of the first `n` factors as the ordered product of the list of the factors
`1 + q ^ (2 a + 1) x`, `a = 0, …, n - 1`, with the powers taken in the group of units. -/
theorem dilogPoly_eq_prod_range_zpow (q : Kˣ) (x : D) (n : ℕ) :
    dilogPoly q x n =
      ((List.range n).map fun a : ℕ => 1 + ((q ^ (2 * (a : ℤ) + 1) : Kˣ) : K) • x).prod := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih =>
    rw [dilogPoly_succ, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    rfl

/-- The product of the `n` factors `1 + q ^ (2 a + 1) x`, `a = -n, …, -1`, as the ordered product
of the list of the factors `1 + q ^ (-(2 a + 1)) x`, `a = 0, …, n - 1`. -/
theorem dilogPoly_smul_eq_prod_range_zpow_neg (q : Kˣ) (x : D) (n : ℕ) :
    dilogPoly q (((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x) n =
      ((List.range n).map fun a : ℕ => 1 + ((q ^ (-(2 * (a : ℤ) + 1)) : Kˣ) : K) • x).prod := by
  induction n with
  | zero => simp [dilogPoly]
  | succ n ih =>
    have h1 := dilogPoly_add q (((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x) 1 n
    have e1 : dilogPoly q (((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x) 1 =
        1 + ((q ^ (-(2 * (n : ℤ) + 1)) : Kˣ) : K) • x := by
      rw [dilogPoly_one, smul_smul, ← Units.val_mul, ← zpow_one_add,
        show (1 : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ)) = -(2 * (n : ℤ) + 1) by push_cast; ring]
    have e2 : ((q ^ (2 * ((1 : ℕ) : ℤ)) : Kˣ) : K) •
          ((q ^ (2 * (-((n + 1 : ℕ) : ℤ))) : Kˣ) : K) • x =
        ((q ^ (2 * (-(n : ℤ))) : Kˣ) : K) • x := by
      rw [smul_smul, ← Units.val_mul, ← zpow_add,
        show 2 * ((1 : ℕ) : ℤ) + 2 * (-((n + 1 : ℕ) : ℤ)) = 2 * (-(n : ℤ)) by push_cast; ring]
    rw [e1, e2, ih, add_comm 1 n] at h1
    rw [h1, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]
    refine (Commute.list_prod_right _ _ fun y hy => ?_).eq
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    exact commute_one_add_smul _ _ x

end Ring

section DivisionRing

variable {D : Type*} [DivisionRing D] [Algebra K D]

/-- The finite dilogarithm ratio as an explicit product: the product of the factors
`1 + q ^ (2 a + 1) x`, `a = 0, …, s - 1`, for `s ≥ 0`, and the inverse of the product of the
factors `1 + q ^ (-(2 a + 1)) x`, `a = 0, …, -s - 1`, for `s < 0`. -/
theorem dilogRatio_eq_prod (q : Kˣ) (x : D) (s : ℤ) :
    dilogRatio q x s =
      if 0 ≤ s then
        ((List.range s.toNat).map fun a : ℕ => 1 + ((q ^ (2 * (a : ℤ) + 1) : Kˣ) : K) • x).prod
      else
        ((List.range (-s).toNat).map
          fun a : ℕ => 1 + ((q ^ (-(2 * (a : ℤ) + 1)) : Kˣ) : K) • x).prod⁻¹ := by
  unfold dilogRatio
  split_ifs with h
  · exact dilogPoly_eq_prod_range_zpow q x _
  · have hs : s = -(((-s).toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [← dilogPoly_smul_eq_prod_range_zpow_neg, ← hs]

end DivisionRing

end Skein
