import Canon.Lemmas.QuantumSl2.WeaklyIntegralValues
import Canon.Lemmas.RootSystem.SinWeylProduct
import Canon.Lemmas.Tilting.LowRank.Rank

/-!
# Weyl's product of sines in the types `A₁` to `A₄` and `D₄`

The quantum dimension of the simple object of a weight `x` of the Weyl alcove at `ℓ` is Weyl's
quotient `CartanDatum.sinWeylDim C ℓ x`, the quotient of `CartanDatum.sinWeylProduct C ℓ (x + ρ)`
by `CartanDatum.sinWeylProduct C ℓ ρ`.  This file evaluates these products of sines in the cases
of the classification of the modular categories of rank at most `5`.

* `CartanDatum.sinWeylProduct_eq_of_perm`: the product of sines at `y` depends only on the
  numbers `min (β, y) (ℓ - (β, y))`, `β` a positive root, up to order.
* `CartanDatum.sinWeylProduct_typeA_add_two`, `CartanDatum.sinWeylProduct_typeD4_seven`: in the
  types `A₁` to `A₄` and `D₄` at the level `1`, the products at `x + ρ` and at `ρ` are equal for
  every weight `x` of the alcove: all quantum dimensions are `1`.
* `CartanDatum.sinWeylProduct_typeA_one`, `CartanDatum.sinWeylDim_typeA_one`: in type `A₁` the
  product is `sin (π y / ℓ)` and the quantum dimension of `x` is
  `sin (π (x + 1) / ℓ) / sin (π / ℓ)`; `CartanDatum.sinWeylDim_typeA_one_eq_one_iff`: the
  quantum dimension of a weight `x` of the alcove is `1` exactly for `x = 0` and `x = ℓ - 2`;
  `CartanDatum.finsum_mem_alcove_typeA_one_sq`: the squares of the quantum dimensions add up to
  `ℓ / (2 sin² (π / ℓ))`.
* `CartanDatum.sinWeylProduct_typeA_two_seven_lt`: in type `A₂` at `ℓ = 7` the quantum dimension
  of the weight `3ϖ₁` is greater than `1`.
-/

namespace QuantumGroup

namespace CartanDatum

open Real

section General

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The product of sines of a Cartan datum whose positive roots are the members of the list `P`
without repetition is the product over the list. -/
theorem sinWeylProduct_eq_list_prod {P : List (I → ℤ)} (hP : C.positiveRoots = ↑P.toFinset)
    (hnd : P.Nodup) (ℓ : ℕ) (y : I → ℤ) :
    C.sinWeylProduct ℓ y = (P.map fun β => sin (π * C.form β y / ℓ)).prod := by
  rw [sinWeylProduct, hP, finprod_mem_coe_finset, List.prod_toFinset _ hnd]

/-- The sine of `π m / ℓ` is the sine of `π (ℓ - m) / ℓ`, so it depends only on the smaller of
`m` and `ℓ - m`. -/
theorem sin_pi_mul_min_div {ℓ : ℕ} (hℓ : ℓ ≠ 0) (m : ℤ) :
    sin (π * (min m (ℓ - m) : ℤ) / ℓ) = sin (π * m / ℓ) := by
  rcases min_choice m (ℓ - m) with h | h
  · rw [h]
  · rw [h]
    have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
    have : π * ((ℓ - m : ℤ) : ℝ) / ℓ = π - π * m / ℓ := by
      push_cast
      field_simp
    rw [this, sin_pi_sub]

/-- The product of sines at `y` depends only on the list of the numbers
`min (β, y) (ℓ - (β, y))`, for `β` a positive root, up to order. -/
theorem sinWeylProduct_eq_of_perm {P : List (I → ℤ)} (hP : C.positiveRoots = ↑P.toFinset)
    (hnd : P.Nodup) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {y z : I → ℤ}
    (h : (P.map fun β => min (C.form β y) (ℓ - C.form β y)).Perm
      (P.map fun β => min (C.form β z) (ℓ - C.form β z))) :
    C.sinWeylProduct ℓ y = C.sinWeylProduct ℓ z := by
  have key : ∀ x : I → ℤ, C.sinWeylProduct ℓ x =
      ((P.map fun β => min (C.form β x) (ℓ - C.form β x)).map
        fun m : ℤ => sin (π * m / ℓ)).prod := by
    intro x
    rw [sinWeylProduct_eq_list_prod hP hnd, List.map_map]
    congr 1
    exact List.map_congr_left fun β _ => (sin_pi_mul_min_div hℓ _).symm
  rw [key y, key z]
  exact (h.map _).prod_eq

end General

/-! ### The positive roots -/

/-- The twelve roots of type `A₃`. -/
theorem mem_roots_typeA3 (β : Fin 3 → ℤ) :
    β ∈ (typeA 3).roots ↔ β ∈ [![1, 1, 1], ![1, 1, 0], ![0, 1, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 0, 1], ![0, 0, -1], ![0, -1, 0], ![-1, 0, 0], ![0, -1, -1], ![-1, -1, 0],
      ![-1, -1, -1]] := by
  rw [mem_roots_iff_of_words (typeA 3)
    [([2, 1], 0), ([1], 0), ([2], 1), ([], 0), ([], 1), ([], 2), ([2], 2), ([1], 1), ([0], 0),
      ([2, 1], 1), ([1, 0], 0), ([2, 1, 0], 0)] (by decide) (by decide)]
  have : List.map (typeA 3).rootOfWord
      [([2, 1], 0), ([1], 0), ([2], 1), ([], 0), ([], 1), ([], 2), ([2], 2), ([1], 1), ([0], 0),
        ([2, 1], 1), ([1, 0], 0), ([2, 1, 0], 0)]
      = [![1, 1, 1], ![1, 1, 0], ![0, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, -1],
        ![0, -1, 0], ![-1, 0, 0], ![0, -1, -1], ![-1, -1, 0], ![-1, -1, -1]] := by
    decide
  rw [this]

/-- The twenty roots of type `A₄`. -/
theorem mem_roots_typeA4 (β : Fin 4 → ℤ) :
    β ∈ (typeA 4).roots ↔ β ∈ [![1, 1, 1, 1], ![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 0, 0],
      ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
      ![0, 0, 0, -1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, -1],
      ![0, -1, -1, 0], ![-1, -1, 0, 0], ![0, -1, -1, -1], ![-1, -1, -1, 0],
      ![-1, -1, -1, -1]] := by
  rw [mem_roots_iff_of_words (typeA 4)
    [([3, 2, 1], 0), ([2, 1], 0), ([3, 2], 1), ([1], 0), ([2], 1), ([3], 2), ([], 0), ([], 1),
      ([], 2), ([], 3), ([3], 3), ([2], 2), ([1], 1), ([0], 0), ([3, 2], 2), ([2, 1], 1),
      ([1, 0], 0), ([3, 2, 1], 1), ([2, 1, 0], 0), ([3, 2, 1, 0], 0)] (by decide) (by decide)]
  have : List.map (typeA 4).rootOfWord
      [([3, 2, 1], 0), ([2, 1], 0), ([3, 2], 1), ([1], 0), ([2], 1), ([3], 2), ([], 0), ([], 1),
        ([], 2), ([], 3), ([3], 3), ([2], 2), ([1], 1), ([0], 0), ([3, 2], 2), ([2, 1], 1),
        ([1, 0], 0), ([3, 2, 1], 1), ([2, 1, 0], 0), ([3, 2, 1, 0], 0)]
      = [![1, 1, 1, 1], ![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0],
        ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
        ![0, 0, 0, -1], ![0, 0, -1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, -1, -1],
        ![0, -1, -1, 0], ![-1, -1, 0, 0], ![0, -1, -1, -1], ![-1, -1, -1, 0],
        ![-1, -1, -1, -1]] := by
    decide
  rw [this]

/-- The positive root of type `A₁`, as a list. -/
theorem positiveRoots_typeA1_eq_toFinset :
    (typeA 1).positiveRoots = ↑([![1]] : List (Fin 1 → ℤ)).toFinset := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeA1]
  exact congrArg (fun l : List (Fin 1 → ℤ) => (↑l.toFinset : Set (Fin 1 → ℤ))) (by decide)

/-- The three positive roots of type `A₂`, as a list. -/
theorem positiveRoots_typeA2_eq_toFinset :
    (typeA 2).positiveRoots = ↑([![1, 1], ![0, 1], ![1, 0]] : List (Fin 2 → ℤ)).toFinset := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeA2]
  exact congrArg (fun l : List (Fin 2 → ℤ) => (↑l.toFinset : Set (Fin 2 → ℤ))) (by decide)

/-- The six positive roots of type `A₃`, as a list. -/
theorem positiveRoots_typeA3_eq_toFinset :
    (typeA 3).positiveRoots = ↑([![1, 1, 1], ![1, 1, 0], ![0, 1, 1], ![1, 0, 0], ![0, 1, 0],
      ![0, 0, 1]] : List (Fin 3 → ℤ)).toFinset := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeA3]
  exact congrArg (fun l : List (Fin 3 → ℤ) => (↑l.toFinset : Set (Fin 3 → ℤ))) (by decide)

/-- The ten positive roots of type `A₄`, as a list. -/
theorem positiveRoots_typeA4_eq_toFinset :
    (typeA 4).positiveRoots = ↑([![1, 1, 1, 1], ![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 1, 0, 0],
      ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
      ![0, 0, 0, 1]] : List (Fin 4 → ℤ)).toFinset := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeA4]
  exact congrArg (fun l : List (Fin 4 → ℤ) => (↑l.toFinset : Set (Fin 4 → ℤ))) (by decide)

/-- The twelve positive roots of type `D₄`, as a list. -/
theorem positiveRoots_typeD4_eq_toFinset :
    typeD4.positiveRoots = ↑([![1, 2, 1, 1], ![1, 1, 1, 1], ![1, 1, 1, 0], ![1, 1, 0, 1],
      ![0, 1, 1, 1], ![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1]] : List (Fin 4 → ℤ)).toFinset := by
  rw [positiveRoots_eq_of_forall_mem mem_roots_typeD4]
  exact congrArg (fun l : List (Fin 4 → ℤ) => (↑l.toFinset : Set (Fin 4 → ℤ))) (by decide)

/-! ### The level one -/

/-- **The quantum dimensions of type `A_n` at the level `1`, for `n ≤ 4`.**  For every weight
`x` of the Weyl alcove of type `A_n` at `ℓ = n + 2`, the product of sines at `x + ρ` is the
product at `ρ`. -/
theorem sinWeylProduct_typeA_add_two {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) {x : Fin n → ℤ}
    (hx : x ∈ (typeA n).alcove (n + 2)) :
    (typeA n).sinWeylProduct (n + 2) (x + (typeA n).rho) =
      (typeA n).sinWeylProduct (n + 2) (typeA n).rho := by
  rw [alcove_typeA_add_two h1] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · rw [zero_add]
  · interval_cases n
    · exact sinWeylProduct_eq_of_perm positiveRoots_typeA1_eq_toFinset (by decide) (by norm_num)
        (by revert i; decide)
    · exact sinWeylProduct_eq_of_perm positiveRoots_typeA2_eq_toFinset (by decide) (by norm_num)
        (by revert i; decide)
    · exact sinWeylProduct_eq_of_perm positiveRoots_typeA3_eq_toFinset (by decide) (by norm_num)
        (by revert i; decide)
    · exact sinWeylProduct_eq_of_perm positiveRoots_typeA4_eq_toFinset (by decide) (by norm_num)
        (by revert i; decide)

/-- **The quantum dimensions of type `D₄` at the level `1`.**  For every weight `x` of the Weyl
alcove of type `D₄` at `ℓ = 7`, the product of sines at `x + ρ` is the product at `ρ`. -/
theorem sinWeylProduct_typeD4_seven {x : Fin 4 → ℤ} (hx : x ∈ typeD4.alcove 7) :
    typeD4.sinWeylProduct 7 (x + typeD4.rho) = typeD4.sinWeylProduct 7 typeD4.rho := by
  rw [alcove_typeD4_seven] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [zero_add]
  all_goals
    exact sinWeylProduct_eq_of_perm positiveRoots_typeD4_eq_toFinset (by decide) (by norm_num)
      (by decide)

/-! ### Type `A₁` -/

/-- For integers `a` and `b` strictly between `0` and `ℓ`, the sines of `π a / ℓ` and of
`π b / ℓ` are equal exactly when `a = b` or `a + b = ℓ`. -/
theorem sin_pi_mul_div_eq_iff {ℓ : ℕ} {a b : ℤ} (ha : 0 < a) (haℓ : a < ℓ) (hb : 0 < b)
    (hbℓ : b < ℓ) : sin (π * a / ℓ) = sin (π * b / ℓ) ↔ a = b ∨ a + b = ℓ := by
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at haℓ
    omega
  have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hℓ)
  constructor
  · intro h
    rw [← sin_pi_mul_min_div hℓ a, ← sin_pi_mul_min_div hℓ b] at h
    have key : ∀ m : ℤ, 0 < m → m < ℓ →
        π * (min m (ℓ - m) : ℤ) / ℓ ∈ Set.Icc (-(π / 2)) (π / 2) := by
      intro m hm hmℓ
      have h0 : (0 : ℝ) ≤ (min m (ℓ - m) : ℤ) := by
        have : 0 ≤ min m (ℓ - m) := by omega
        exact_mod_cast this
      have h1 : 2 * ((min m (ℓ - m) : ℤ) : ℝ) ≤ ℓ := by
        have : 2 * min m (ℓ - m) ≤ (ℓ : ℤ) := by omega
        exact_mod_cast this
      constructor
      · have : 0 ≤ π * (min m (ℓ - m) : ℤ) / ℓ := by positivity
        linarith [pi_pos]
      · rw [div_le_div_iff₀ hℓ' two_pos]
        nlinarith [pi_pos]
    have h' := injOn_sin (key a ha haℓ) (key b hb hbℓ) h
    have h2 : ((min a (ℓ - a) : ℤ) : ℝ) = (min b (ℓ - b) : ℤ) := by
      field_simp at h'
      exact h'
    have h3 : min a (ℓ - a) = min b (ℓ - b) := by exact_mod_cast h2
    omega
  · rintro (rfl | h)
    · rfl
    · rw [← sin_pi_mul_min_div hℓ a, ← sin_pi_mul_min_div hℓ b]
      have : min a (ℓ - a) = min b (ℓ - b) := by omega
      rw [this]

/-- In type `A₁` the product of sines at a weight `y` is `sin (π y / ℓ)`. -/
theorem sinWeylProduct_typeA_one (ℓ : ℕ) (y : Fin 1 → ℤ) :
    (typeA 1).sinWeylProduct ℓ y = sin (π * y 0 / ℓ) := by
  rw [sinWeylProduct_eq_list_prod positiveRoots_typeA1_eq_toFinset (by decide)]
  simp [form, typeA, ofSymm]

/-- In type `A₁`, Weyl's quotient at a weight `x` is `sin (π (x + 1) / ℓ) / sin (π / ℓ)`. -/
theorem sinWeylDim_typeA_one (ℓ : ℕ) (x : Fin 1 → ℤ) :
    (typeA 1).sinWeylDim ℓ x = sin (π * (x 0 + 1 : ℤ) / ℓ) / sin (π * (1 : ℤ) / ℓ) := by
  rw [sinWeylDim, sinWeylProduct_typeA_one, sinWeylProduct_typeA_one]
  rfl

/-- **The invertible weights of type `A₁`.**  For a weight `x` of the Weyl alcove of type `A₁`
at `ℓ`, Weyl's quotient at `x` is `1` exactly when `x = 0` or `x = ℓ - 2`. -/
theorem sinWeylDim_typeA_one_eq_one_iff {ℓ : ℕ} {x : Fin 1 → ℤ} (hx : x ∈ (typeA 1).alcove ℓ) :
    (typeA 1).sinWeylDim ℓ x = 1 ↔ x 0 = 0 ∨ x 0 + 2 = ℓ := by
  rw [mem_alcove_typeA le_rfl] at hx
  obtain ⟨h0, h1⟩ := hx
  have h0' := h0 0
  rw [Fin.sum_univ_one] at h1
  push_cast at h1
  have hpos : 0 < sin (π * ((1 : ℤ) : ℝ) / ℓ) := by
    have h := QuantumSl2.sin_pi_div_pos ℓ (by omega)
    rwa [Int.cast_one, mul_one]
  rw [sinWeylDim_typeA_one, div_eq_one_iff_eq hpos.ne',
    sin_pi_mul_div_eq_iff (by omega) (by omega) one_pos (by omega)]
  constructor <;> rintro (h | h) <;> omega

/-- **The squares of the quantum dimensions of type `A₁`.**  For `ℓ ≥ 2`, the squares of Weyl's
quotients at the weights of the Weyl alcove of type `A₁` at `ℓ` add up to
`ℓ / (2 sin² (π / ℓ))`. -/
theorem finsum_mem_alcove_typeA_one_sq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∑ᶠ x ∈ (typeA 1).alcove ℓ, (typeA 1).sinWeylDim ℓ x ^ 2 = ℓ / (2 * sin (π / ℓ) ^ 2) := by
  have hinj : Function.Injective fun (m : ℕ) (_ : Fin 1) => (m : ℤ) := fun a b hab =>
    Int.natCast_inj.1 (congrFun hab 0)
  rw [alcove_typeA_one, finsum_mem_image hinj.injOn, finsum_mem_coe_finset,
    ← QuantumSl2.sum_sin_div_sin_sq ℓ hℓ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sinWeylDim_typeA_one]
  push_cast
  congr 3 <;> ring

/-- The squares of the quantum dimensions of type `A₁` at `ℓ = 4` or `ℓ = 6` add up to an
integer. -/
theorem exists_int_finsum_mem_alcove_typeA_one_sq {ℓ : ℕ} (hℓ : ℓ = 4 ∨ ℓ = 6) :
    ∃ n : ℤ, ∑ᶠ x ∈ (typeA 1).alcove ℓ, (typeA 1).sinWeylDim ℓ x ^ 2 = n := by
  have h2 : 2 ≤ ℓ := by omega
  rw [finsum_mem_alcove_typeA_one_sq h2]
  refine (QuantumSl2.exists_int_eq_div_sin_sq_iff ℓ h2).2 ?_
  rcases hℓ with rfl | rfl <;> simp

/-! ### Type `A₂` at `ℓ = 7` -/

/-- In type `A₂` at `ℓ = 7`, the product of sines at `3ϖ₁ + ρ` is greater than the product at
`ρ`: the quantum dimension of the weight `3ϖ₁` is greater than `1`. -/
theorem sinWeylProduct_typeA_two_seven_lt :
    (typeA 2).sinWeylProduct 7 (typeA 2).rho <
      (typeA 2).sinWeylProduct 7 (![3, 0] + (typeA 2).rho) := by
  have h7 : (7 : ℕ) ≠ 0 := by norm_num
  rw [sinWeylProduct_eq_list_prod positiveRoots_typeA2_eq_toFinset (by decide),
    sinWeylProduct_eq_list_prod positiveRoots_typeA2_eq_toFinset (by decide)]
  have e1 : ([![1, 1], ![0, 1], ![1, 0]] : List (Fin 2 → ℤ)).map
      (fun β => (typeA 2).form β (typeA 2).rho) = [2, 1, 1] := by decide
  have e2 : ([![1, 1], ![0, 1], ![1, 0]] : List (Fin 2 → ℤ)).map
      (fun β => (typeA 2).form β (![3, 0] + (typeA 2).rho)) = [5, 1, 4] := by decide
  have key : ∀ y : Fin 2 → ℤ, (([![1, 1], ![0, 1], ![1, 0]] : List (Fin 2 → ℤ)).map
      fun β => sin (π * (typeA 2).form β y / ((7 : ℕ) : ℝ))) =
      ((([![1, 1], ![0, 1], ![1, 0]] : List (Fin 2 → ℤ)).map
        fun β => (typeA 2).form β y).map fun m : ℤ => sin (π * m / ((7 : ℕ) : ℝ))) := by
    intro y
    rw [List.map_map]
    rfl
  rw [key, key, e1, e2]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have s5 : sin (π * ((5 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) = sin (π * ((2 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) :=
    (sin_pi_mul_div_eq_iff (ℓ := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (Or.inr (by norm_num))
  have s4 : sin (π * ((4 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) = sin (π * ((3 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) :=
    (sin_pi_mul_div_eq_iff (ℓ := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).2 (Or.inr (by norm_num))
  rw [s5, s4]
  have hpos : ∀ m : ℤ, 0 < m → m < 7 → 0 < sin (π * (m : ℝ) / ((7 : ℕ) : ℝ)) := by
    intro m h0 h7
    have h0' : (0 : ℝ) < m := by exact_mod_cast h0
    have h7' : (m : ℝ) < 7 := by exact_mod_cast h7
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [Nat.cast_ofNat, div_lt_iff₀ (by norm_num)]
    nlinarith [pi_pos]
  have h13 : sin (π * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) < sin (π * ((3 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) := by
    refine sin_lt_sin_of_lt_of_le_pi_div_two ?_ ?_ ?_
    · have : 0 ≤ π * ((1 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) := by positivity
      linarith [pi_pos]
    · push_cast
      linarith [pi_pos]
    · push_cast
      linarith [pi_pos]
  have p2 := hpos 2 (by norm_num) (by norm_num)
  have p1 := hpos 1 (by norm_num) (by norm_num)
  nlinarith [mul_pos p2 p1]

end CartanDatum

end QuantumGroup
