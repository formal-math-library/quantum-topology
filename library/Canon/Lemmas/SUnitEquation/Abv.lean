import Canon.Lemmas.SUnitEquation.AbsoluteValue

/-!
# The absolute values at the places in `S`: further rules

More rules of calculation for `SUnitEquation.abv`, on top of
`Canon.Lemmas.SUnitEquation.AbsoluteValue`: inverses and integers; the product formula with the
places outside `S` apart; and the closure properties of `S`-integers and `S`-units.

* `SUnitEquation.abv_natCast_le`, `SUnitEquation.abv_intCast_le`: an integer `n` has absolute
  value at most `|n| ^ mult`, so at most `1` at a finite place.
* `SUnitEquation.prod_abv_mul_finprod`: the product formula, the places outside `S` apart.
* `SUnitEquation.prod_abv_eq_one`: the product over the places in `S` or infinite of the
  absolute values of an `S`-unit is `1`.
* `SUnitEquation.IsSInteger.add`, `SUnitEquation.IsSInteger.mul`, …: the `S`-integers form a
  ring; `SUnitEquation.IsSUnit.pow`.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-- The multiplicity of a place is at most `2`. -/
theorem Place.mult_le_two (v : Place K S) : v.mult ≤ 2 := by
  rcases v with w | w
  · change w.mult ≤ 2
    unfold InfinitePlace.mult
    split_ifs <;> norm_num
  · exact Nat.zero_le 2

/-! ### The multiplicative laws -/

/-- The absolute value of `x` at a place is zero exactly when `x` is zero. -/
@[simp]
theorem abv_eq_zero {v : Place K S} {x : K} : abv v x = 0 ↔ x = 0 := by
  rcases v with w | w
  · simp [abv, InfinitePlace.mult_ne_zero]
  · simp [abv]

/-- The absolute value of an inverse at a place is the inverse of the absolute value. -/
theorem abv_inv (v : Place K S) (x : K) : abv v x⁻¹ = (abv v x)⁻¹ := by
  rcases v with w | w <;> simp [abv, inv_pow]

/-! ### Integers and sums -/

/-- A natural number `n` has absolute value at most `n ^ mult` at a place of multiplicity `mult`. -/
theorem abv_natCast_le (v : Place K S) (n : ℕ) : abv v (n : K) ≤ (n : ℝ) ^ v.mult := by
  rcases v with w | w
  · simp [abv, Place.mult]
  · simpa [abv, Place.mult] using
      (IsNonarchimedean.apply_natCast_le_one (f := (w : FinitePlace K))
        (fun x y => FinitePlace.add_le _ x y) (n := n))

/-- An integer `n` has absolute value at most `|n| ^ mult` at a place of multiplicity `mult`. -/
theorem abv_intCast_le (v : Place K S) (n : ℤ) : abv v (n : K) ≤ (|n| : ℝ) ^ v.mult := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using abv_natCast_le v m
  · simpa using abv_natCast_le v m

/-! ### The product formula -/

/-- The product formula: the product of the absolute values at the places in `S` or infinite,
times the product of the absolute values at the finite places outside `S`, is `1`. -/
theorem prod_abv_mul_finprod {x : K} (hx : x ≠ 0) :
    (∏ v : Place K S, abv v x) * ∏ᶠ w : {w : FinitePlace K // w ∉ S}, (w : FinitePlace K) x
      = 1 := by
  classical
  have hfin := FinitePlace.hasFiniteMulSupport hx
  have hsplit : ∏ᶠ w : FinitePlace K, w x
      = (∏ w : S, (w : FinitePlace K) x)
        * ∏ᶠ w : {w : FinitePlace K // w ∉ S}, (w : FinitePlace K) x := by
    rw [← finprod_mem_univ, ← finprod_mem_inter_mul_sdiff' (S : Set (FinitePlace K))
      (hfin.subset Set.inter_subset_right), Set.univ_inter, finprod_mem_coe_finset,
      ← Finset.prod_coe_sort]
    congr 1
    rw [finprod_subtype_eq_finprod_cond (p := fun w => w ∉ S)
      (f := fun w : FinitePlace K => w x)]
    exact finprod_congr fun w => by simp
  have h := prod_abs_eq_one hx
  rw [hsplit, ← mul_assoc] at h
  rw [Fintype.prod_sum_type]
  exact h

/-- The absolute values of an `S`-unit at the places in `S` or infinite have product `1`. -/
theorem prod_abv_eq_one {x : K} (hx : IsSUnit K S x) : ∏ v : Place K S, abv v x = 1 := by
  have h := prod_abv_mul_finprod (S := S) hx.1
  rwa [finprod_eq_one_of_forall_eq_one fun w : {w : FinitePlace K // w ∉ S} => hx.2 w.1 w.2,
    mul_one] at h

/-! ### `S`-integers -/

/-- Zero is an `S`-integer. -/
theorem IsSInteger.zero : IsSInteger K S 0 := fun w _ => by simp

/-- One is an `S`-integer. -/
theorem IsSInteger.one : IsSInteger K S 1 := fun w _ => by simp

/-- The sum of two `S`-integers is an `S`-integer. -/
theorem IsSInteger.add {x y : K} (hx : IsSInteger K S x) (hy : IsSInteger K S y) :
    IsSInteger K S (x + y) := fun w hw =>
  (FinitePlace.add_le w x y).trans (max_le (hx w hw) (hy w hw))

/-- The product of two `S`-integers is an `S`-integer. -/
theorem IsSInteger.mul {x y : K} (hx : IsSInteger K S x) (hy : IsSInteger K S y) :
    IsSInteger K S (x * y) := fun w hw => by
  rw [map_mul]
  exact mul_le_one₀ (hx w hw) (apply_nonneg w y) (hy w hw)

/-- The negative of an `S`-integer is an `S`-integer. -/
theorem IsSInteger.neg {x : K} (hx : IsSInteger K S x) : IsSInteger K S (-x) := fun w hw => by
  rw [map_neg_eq_map]
  exact hx w hw

/-- A finite sum of `S`-integers is an `S`-integer. -/
theorem IsSInteger.sum {α : Type*} {s : Finset α} {f : α → K}
    (h : ∀ i ∈ s, IsSInteger K S (f i)) : IsSInteger K S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSInteger.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Every natural number is an `S`-integer. -/
theorem isSInteger_natCast (n : ℕ) : IsSInteger K S (n : K) := fun w _ =>
  IsNonarchimedean.apply_natCast_le_one (f := w) (fun x y => FinitePlace.add_le _ x y)

/-- Every integer is an `S`-integer. -/
theorem isSInteger_intCast (n : ℤ) : IsSInteger K S (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using isSInteger_natCast m
  · simpa using (isSInteger_natCast m).neg

/-! ### `S`-units -/

/-- A power of an `S`-unit with a natural exponent is an `S`-unit. -/
theorem IsSUnit.pow {x : K} (hx : IsSUnit K S x) (n : ℕ) : IsSUnit K S (x ^ n) :=
  ⟨pow_ne_zero n hx.1, fun w hw => by rw [map_pow, hx.2 w hw, one_pow]⟩

end SUnitEquation
