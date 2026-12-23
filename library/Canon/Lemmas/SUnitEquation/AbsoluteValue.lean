import Canon.Lemmas.SUnitEquation.Basic

/-!
# The normalised absolute values of a number field: rules of calculation

The absolute values `SUnitEquation.abv v` at the places `v` that are infinite or lie in a finite
set `S` of finite places are multiplicative; a sum of `n` terms is bounded by `n ^ v.mult` times
the largest term, where `v.mult` is the multiplicity of an infinite place and `0` for a finite
place; and the product formula bounds the product of the absolute values of a non-zero
`S`-integer from below by `1`.

* `SUnitEquation.abv_mul`, `abv_prod`, `abv_neg`, `abv_pos`: multiplicativity.
* `SUnitEquation.Place.mult`, `SUnitEquation.sum_mult`: the exponents of the places; their sum
  is the degree of the field.
* `SUnitEquation.abv_sum_le`: the triangle inequality in the form `|∑ x_j|_v ≤ n ^ m_v * B`.
* `SUnitEquation.abv_det_le`: a determinant whose entries are bounded by `a i * b j`.
* `SUnitEquation.one_le_prod_abv`: the product formula for a non-zero `S`-integer.
* `SUnitEquation.IsSInteger.det`: a determinant of `S`-integers is an `S`-integer.
-/

open NumberField

namespace SUnitEquation

variable {K : Type*} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

/-! ### Multiplicativity -/

/-- The normalised absolute value of `0` at a place `v` is `0`. -/
@[simp]
theorem abv_zero (v : Place K S) : abv v (0 : K) = 0 := by
  rcases v with w | w
  · simp [abv, InfinitePlace.mult_ne_zero]
  · simp [abv]

/-- The normalised absolute value of `1` at a place `v` is `1`. -/
@[simp]
theorem abv_one (v : Place K S) : abv v (1 : K) = 1 := by
  rcases v with w | w <;> simp [abv]

/-- The normalised absolute value at a place `v` is multiplicative: it sends `x * y` to the product
of the values at `x` and at `y`. -/
theorem abv_mul (v : Place K S) (x y : K) : abv v (x * y) = abv v x * abv v y := by
  rcases v with w | w
  · simp [abv, mul_pow]
  · simp [abv]

/-- The normalised absolute value at a place `v` is nonnegative. -/
theorem abv_nonneg (v : Place K S) (x : K) : 0 ≤ abv v x := by
  rcases v with w | w
  · exact pow_nonneg (apply_nonneg w x) _
  · exact apply_nonneg (w : FinitePlace K) x

/-- The normalised absolute value of a non-zero element at a place `v` is positive. -/
theorem abv_pos {v : Place K S} {x : K} (hx : x ≠ 0) : 0 < abv v x := by
  rcases v with w | w
  · exact pow_pos (InfinitePlace.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

/-- The normalised absolute value at a place `v` takes the same value at `-x` and at `x`. -/
@[simp]
theorem abv_neg (v : Place K S) (x : K) : abv v (-x) = abv v x := by
  rcases v with w | w
  · exact congrArg (· ^ w.mult) (w.1.map_neg x)
  · exact (w : FinitePlace K).1.map_neg x

/-- The normalised absolute value at a place `v` of a finite product is the product of the
normalised absolute values of the factors. -/
theorem abv_prod {β : Type*} (v : Place K S) (s : Finset β) (x : β → K) :
    abv v (∏ j ∈ s, x j) = ∏ j ∈ s, abv v (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, abv_mul, ih]

/-! ### The triangle inequality -/

/-- The exponent of a place in the triangle inequality for the normalised absolute value: the
multiplicity of an infinite place, and `0` for a finite place. -/
noncomputable def Place.mult : Place K S → ℕ
  | Sum.inl w => w.mult
  | Sum.inr _ => 0

/-- The exponents of the places add up to the degree of the field. -/
theorem sum_mult : ∑ v : Place K S, v.mult = Module.finrank ℚ K := by
  rw [Fintype.sum_sum_type]
  simp [Place.mult, InfinitePlace.sum_mult_eq]

/-- **Triangle inequality** for the normalised absolute values: a sum of `n` terms of absolute
value at most `B` has absolute value at most `n ^ v.mult * B`. At a finite place this is the
ultrametric inequality. -/
theorem abv_sum_le {β : Type*} (v : Place K S) (s : Finset β) (x : β → K) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j ∈ s, abv v (x j) ≤ B) : abv v (∑ j ∈ s, x j) ≤ (s.card : ℝ) ^ v.mult * B := by
  classical
  rcases v with w | w
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using mul_nonneg (by positivity) hB
    obtain ⟨j₀, hj₀, hmax⟩ := s.exists_max_image (fun j => w (x j)) hs
    have h1 : w (∑ j ∈ s, x j) ≤ s.card * w (x j₀) :=
      calc w (∑ j ∈ s, x j) ≤ ∑ j ∈ s, w (x j) := w.1.sum_le s x
        _ ≤ ∑ _j ∈ s, w (x j₀) := Finset.sum_le_sum hmax
        _ = s.card * w (x j₀) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc abv (Sum.inl w) (∑ j ∈ s, x j) = w (∑ j ∈ s, x j) ^ w.mult := rfl
      _ ≤ (s.card * w (x j₀)) ^ w.mult := pow_le_pow_left₀ (apply_nonneg w _) h1 _
      _ = (s.card : ℝ) ^ w.mult * w (x j₀) ^ w.mult := mul_pow _ _ _
      _ ≤ (s.card : ℝ) ^ w.mult * B := mul_le_mul_of_nonneg_left (h j₀ hj₀) (by positivity)
  · have hna : IsNonarchimedean ((w : FinitePlace K) : K → ℝ) := fun a b =>
      FinitePlace.add_le (w : FinitePlace K) a b
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [abv, Place.mult] using hB
    obtain ⟨j₀, hj₀, hle⟩ := hna.finset_image_add_of_nonempty x hs
    calc abv (Sum.inr w) (∑ j ∈ s, x j) ≤ abv (Sum.inr w) (x j₀) := hle
      _ ≤ B := h j₀ hj₀
      _ = (s.card : ℝ) ^ Place.mult (Sum.inr w : Place K S) * B := by simp [Place.mult]

/-- The absolute value of a determinant whose entry `Z i j` is bounded by `a i * b j`: at most
`n! ^ v.mult * ((∏ i, a i) * ∏ j, b j)`, for a matrix of size `n`. -/
theorem abv_det_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Place K S) (Z : Matrix ι ι K)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (h : ∀ i j, abv v (Z i j) ≤ a i * b j) :
    abv v Z.det ≤ ((Fintype.card ι).factorial : ℝ) ^ v.mult * ((∏ i, a i) * ∏ j, b j) := by
  have hB : 0 ≤ (∏ i, a i) * ∏ j, b j :=
    mul_nonneg (Finset.prod_nonneg fun i _ => ha i) (Finset.prod_nonneg fun j _ => hb j)
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      abv v (Equiv.Perm.sign σ • ∏ i, Z (σ i) i) ≤ (∏ i, a i) * ∏ j, b j := by
    intro σ _
    have h1 : abv v (Equiv.Perm.sign σ • ∏ i, Z (σ i) i) = ∏ i, abv v (Z (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, abv_prod]
    rw [h1]
    calc ∏ i, abv v (Z (σ i) i) ≤ ∏ i, a (σ i) * b i :=
          Finset.prod_le_prod (fun i _ => abv_nonneg v _) fun i _ => h (σ i) i
      _ = (∏ i, a i) * ∏ j, b j := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ a]
  have hsum := abv_sum_le v Finset.univ (fun σ : Equiv.Perm ι => Equiv.Perm.sign σ • ∏ i, Z (σ i) i)
    hB hterm
  rwa [← Matrix.det_apply, Finset.card_univ, Fintype.card_perm] at hsum

/-! ### The product formula -/

/-- **Product formula** for a non-zero `S`-integer: the product of its absolute values at the
infinite places and the places in `S` is at least `1`. -/
theorem one_le_prod_abv {x : K} (hx : x ≠ 0) (hS : IsSInteger K S x) :
    1 ≤ ∏ v : Place K S, abv v x := by
  classical
  have hfin := FinitePlace.hasFiniteMulSupport hx
  set T : Finset (FinitePlace K) := hfin.toFinset ∪ S with hT
  have h1 : ∏ᶠ w : FinitePlace K, w x = ∏ w ∈ T, w x :=
    finprod_eq_prod_of_mulSupport_toFinset_subset _ hfin Finset.subset_union_left
  have h2 : ∏ w ∈ T, w x = (∏ w ∈ T \ S, w x) * ∏ w ∈ S, w x :=
    (Finset.prod_sdiff Finset.subset_union_right).symm
  have h3 : ∏ v : Place K S, abv v x =
      (∏ w : InfinitePlace K, w x ^ w.mult) * ∏ w ∈ S, w x := by
    rw [Fintype.prod_sum_type, ← Finset.prod_coe_sort S]
    rfl
  have h4 : ∏ w ∈ T \ S, w x ≤ 1 :=
    Finset.prod_le_one (fun w _ => apply_nonneg w x) fun w hw => hS w (Finset.mem_sdiff.1 hw).2
  have h5 : 0 < ∏ w ∈ T \ S, w x := Finset.prod_pos fun w _ => FinitePlace.pos_iff.2 hx
  have h6 : (∏ w ∈ T \ S, w x) * ∏ v : Place K S, abv v x = 1 := by
    rw [h3, ← prod_abs_eq_one hx, h1, h2]
    ring
  have h7 : 0 ≤ ∏ v : Place K S, abv v x := Finset.prod_nonneg fun v _ => abv_nonneg v x
  nlinarith

/-! ### Determinants of `S`-integers -/

/-- A determinant with `S`-integral entries is an `S`-integer. -/
theorem IsSInteger.det {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Matrix ι ι K}
    (h : ∀ i j, IsSInteger K S (Z i j)) : IsSInteger K S Z.det := by
  intro w hw
  have hdet := abv_det_le (S := {w}) (Sum.inr ⟨w, Finset.mem_singleton_self w⟩) Z
    (a := fun _ => 1) (b := fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
    fun i j => (h i j w hw).trans_eq (mul_one 1).symm
  simp only [Place.mult, pow_zero, Finset.prod_const_one, mul_one] at hdet
  exact hdet

end SUnitEquation
