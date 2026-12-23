/-
Frobenius–Perron dimensions for the fusion rules of the Verlinde categories of quantum `sl₂`:
the positive solution of the fusion recursion, and the values of `ℓ` with an integral total.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.RootsOfUnity.Complex
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# Frobenius–Perron dimensions for the fusion rules of `C(sl₂, q, ℓ)`

The Frobenius–Perron dimensions of the simple objects `V_0, …, V_{ℓ-2}` of the category
`C(sl₂, q, ℓ)` satisfy the recursion `d_k d_1 = d_{k+1} + d_{k-1}` of the truncated
Clebsch–Gordan rule.  The first part of this file is the real analysis and the number theory
of that recursion, with no category in it; the second part applies it to a fusion category
with these fusion rules.

* `QuantumSl2.eq_sin_div_sin_of_recursion`: a positive solution `e 1, …, e (ℓ - 1)` of the
  recursion with `e 0 = 0`, `e 1 = 1`, `e ℓ = 0` is `e k = sin (k π / ℓ) / sin (π / ℓ)`.
* `QuantumSl2.sum_sin_div_sin_sq`: the squares of these numbers add up to
  `ℓ / (2 sin² (π / ℓ))`.
* `QuantumSl2.exists_int_eq_div_sin_sq_iff`: this total is an integer exactly for
  `ℓ = 2, 3, 4, 6`, by Niven's theorem.
* `QuantumSl2.FPdim_eq_sin_div_sin_of_pieri`, `QuantumSl2.FPdimCat_eq_of_pieri`: in a fusion
  category whose simple objects `W 0 ≅ 𝟙, …, W (ℓ - 2)` obey the truncated Clebsch–Gordan rule
  for the tensor product with an object `V`, the dimension of `W n` is
  `sin ((n + 1) π / ℓ) / sin (π / ℓ)` and the dimension of the category is
  `ℓ / (2 sin² (π / ℓ))`, an integer exactly for `ℓ = 2, 3, 4, 6`.
-/

universe w v u

namespace QuantumSl2

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Real

/-- The cosines of the multiples of `2 π / ℓ` add up to zero over a full period, `ℓ ≥ 2`. -/
theorem sum_cos_two_pi_mul_div (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∑ k ∈ Finset.range ℓ, cos (2 * π * k / ℓ) = 0 := by
  have h0 : ℓ ≠ 0 := by omega
  have h := (Complex.isPrimitiveRoot_exp ℓ h0).geom_sum_eq_zero (by omega)
  have h2 := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul]
  have h3 : (k : ℂ) * (2 * π * Complex.I / ℓ) = ((2 * π * k / ℓ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h3, Complex.exp_ofReal_mul_I_re]

/-- The squares of the sines of the multiples of `π / ℓ` add up to `ℓ / 2` over a full period,
`ℓ ≥ 2`. -/
theorem sum_sin_sq_mul_pi_div (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∑ k ∈ Finset.range ℓ, sin (k * π / ℓ) ^ 2 = ℓ / 2 := by
  have h1 : ∀ k : ℕ, sin (k * π / ℓ) ^ 2 = 1 / 2 - cos (2 * π * k / ℓ) / 2 := fun k => by
    have h : 2 * π * k / ℓ = 2 * (k * π / ℓ) := by ring
    rw [h, sin_sq_eq_half_sub]
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div _ _ (2 : ℝ), ← Finset.sum_div _ _ (2 : ℝ),
    sum_cos_two_pi_mul_div ℓ hℓ]
  simp

/-- The sine of `k π / ℓ` is positive for `1 ≤ k < ℓ`. -/
theorem sin_nat_mul_pi_div_pos (ℓ k : ℕ) (hk : 1 ≤ k) (hkℓ : k < ℓ) : 0 < sin (k * π / ℓ) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) < ℓ := by exact_mod_cast hkℓ
  have h3 : (0 : ℝ) < ℓ := by linarith
  apply sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ h3]
    nlinarith [pi_pos]

/-- The sine of `π / ℓ` is positive for `ℓ ≥ 2`. -/
theorem sin_pi_div_pos (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : 0 < sin (π / ℓ) := by
  have := sin_nat_mul_pi_div_pos ℓ 1 le_rfl (by omega)
  simpa using this

/-- The squares of the numbers `sin (k π / ℓ) / sin (π / ℓ)`, `1 ≤ k ≤ ℓ - 1`, add up to
`ℓ / (2 sin² (π / ℓ))`. -/
theorem sum_sin_div_sin_sq (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∑ k ∈ Finset.range (ℓ - 1), (sin ((k + 1 : ℕ) * π / ℓ) / sin (π / ℓ)) ^ 2 =
      ℓ / (2 * sin (π / ℓ) ^ 2) := by
  have hpos := sin_pi_div_pos ℓ hℓ
  have h1 := sum_sin_sq_mul_pi_div ℓ hℓ
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  rw [Finset.sum_range_succ'] at h1
  simp only [Nat.cast_zero, zero_mul, zero_div, sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h1
  simp only [div_pow, Nat.add_sub_cancel]
  rw [← Finset.sum_div, h1]
  field_simp

/-- The number `ℓ / (2 sin² (π / ℓ))` is an integer exactly for `ℓ = 2, 3, 4, 6`. -/
theorem exists_int_eq_div_sin_sq_iff (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (∃ n : ℤ, (ℓ : ℝ) / (2 * sin (π / ℓ) ^ 2) = n) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ) := by
  have hpos := sin_pi_div_pos ℓ hℓ
  have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  constructor
  · rintro ⟨n, hn⟩
    have hn0 : (n : ℝ) ≠ 0 := by
      rw [← hn]
      positivity
    have hs : sin (π / ℓ) ^ 2 = ℓ / (2 * n) := by
      field_simp at hn ⊢
      linarith
    have hc : cos (2 * π / ℓ) = 1 - ℓ / n := by
      have h3 : 2 * π / ℓ = 2 * (π / ℓ) := by ring
      rw [h3, cos_two_mul, cos_sq', hs]
      field_simp
      ring
    have hmem := niven_angle_eq (θ := 2 * π / ℓ) ⟨2 / ℓ, by push_cast; ring⟩
      ⟨1 - ℓ / n, by rw [hc]; push_cast; ring⟩
      ⟨by positivity, by rw [div_le_iff₀ hℓ0]; nlinarith [pi_pos]⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    have hpi := pi_pos
    have key : ∀ c : ℝ, 2 * π / ℓ = π * c → (ℓ : ℝ) * c = 2 := fun c hc' => by
      rw [div_eq_iff hℓ0.ne'] at hc'
      have : π * (2 - ℓ * c) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpi.ne'
      · linarith
    rcases hmem with h | h | h | h | h
    · exfalso
      have : 0 < 2 * π / ℓ := by positivity
      linarith
    · have h3 := key (1 / 3) (by rw [h]; ring)
      right; right; right
      have : (ℓ : ℝ) = 6 := by linarith
      exact_mod_cast this
    · have h3 := key (1 / 2) (by rw [h]; ring)
      right; right; left
      have : (ℓ : ℝ) = 4 := by linarith
      exact_mod_cast this
    · have h3 := key (2 / 3) (by rw [h])
      right; left
      have : (ℓ : ℝ) = 3 := by linarith
      exact_mod_cast this
    · have h3 := key 1 (by rw [h]; ring)
      left
      have : (ℓ : ℝ) = 2 := by linarith
      exact_mod_cast this
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine ⟨1, ?_⟩
      norm_num
    · refine ⟨2, ?_⟩
      have : sin (π / (3 : ℕ)) = √3 / 2 := by
        rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, sin_pi_div_three]
      rw [this, div_pow, sq_sqrt (by norm_num)]
      norm_num
    · refine ⟨4, ?_⟩
      have : sin (π / (4 : ℕ)) = √2 / 2 := by
        rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, sin_pi_div_four]
      rw [this, div_pow, sq_sqrt (by norm_num)]
      norm_num
    · refine ⟨12, ?_⟩
      have : sin (π / (6 : ℕ)) = 1 / 2 := by
        rw [show ((6 : ℕ) : ℝ) = 6 by norm_num, sin_pi_div_six]
      rw [this]
      norm_num

/-- A positive solution of the recursion `e k * t = e (k + 1) + e (k - 1)`, `1 ≤ k < ℓ`, with
`e 0 = 0`, `e 1 = 1` and `e ℓ = 0`, has `t = 2 cos (π / ℓ)` and `e k = sin (k π / ℓ) / sin (π / ℓ)`:
the positive eigenvector of the path with `ℓ - 1` vertices is unique. -/
theorem eq_sin_div_sin_of_recursion (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (e : ℕ → ℝ) (t : ℝ) (h0 : e 0 = 0)
    (h1 : e 1 = 1) (hℓ0 : e ℓ = 0) (hpos : ∀ k, 1 ≤ k → k < ℓ → 0 < e k)
    (hrec : ∀ k, 1 ≤ k → k < ℓ → e k * t = e (k + 1) + e (k - 1)) :
    t = 2 * cos (π / ℓ) ∧ ∀ k, k ≤ ℓ → e k = sin (k * π / ℓ) / sin (π / ℓ) := by
  have hℓpos : (0 : ℝ) < ℓ := by
    have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hs1 : 0 < sin (π / ℓ) := sin_pi_div_pos ℓ hℓ
  -- the sines satisfy the same recursion with `2 cos (π / ℓ)`
  have hu : ∀ k : ℕ, 1 ≤ k → sin (k * π / ℓ) * (2 * cos (π / ℓ)) =
      sin ((k + 1 : ℕ) * π / ℓ) + sin ((k - 1 : ℕ) * π / ℓ) := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e1 : ((j + 1 + 1 : ℕ) : ℝ) * π / ℓ = (j + 1 : ℕ) * π / ℓ + π / ℓ := by
      push_cast
      ring
    have e2 : ((j + 1 - 1 : ℕ) : ℝ) * π / ℓ = (j + 1 : ℕ) * π / ℓ - π / ℓ := by
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    rw [e1, e2, sin_add, sin_sub]
    ring
  have hend : sin ((ℓ : ℕ) * π / ℓ) = 0 := by
    rw [mul_div_assoc, mul_div_cancel₀ _ hℓpos.ne', sin_pi]
  -- the telescoping quantity
  set a : ℕ → ℝ := fun k => sin (k * π / ℓ) * e (k + 1) - sin ((k + 1 : ℕ) * π / ℓ) * e k with ha
  have htel : ∀ i, i < ℓ - 1 →
      sin ((i + 1 : ℕ) * π / ℓ) * e (i + 1) * (t - 2 * cos (π / ℓ)) = a (i + 1) - a i := by
    intro i hi
    have hr := hrec (i + 1) (by omega) (by omega)
    have hu' := hu (i + 1) (by omega)
    rw [Nat.add_sub_cancel] at hr hu'
    simp only [ha]
    linear_combination sin ((i + 1 : ℕ) * π / ℓ) * hr - e (i + 1) * hu'
  have hsum : (∑ i ∈ Finset.range (ℓ - 1), sin ((i + 1 : ℕ) * π / ℓ) * e (i + 1)) *
      (t - 2 * cos (π / ℓ)) = 0 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun i hi => htel i (Finset.mem_range.1 hi),
      Finset.sum_range_sub]
    have hl : ℓ - 1 + 1 = ℓ := by omega
    simp only [ha, hl, hℓ0, h0, hend]
    simp
  have hSpos : 0 < ∑ i ∈ Finset.range (ℓ - 1), sin ((i + 1 : ℕ) * π / ℓ) * e (i + 1) := by
    apply Finset.sum_pos
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      exact mul_pos (sin_nat_mul_pi_div_pos ℓ (i + 1) (by omega) (by omega))
        (hpos (i + 1) (by omega) (by omega))
    · exact ⟨0, Finset.mem_range.2 (by omega)⟩
  have ht : t = 2 * cos (π / ℓ) := by
    rcases mul_eq_zero.1 hsum with h | h
    · exact absurd h hSpos.ne'
    · linarith
  refine ⟨ht, ?_⟩
  -- two-step induction
  have key : ∀ k, k + 1 ≤ ℓ → e k = sin (k * π / ℓ) / sin (π / ℓ) ∧
      e (k + 1) = sin ((k + 1 : ℕ) * π / ℓ) / sin (π / ℓ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp [h0], ?_⟩
      rw [h1]
      simp only [zero_add, Nat.cast_one, one_mul]
      exact (div_self hs1.ne').symm
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨ih2, ?_⟩
      have hr := hrec (k + 1) (by omega) (by omega)
      have hu' := hu (k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hr hu'
      rw [ht, ih2, ih1] at hr
      rw [eq_div_iff hs1.ne']
      have : e (k + 1 + 1) = sin ((k + 1 : ℕ) * π / ℓ) / sin (π / ℓ) * (2 * cos (π / ℓ)) -
          sin (k * π / ℓ) / sin (π / ℓ) := by linarith
      rw [this, sub_mul, div_mul_cancel₀ _ hs1.ne', mul_assoc, mul_comm (2 * cos (π / ℓ)),
        ← mul_assoc, div_mul_cancel₀ _ hs1.ne']
      linarith
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [h0]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (key j hk).2

section Pieri

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- In a fusion category the Frobenius–Perron dimension of a binary direct sum is the sum of
the dimensions of the two summands. -/
theorem FPdim_pt_of_isBilimit {X Y : C} (b : BinaryBicone X Y) (hb : b.IsBilimit) :
    FPdim b.pt = FPdim X + FPdim Y := by
  obtain ⟨χ, hχ⟩ := FrobeniusPerron.exists_ringHom_eq_FPdim k (C := C)
  have h : (GrothendieckRing.mk b.pt : GrothendieckRing C) =
      GrothendieckRing.mk X + GrothendieckRing.mk Y := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    exact GrothendieckRing.mk_shortExact (ShortComplex.shortExact_of_binaryBicone b hb)
  rw [← hχ, ← hχ, ← hχ, h, map_add]

variable (ℓ : ℕ) (W : ℕ → C) (V : C)

include k in
/-- The Frobenius–Perron dimensions in a fusion category with the fusion rules of
`C(sl₂, q, ℓ)`.  Let `W 0 ≅ 𝟙`, `W 1`, …, `W (ℓ - 2)` be simple objects, let `W (ℓ - 1)` be a
zero object, and let `V` be an object with `W 0 ⊗ V ≅ W 1` and
`FPdim (W (n + 1) ⊗ V) = FPdim (W (n + 2)) + FPdim (W n)` for `n + 2 < ℓ`, as the truncated
Clebsch–Gordan rule `W (n + 1) ⊗ V ≅ W (n + 2) ⊕ W n` gives.  Then
`FPdim (W n) = sin ((n + 1) π / ℓ) / sin (π / ℓ)` for `n ≤ ℓ - 1`. -/
theorem FPdim_eq_sin_div_sin_of_pieri (hℓ : 2 ≤ ℓ) (hsimple : ∀ n, n + 1 < ℓ → Simple (W n))
    (hzero : IsZero (W (ℓ - 1))) (hunit : Nonempty (W 0 ≅ 𝟙_ C))
    (h0 : Nonempty (W 0 ⊗ V ≅ W 1))
    (hpieri : ∀ n, n + 2 < ℓ → FPdim (W (n + 1) ⊗ V) = FPdim (W (n + 2)) + FPdim (W n))
    (n : ℕ) (hn : n + 1 ≤ ℓ) :
    FPdim (W n) = sin ((n + 1 : ℕ) * π / ℓ) / sin (π / ℓ) := by
  set e : ℕ → ℝ := fun j => if j = 0 then 0 else FPdim (W (j - 1)) with he
  have e0 : e 0 = 0 := by simp [he]
  have esucc : ∀ j, e (j + 1) = FPdim (W j) := fun j => by simp [he]
  have e1 : e 1 = 1 := by
    obtain ⟨i⟩ := hunit
    rw [esucc, FrobeniusPerron.FPdim_eq_of_iso i, FrobeniusPerron.FPdim_unit k]
  have eℓ : e ℓ = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
    rw [esucc]
    exact FrobeniusPerron.FPdim_of_isZero hzero
  have hpos : ∀ j, 1 ≤ j → j < ℓ → 0 < e j := by
    intro j hj hjℓ
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [esucc]
    have := hsimple m (by omega)
    exact lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k (W m) (Simple.not_isZero _))
  have hrec : ∀ j, 1 ≤ j → j < ℓ → e j * FPdim V = e (j + 1) + e (j - 1) := by
    intro j hj hjℓ
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, esucc, esucc, ← FrobeniusPerron.FPdim_tensor k]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨i⟩ := h0
      rw [e0, add_zero, FrobeniusPerron.FPdim_eq_of_iso i]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [esucc, hpieri m' (by omega)]
  have h := (eq_sin_div_sin_of_recursion ℓ hℓ e (FPdim V) e0 e1 eℓ hpos hrec).2 (n + 1) hn
  rw [esucc] at h
  exact h

include k in
/-- The Frobenius–Perron dimension of a fusion category with the fusion rules of
`C(sl₂, q, ℓ)`, in the setting of `FPdim_eq_sin_div_sin_of_pieri` and with
`W 0, …, W (ℓ - 2)` a complete list of pairwise non-isomorphic simple objects, is
`ℓ / (2 sin² (π / ℓ))`. -/
theorem FPdimCat_eq_of_pieri [IsAlgClosed k] (hℓ : 2 ≤ ℓ)
    (hsimple : ∀ n, n + 1 < ℓ → Simple (W n))
    (hzero : IsZero (W (ℓ - 1))) (hunit : Nonempty (W 0 ≅ 𝟙_ C))
    (h0 : Nonempty (W 0 ⊗ V ≅ W 1))
    (hpieri : ∀ n, n + 2 < ℓ → FPdim (W (n + 1) ⊗ V) = FPdim (W (n + 2)) + FPdim (W n))
    (hinj : ∀ m n, m + 1 < ℓ → n + 1 < ℓ → Nonempty (W m ≅ W n) → m = n)
    (hsurj : ∀ X : C, Simple X → ∃ n, n + 1 < ℓ ∧ Nonempty (X ≅ W n)) :
    FPdimCat k C = ℓ / (2 * sin (π / ℓ) ^ 2) := by
  have hs : ∀ i : Fin (ℓ - 1), Simple (W i) := fun i => hsimple i (by omega)
  have h1 : FPdimCat k C = ∑ i : Fin (ℓ - 1), FPdim (W i) ^ 2 :=
    SimpleClass.finsum_out_eq_sum_of_complete (fun i : Fin (ℓ - 1) => W i)
      (fun i j h => Fin.ext (hinj i j (by omega) (by omega) h))
      (fun X hX => by
        obtain ⟨n, hn, h⟩ := hsurj X hX
        exact ⟨⟨n, by omega⟩, h⟩)
      (fun X => FPdim X ^ 2)
      fun X Y _ _ ⟨e⟩ => by rw [FrobeniusPerron.FPdim_eq_of_iso e]
  rw [h1, ← sum_sin_div_sin_sq ℓ hℓ, Fin.sum_univ_eq_sum_range (fun i => FPdim (W i) ^ 2)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [FPdim_eq_sin_div_sin_of_pieri k ℓ W V hℓ hsimple hzero hunit h0 hpieri i
    (by have := Finset.mem_range.1 hi; omega)]

end Pieri

end QuantumSl2
