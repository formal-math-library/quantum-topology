import Canon.Lemmas.JonesRep.SeedTen
import Canon.Lemmas.WRT.LarsenWang.Split
import Canon.Lemmas.WRT.LarsenWang.Seed

/-!
# The seed of a chain of three twists at the index five

At the index five a curve has two colours. For three curves in a chain the projections `p₁`,
`p₂`, `p₃` to one of them satisfy the Temperley–Lieb relations. Let `u = t₂ t₁ t₁ t₂` be made of
the twists, let `e = p₃ - p₁ p₃` and `f` its conjugate by `u`. The commutators of `t₃` and `u`
are rotations of the ranges of `e` and `f` by an irrational multiple of `π`, and the one-parameter
groups in their closures give a seed: `e` and the normalisation of `e f (1 - e)`.

## Main results

* `WRT.LarsenWang.exists_seed_of_chain`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The two values of `ω + ω⁻¹` at a primitive fifth root of unity `ω`. -/
lemma sum_inv_sq_of_isPrimitiveRoot {ω : ℂ} (hω : IsPrimitiveRoot ω 5) :
    (ω + ω⁻¹) ^ 2 + (ω + ω⁻¹) - 1 = 0 := by
  have h0 := hω.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h0
  have hne := hω.ne_zero (by norm_num)
  field_simp
  linear_combination h0

/-- For self-adjoint idempotents `e`, `f` with `e f e = κ e` and `e ≠ 0`, the real part of `κ` is
at most one. -/
lemma re_le_one_of_mul_mul {e f : Matrix n n ℂ} (hes : star e = e) (he : e * e = e)
    (hfs : star f = f) (hf : f * f = f) {κ : ℂ} (h : e * f * e = κ • e) (he0 : e ≠ 0) :
    κ.re ≤ 1 := by
  have hY : star ((1 - f) * e) * ((1 - f) * e) = (1 - κ) • e := by
    rw [star_mul, star_sub, star_one, hes, hfs, mul_assoc, ← mul_assoc (1 - f),
      show (1 - f) * (1 - f) = 1 - f by simp only [mul_sub, sub_mul, one_mul, mul_one, hf]; abel,
      sub_mul, one_mul, mul_sub, he, ← mul_assoc, h, sub_smul, one_smul]
  have h1 : (0 : ℂ) ≤ ((1 - κ) • e).trace := by
    rw [← hY, star_eq_conjTranspose]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have h2 : (0 : ℂ) < e.trace := by
    have hee : star e * e = e := by rw [hes, he]
    rw [← hee, star_eq_conjTranspose]
    refine lt_of_le_of_ne (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg fun h0 => ?_
    exact he0 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h0.symm)
  rw [trace_smul, smul_eq_mul] at h1
  obtain ⟨hre, him⟩ := Complex.pos_iff.1 h2
  have h3 := (Complex.nonneg_iff.1 h1).1
  rw [Complex.mul_re, ← him, mul_zero, sub_zero, Complex.sub_re, Complex.one_re] at h3
  nlinarith

/-- The twists `1 + (ω - 1) pᵢ` of two adjacent curves: `t₂ t₁ t₁ t₂` is `-ω` on the range
of `p₁`. -/
lemma word_mul_left_of_twist {R : Type*} [Ring R] [Algebra ℂ R] {x y : R} {ω τ : ℂ}
    (hτ : τ * (ω - 1) ^ 2 = -ω) (hx : x * x = x) (hy : y * y = y) (hxyx : x * y * x = τ • x) :
    x * ((1 + (ω - 1) • y) * (1 + (ω - 1) • x) * (1 + (ω - 1) • x) * (1 + (ω - 1) • y)) =
      (-ω) • x ∧
    (1 + (ω - 1) • y) * (1 + (ω - 1) • x) * (1 + (ω - 1) • x) * (1 + (ω - 1) • y) * x =
      (-ω) • x := by
  have hxx : ∀ a, a * x * x = a * x := fun a => by rw [mul_assoc, hx]
  have hxyx' : ∀ a, a * x * y * x = τ • (a * x) := fun a => by
    rw [mul_assoc a x y, mul_assoc a (x * y) x, hxyx, mul_smul_comm]
  constructor <;>
  · simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, ← mul_assoc, hx, hy, hxyx, hxx, hxyx']
    match_scalars <;> grind

/-- **The seed of a chain.** At a primitive fifth root `ω`, let the idempotents `p₁`, `p₂`, `p₃`,
the outer two self-adjoint, satisfy the Temperley–Lieb relations at `τ⁻¹ = 2 - ω - ω⁻¹`, with
`p₁`, `p₃` commuting and `p₃ p₁ ≠ p₃`, and let the twists `1 + (ω - 1) pᵢ` lie in the closed
multiplicative set `H` of unitary matrices. Then the Lie algebra of `H` has a seed on which the
first twist is a scalar, the third has the values `ω`, `1`, and whose element commutes with
neither of the last two. -/
theorem exists_seed_of_chain {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H) (hsc : ∀ c : ℂ, ‖c‖ = 1 → c • (1 : Matrix n n ℂ) ∈ H)
    {ω τ : ℂ} (hω : IsPrimitiveRoot ω 5) (hτ : τ * (2 - ω - ω⁻¹) = 1)
    {p₁ p₂ p₃ : Matrix n n ℂ} (hs1 : star p₁ = p₁) (hs3 : star p₃ = p₃)
    (hi1 : p₁ * p₁ = p₁) (hi2 : p₂ * p₂ = p₂) (hi3 : p₃ * p₃ = p₃)
    (h121 : p₁ * p₂ * p₁ = τ • p₁) (h212 : p₂ * p₁ * p₂ = τ • p₂)
    (h323 : p₃ * p₂ * p₃ = τ • p₃)
    (hcomm : p₁ * p₃ = p₃ * p₁) (hne : p₃ * p₁ ≠ p₃)
    (hT : ∀ p : Matrix n n ℂ, p = p₁ ∨ p = p₂ ∨ p = p₃ → 1 + (ω - 1) • p ∈ H) :
    ∃ A B E : Matrix n n ℂ, IsSeed (Submodule.span ℂ (lieSet H)) A B E ∧ A ≠ 0 ∧
      p₁ * A = 0 ∧ A * p₁ = 0 ∧ p₁ * B = 0 ∧ B * p₁ = 0 ∧
      p₃ * A = A ∧ A * p₃ = A ∧ p₃ * B = 0 ∧ B * p₃ = 0 ∧
      p₂ * E ≠ E * p₂ ∧ p₃ * E ≠ E * p₃ := by
  -- the parameters
  obtain ⟨w, hwdef⟩ : ∃ w, w = ω + ω⁻¹ := ⟨_, rfl⟩
  have hw := sum_inv_sq_of_isPrimitiveRoot hω
  rw [← hwdef] at hw
  have hω0 : ω ≠ 0 := hω.ne_zero (by norm_num)
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have hωs : star ω = ω⁻¹ := by rw [Complex.star_def, Complex.inv_eq_conj hωn]
  have hτ' : τ * (2 - w) = 1 := by rw [hwdef]; linear_combination hτ
  have hτω : τ * (ω - 1) ^ 2 = -ω := by
    linear_combination (-ω) * hτ - τ * mul_inv_cancel₀ hω0
  have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτ'
  have hm0 : (2 : ℂ) - w ≠ 0 := right_ne_zero_of_mul_eq_one hτ'
  have hτ1 : τ ≠ 1 := fun h => by
    rw [h, one_mul] at hτ'
    rw [show w = 1 by linear_combination -hτ'] at hw
    norm_num at hw
  -- the elements
  obtain ⟨T, hTdef⟩ : ∃ T : Matrix n n ℂ → Matrix n n ℂ, ∀ p, T p = 1 + (ω - 1) • p :=
    ⟨_, fun p => rfl⟩
  have hT1 : T p₁ ∈ H := hTdef p₁ ▸ hT p₁ (Or.inl rfl)
  have hT2 : T p₂ ∈ H := hTdef p₂ ▸ hT p₂ (Or.inr (Or.inl rfl))
  have hT3 : T p₃ ∈ H := hTdef p₃ ▸ hT p₃ (Or.inr (Or.inr rfl))
  obtain ⟨u, hudef⟩ : ∃ u, u = T p₂ * T p₁ * T p₁ * T p₂ := ⟨_, rfl⟩
  have huH : u ∈ H := by
    rw [hudef]; exact hmul _ (hmul _ (hmul _ hT2 _ hT1) _ hT1) _ hT2
  have hu1 : star u * u = 1 := hu u huH
  have hu1' : u * star u = 1 := mul_eq_one_comm.1 hu1
  have hu'H := hstar u huH
  obtain ⟨P, hP⟩ : ∃ P, P = p₁ * p₃ := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e, e = p₃ - P := ⟨_, rfl⟩
  have hPs : star P = P := by rw [hP, star_mul, hs1, hs3, hcomm]
  have h1P : p₁ * P = P := by rw [hP, ← mul_assoc, hi1]
  have hP1 : P * p₁ = P := by rw [hP, hcomm, mul_assoc, hi1]
  have h3P : p₃ * P = P := by rw [hP, hcomm, ← mul_assoc, hi3]
  have hP3 : P * p₃ = P := by rw [hP, mul_assoc, hi3]
  have hes : star e = e := by rw [hedef, star_sub, hPs, hs3]
  have h1e : p₁ * e = 0 := by rw [hedef, mul_sub, h1P, hP, sub_self]
  have he1 : e * p₁ = 0 := by rw [hedef, sub_mul, hP1, hP, hcomm, sub_self]
  have h3e : p₃ * e = e := by rw [hedef, mul_sub, h3P, hi3]
  have he3 : e * p₃ = e := by rw [hedef, sub_mul, hP3, hi3]
  have hee : e * e = e := by
    nth_rewrite 2 [hedef]
    rw [mul_sub, he3, hP, ← mul_assoc, he1, zero_mul, sub_zero]
  have he0 : e ≠ 0 := fun h => hne (by
    rw [hedef, sub_eq_zero, hP, hcomm] at h
    exact h.symm)
  have he2e : e * p₂ * e = τ • e := by
    calc e * p₂ * e = e * (p₃ * p₂ * p₃) * e := by
          simp only [← mul_assoc, he3]
          rw [mul_assoc (e * p₂), h3e]
      _ = τ • e := by rw [h323, mul_smul_comm, smul_mul_assoc, he3, hee]
  obtain ⟨hpu, hup⟩ := word_mul_left_of_twist hτω hi1 hi2 h121
  rw [← hTdef, ← hTdef, ← hudef] at hpu hup
  have hPu : P * u = (-ω) • P := by rw [← hP1, mul_assoc, hpu, mul_smul_comm]
  have huP : u * P = (-ω) • P := by rw [← h1P, ← mul_assoc, hup, smul_mul_assoc]
  have hPu' : P * star u = (-ω⁻¹) • P := by
    have h := congrArg star huP
    rwa [star_mul, hPs, star_smul, star_neg, hωs, hPs] at h
  have huPu : u * P * star u = P := by
    rw [huP, smul_mul_assoc, hPu', smul_smul, neg_mul_neg, mul_inv_cancel₀ hω0, one_smul]
  obtain ⟨f, hfdef⟩ : ∃ f, f = u * e * star u := ⟨_, rfl⟩
  have hfs : star f = f := by rw [hfdef, star_mul, star_mul, star_star, hes, mul_assoc]
  have hff : f * f = f := by
    calc f * f = u * e * (star u * u) * e * star u := by rw [hfdef]; simp only [mul_assoc]
      _ = f := by rw [hu1, mul_one, hfdef, mul_assoc u e e, hee]
  have h1f : p₁ * f = 0 := by
    rw [hfdef, ← mul_assoc, ← mul_assoc, hpu, smul_mul_assoc, h1e, smul_zero, zero_mul]
  have hPf : P * f = 0 := by rw [← hP1, mul_assoc, h1f, mul_zero]
  have hPe : P * e = 0 := by rw [← hP1, mul_assoc, h1e, mul_zero]
  have heP : e * P = 0 := by rw [← h1P, ← mul_assoc, he1, zero_mul]
  have hfP : f * P = 0 := by
    have h := congrArg star hPf
    rwa [star_mul, hPs, hfs, star_zero] at h
  have h3f : p₃ * f = e * f := by rw [hedef, sub_mul, hPf, sub_zero]
  -- the angle between the two idempotents
  obtain ⟨k, hkdef⟩ : ∃ k, k = w + 2 := ⟨_, rfl⟩
  have heue : e * u * e = (1 + ω + ω ^ 2) • e := by
    have hyy : ∀ a, a * p₂ * p₂ = a * p₂ := fun a => by rw [mul_assoc, hi2]
    have he212 : e * p₂ * p₁ * p₂ * e = (τ * τ) • e := by
      rw [mul_assoc e p₂ p₁, mul_assoc e (p₂ * p₁) p₂, h212, mul_smul_comm, smul_mul_assoc, he2e,
        smul_smul]
    have he21 : e * p₂ * p₁ * e = 0 := by rw [mul_assoc, h1e, mul_zero]
    have hxx : ∀ a, a * p₁ * p₁ = a * p₁ := fun a => by rw [mul_assoc, hi1]
    rw [hudef, hTdef, hTdef]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, ← mul_assoc, he1, hee, hxx, hyy, he2e, he212, he21, zero_mul, smul_zero,
      add_zero, zero_add]
    match_scalars
    grind
  have hw' : star w = w := by
    rw [hwdef, star_add, star_inv₀, hωs, inv_inv, add_comm]
  have hefe : e * f * e = k • e := by
    calc e * f * e = e * u * e * star u * e := by rw [hfdef]; simp only [mul_assoc]
      _ = (1 + ω + ω ^ 2) • (e * star u * e) := by
        rw [heue, smul_mul_assoc, smul_mul_assoc]
      _ = k • e := by
        have h := congrArg star heue
        simp only [star_mul, star_smul, hes, star_add, star_one, star_pow, hωs, ← mul_assoc] at h
        rw [h, smul_smul, hkdef]
        congr 1
        subst hwdef
        grind
  have hfef : f * e * f = k • f := by
    calc f * e * f = u * (e * (star u * e * u) * e) * star u := by
          rw [hfdef]; simp only [mul_assoc]
      _ = u * ((e * star u * e) * (e * u * e)) * star u := by
          simp only [← mul_assoc]
          rw [mul_assoc (u * e * star u) e e, hee]
      _ = k • f := by
        have h := congrArg star heue
        simp only [star_mul, star_smul, hes, star_add, star_one, star_pow, hωs, ← mul_assoc] at h
        rw [h, heue]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hee]
        rw [← hfdef, hkdef]
        congr 1
        subst hwdef
        grind
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hwval : w = (((-1 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    have hroot : (w - (((-1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) *
        (w - (((-1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) = 0 := by
      have hsq' : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast hsq
      push_cast
      linear_combination hw - (1 / 4 : ℂ) * hsq'
    rcases mul_eq_zero.1 hroot with h | h
    · exfalso
      have h1 := re_le_one_of_mul_mul hes hee hfs hff hefe he0
      rw [hkdef, sub_eq_zero.1 h, Complex.add_re, Complex.ofReal_re] at h1
      norm_num at h1
      nlinarith [Real.sqrt_nonneg 5]
    · exact sub_eq_zero.1 h
  have hkval : k = (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    rw [hkdef, hwval]; push_cast; ring
  -- the rotations
  obtain ⟨c, hcdef⟩ : ∃ c, c = 1 - ω := ⟨_, rfl⟩
  obtain ⟨c', hc'def⟩ : ∃ c', c' = 1 - ω⁻¹ := ⟨_, rfl⟩
  have hc : c + c' = 2 - w := by rw [hcdef, hc'def, hwdef]; ring
  have hcc : c * c' = 2 - w := by
    rw [hcdef, hc'def, hwdef]; linear_combination mul_inv_cancel₀ hω0
  have hval : 2 - (2 - w) * (1 - k) = ((2 - Real.sqrt 5 : ℝ) : ℂ) := by
    rw [hkdef]
    push_cast
    have hw2 : w = (-1 - (Real.sqrt 5 : ℂ)) / 2 := by rw [hwval]; push_cast; ring
    linear_combination 2 * hw2 - hw
  have hTs : star (T p₃) = 1 - c' • p₃ := by
    rw [hTdef, star_add, star_one, star_smul, hs3, star_sub, star_one, hωs, hc'def,
      sub_eq_add_neg (1 : Matrix n n ℂ), ← neg_smul, neg_sub]
  have hT3' : T p₃ = 1 - c • p₃ := by
    rw [hTdef, hcdef, sub_eq_add_neg (1 : Matrix n n ℂ), ← neg_smul, neg_sub]
  have hp3 : p₃ = e + P := by rw [hedef, sub_add_cancel]
  have hconj : ∀ s : ℂ, u * (1 - s • p₃) * star u = 1 - s • (f + P) := fun s => by
    rw [hp3, hfdef, mul_sub, sub_mul, mul_one, hu1', mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul, huPu]
  have hPP : P * P = P := by nth_rewrite 2 [hP]; rw [← mul_assoc, hP1, hP3]
  have hmulcc : ∀ x y : Matrix n n ℂ, x * P = 0 → P * y = 0 → ∀ s s' : ℂ, s + s' = s * s' →
      (1 - s • (x + P)) * (1 - s' • (y + P)) = (1 - s • x) * (1 - s' • y) := by
    intro x y hx hy s s' hs
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_add,
      add_mul, hx, hy, hPP, smul_add, smul_zero, add_zero, zero_add]
    linear_combination (norm := module) (-hs) • P
  have hg : T p₃ * (u * star (T p₃) * star u) = (1 - c • e) * (1 - c' • f) := by
    rw [hTs, hT3', hconj, hp3]
    exact hmulcc e f heP hPf c c' (by rw [hc, hcc])
  have hg' : u * T p₃ * star u * star (T p₃) = (1 - c • f) * (1 - c' • e) := by
    rw [hTs, hT3', hconj, hp3]
    exact hmulcc f e hfP hPe c c' (by rw [hc, hcc])
  have hh : u * star (T p₃) * star u * T p₃ = (1 - c' • f) * (1 - c • e) := by
    rw [hTs, hT3', hconj, hp3]
    exact hmulcc f e hfP hPe c' c (by rw [mul_comm, hcc, add_comm, hc])
  have hh' : star (T p₃) * (u * T p₃ * star u) = (1 - c' • e) * (1 - c • f) := by
    rw [hTs, hT3', hconj, hp3]
    exact hmulcc e f heP hPf c' c (by rw [mul_comm, hcc, add_comm, hc])
  have hpow : ∀ x ∈ H, ∀ i : ℕ, x ^ i ∈ H := fun x hx i => by
    induction i with
    | zero => simpa using hsc 1 norm_one
    | succ i ih => rw [pow_succ]; exact hmul _ ih _ hx
  have hX : (1 - c • e) * (1 - c' • f) - (1 - c • f) * (1 - c' • e) ∈ lieSet H := by
    obtain ⟨q1, q2, q3⟩ := cubic_of_idempotents hee hff hefe hfef hc hcc
    rw [hval] at q3
    refine sub_mem_lieSet_of_two_sub_sqrt_five hcl q1 q2 (hpow _ ?_) q3
    rw [← hg]
    exact hmul _ hT3 _ (hmul _ (hmul _ huH _ (hstar _ hT3)) _ hu'H)
  have hY : (1 - c' • f) * (1 - c • e) - (1 - c' • e) * (1 - c • f) ∈ lieSet H := by
    obtain ⟨q1, q2, q3⟩ := cubic_of_idempotents hff hee hfef hefe
      ((add_comm c' c).trans hc) ((mul_comm c' c).trans hcc)
    rw [hval] at q3
    refine sub_mem_lieSet_of_two_sub_sqrt_five hcl q1 q2 (hpow _ ?_) q3
    rw [← hh]
    exact hmul _ (hmul _ (hmul _ huH _ (hstar _ hT3)) _ hu'H) _ hT3
  -- the seed
  obtain ⟨X, hXdef⟩ : ∃ X, X = (1 - c • e) * (1 - c' • f) - (1 - c • f) * (1 - c' • e) :=
    ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (1 - c' • f) * (1 - c • e) - (1 - c' • e) * (1 - c • f) :=
    ⟨_, rfl⟩
  rw [← hXdef] at hX
  rw [← hYdef] at hY
  have hZ := lieSet_bracket_mem hcl hmul hX hY
  have hXv : X = (c' - c) • (e - f) + (2 - w) • (e * f - f * e) := by
    rw [hXdef, ← hcc]
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    module
  have hYv : Y = (c' - c) • (e - f) - (2 - w) • (e * f - f * e) := by
    rw [hYdef, ← hcc]
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    module
  have hα : c' - c ≠ 0 := by
    intro h
    rw [hc'def, hcdef, sub_sub_sub_cancel_left, sub_eq_zero] at h
    have h2 : ω ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel₀ hω0
    exact absurd (hω.dvd_of_pow_eq_one 2 h2) (by norm_num)
  have hDW : e - f ∈ Submodule.span ℂ (lieSet H) := by
    have h : e - f = (2 * (c' - c))⁻¹ • (X + Y) := by
      rw [hXv, hYv, show (c' - c) • (e - f) + (2 - w) • (e * f - f * e) + ((c' - c) • (e - f) -
        (2 - w) • (e * f - f * e)) = (2 * (c' - c)) • (e - f) by module,
        inv_smul_smul₀ (mul_ne_zero two_ne_zero hα)]
    rw [h]
    exact Submodule.smul_mem _ _
      (add_mem (Submodule.subset_span hX) (Submodule.subset_span hY))
  have hKW : e * f - f * e ∈ Submodule.span ℂ (lieSet H) := by
    have h : e * f - f * e = (2 * (2 - w))⁻¹ • (X - Y) := by
      rw [hXv, hYv, show (c' - c) • (e - f) + (2 - w) • (e * f - f * e) - ((c' - c) • (e - f) -
        (2 - w) • (e * f - f * e)) = (2 * (2 - w)) • (e * f - f * e) by module,
        inv_smul_smul₀ (mul_ne_zero two_ne_zero hm0)]
    rw [h]
    exact Submodule.smul_mem _ _
      (sub_mem (Submodule.subset_span hX) (Submodule.subset_span hY))
  have heef : e * (e * f) = e * f := by rw [← mul_assoc, hee]
  have hffe : f * (f * e) = f * e := by rw [← mul_assoc, hff]
  have heff : e * f * f = e * f := by rw [mul_assoc, hff]
  have hfee : f * e * e = f * e := by rw [mul_assoc, hee]
  have hefe' : e * (f * e) = k • e := by rw [← mul_assoc, hefe]
  have hfef' : f * (e * f) = k • f := by rw [← mul_assoc, hfef]
  have hSW : e * f + f * e - k • (e + f) ∈ Submodule.span ℂ (lieSet H) := by
    have h : e * f + f * e - k • (e + f) =
        (-(4 * (c' - c) * (2 - w)))⁻¹ • (X * Y - Y * X) := by
      rw [show X * Y - Y * X = (-(4 * (c' - c) * (2 - w))) • (e * f + f * e - k • (e + f)) by
        rw [hXv, hYv]
        simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_sub, smul_add, heef, hffe, heff, hfee, hefe', hfef', hefe, hfef]
        module,
        inv_smul_smul₀ (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero four_ne_zero hα) hm0))]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hZ)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (3 - Real.sqrt 5) / 2 := ⟨_, rfl⟩
  rw [← hr] at hkval
  have hr0 : 0 < r ∧ r < 1 := by
    constructor <;> nlinarith [Real.sqrt_nonneg 5]
  obtain ⟨β, hβdef⟩ : ∃ β : ℂ, β = ((Real.sqrt (r * (1 - r)))⁻¹ : ℝ) := ⟨_, rfl⟩
  have hβ : β * β * (k * (1 - k)) = 1 := by
    have h0 : 0 < r * (1 - r) := mul_pos hr0.1 (sub_pos.2 hr0.2)
    rw [hβdef, hkval, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h0.le,
      inv_mul_cancel₀ h0.ne']
  have hβs : star β = β := by rw [hβdef, Complex.star_def, Complex.conj_ofReal]
  have hks : star k = k := by rw [hkval, Complex.star_def, Complex.conj_ofReal]
  have hk1 : (1 : ℂ) - k ≠ 0 := fun h => one_ne_zero (α := ℂ) (by
    rw [← hβ, h, mul_zero, mul_zero])
  obtain ⟨E, hEdef⟩ : ∃ E, E = β • (e * f - k • e) := ⟨_, rfl⟩
  have hEs : star E = β • (f * e - k • e) := by
    rw [hEdef, star_smul, hβs, star_sub, star_mul, star_smul, hes, hfs, hks]
  obtain ⟨B, hBdef⟩ : ∃ B, B = (1 - k)⁻¹ • (f - f * e - e * f + k • e) := ⟨_, rfl⟩
  have hEE : E * star E = e := by
    rw [hEs, hEdef]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_sub, sub_mul, ← mul_assoc, heff,
      hefe, hee]
    match_scalars
    grind
  have hEE' : star E * E = B := by
    rw [hEs, hEdef, hBdef]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_sub, sub_mul, ← mul_assoc, hfee,
      hfef, hee]
    match_scalars <;> grind
  have hAB : e * B = 0 := by
    rw [hBdef, mul_smul_comm, mul_add, mul_sub, mul_sub, heef, hefe', mul_smul_comm, hee]
    simp
  have h3B : p₃ * B = 0 := by
    rw [hBdef, mul_smul_comm, mul_add, mul_sub, mul_sub, ← mul_assoc p₃ f e, h3f, hefe,
      ← mul_assoc p₃ e f, h3e, mul_smul_comm, h3e]
    simp
  have h1B : p₁ * B = 0 := by
    rw [hBdef, mul_smul_comm, mul_add, mul_sub, mul_sub, ← mul_assoc p₁ f e, h1f, zero_mul,
      ← mul_assoc p₁ e f, h1e, zero_mul, mul_smul_comm, h1e]
    simp
  have hBs : star B = B := by rw [← hEE', star_mul, star_star]
  have hB1 : B * p₁ = 0 := by
    have h := congrArg star h1B
    rwa [star_mul, hBs, hs1, star_zero] at h
  have hB3 : B * p₃ = 0 := by
    have h := congrArg star h3B
    rwa [star_mul, hBs, hs3, star_zero] at h
  have hEW : E ∈ Submodule.span ℂ (lieSet H) := by
    have h : E = (β / 2) • ((e * f - f * e) + (e * f + f * e - k • (e + f)) - k • (e - f)) := by
      rw [hEdef]; module
    rw [h]
    exact Submodule.smul_mem _ _ (sub_mem (add_mem hKW hSW) (Submodule.smul_mem _ _ hDW))
  have hdW : e - B ∈ Submodule.span ℂ (lieSet H) := by
    have h : e - B = (1 - k)⁻¹ • (e * f + f * e - k • (e + f)) + (e - f) := by
      rw [hBdef]
      match_scalars <;> grind
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ hSW) hDW
  have hS : IsSeed (Submodule.span ℂ (lieSet H)) e B E := ⟨hEE, hEE', hee, hAB, hEW, hdW⟩
  have h3E : p₃ * E = E := by rw [← hS.left_mul, ← mul_assoc, h3e]
  have hE3 : E * p₃ = 0 := by rw [← hS.mul_right, mul_assoc, hB3, mul_zero]
  have hE0 : E ≠ 0 := fun h => he0 (by rw [← hEE, h, zero_mul])
  refine ⟨e, B, E, hS, he0, h1e, he1, h1B, hB1, h3e, he3, h3B, hB3, fun h => ?_, ?_⟩
  · have h2 : E * p₂ = τ • E := by
      calc E * p₂ = p₃ * E * p₂ := by rw [h3E]
        _ = p₃ * p₂ * E := by rw [mul_assoc, ← h, ← mul_assoc]
        _ = p₃ * p₂ * (p₃ * E) := by rw [h3E]
        _ = τ • E := by rw [← mul_assoc, h323, smul_mul_assoc, h3E]
    have h4 : E * (p₂ * p₂) = (τ * τ) • E := by
      rw [← mul_assoc, h2, smul_mul_assoc, h2, smul_smul]
    rw [hi2, h2] at h4
    exact hτ1 (mul_left_cancel₀ hτ0 ((mul_one τ).trans (smul_left_injective ℂ hE0 h4)).symm)
  · rw [h3E, hE3]; exact hE0

end WRT.LarsenWang
