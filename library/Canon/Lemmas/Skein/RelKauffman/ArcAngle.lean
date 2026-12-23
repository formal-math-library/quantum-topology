/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Skein.Shadow.Lift

/-!
# Turning a field about a velocity onto a normal field, along an interval

Let `T`, `W` and `V` be three smooth fields of vectors of Euclidean three-space along the line,
with `T` and `W` nowhere zero.  Suppose that along an interval `[a, b]` the field `W` is normal
to `T` and `V` is nowhere a multiple of `T`, and that on a piece at each end of the interval `V`
is a multiple of `W` by a factor in `(0, 1]`, which is `1` on a shorter piece.  Then `V` is,
along the interval, a multiple of `T` plus a positive multiple `R` of the field `W` turned about
`T` by an angle; the angle vanishes on the first end piece and is a whole number `K` of full
turns on the last one.  Sliding the angle and the multiple of `T` gives a family of fields,
transverse to `T`, from `V` to the field `W` turned by any prescribed angle with the same
values on the end pieces.

## Main results

* `Knot.eq_smul_add_smul_add_smul_normalQuarter`: the coordinates of a vector in the frame of a
  vector, a normal vector and its quarter turn.
* `Knot.eq_of_continuousOn_of_cos_eq_one`: a continuous function on an interval with values in
  the whole multiples of `2π` is constant.
* `Knot.exists_normalRot_family`: the family of fields.
-/

open scoped InnerProductSpace ContDiff

open Set

noncomputable section

namespace Knot

/-- The expansion of a vector in the frame of two vectors and their cross product, before
dividing by the determinant of the frame. -/
theorem gram_smul_eq (T W v : EuclideanSpace ℝ (Fin 3)) :
    (⟪T, T⟫_ℝ * ⟪W, W⟫_ℝ - ⟪T, W⟫_ℝ ^ 2) • v =
      (⟪W, W⟫_ℝ * ⟪v, T⟫_ℝ - ⟪T, W⟫_ℝ * ⟪v, W⟫_ℝ) • T +
        (⟪T, T⟫_ℝ * ⟪v, W⟫_ℝ - ⟪T, W⟫_ℝ * ⟪v, T⟫_ℝ) • W + ⟪v, cross T W⟫_ℝ • cross T W := by
  simp only [inner_eq_three]
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The coordinates of a vector in the frame of a nonzero vector `T`, a nonzero vector `W`
normal to `T` and the quarter turn of `W` about `T`. -/
theorem eq_smul_add_smul_add_smul_normalQuarter {T W : EuclideanSpace ℝ (Fin 3)} (hT : T ≠ 0)
    (hW : W ≠ 0) (h : ⟪W, T⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    v = (⟪v, T⟫_ℝ / ⟪T, T⟫_ℝ) • T + (⟪v, W⟫_ℝ / ⟪W, W⟫_ℝ) • W +
      (⟪v, normalQuarter T W⟫_ℝ / ⟪W, W⟫_ℝ) • normalQuarter T W := by
  have hTT : ⟪T, T⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hT
  have hWW : ⟪W, W⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hW
  have hn : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have h' : ⟪T, W⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  have key := gram_smul_eq T W v
  rw [h'] at key
  have hN : (⟪T, T⟫_ℝ * ⟪v, normalQuarter T W⟫_ℝ) • normalQuarter T W =
      ⟪v, cross T W⟫_ℝ • cross T W := by
    rw [normalQuarter, inner_smul_right, smul_smul, real_inner_self_eq_norm_sq]
    congr 1
    field_simp
  refine smul_right_injective _ (mul_ne_zero hTT hWW) ?_
  simp only [smul_add, smul_smul]
  have e1 : ⟪T, T⟫_ℝ * ⟪W, W⟫_ℝ * (⟪v, T⟫_ℝ / ⟪T, T⟫_ℝ) = ⟪W, W⟫_ℝ * ⟪v, T⟫_ℝ := by
    field_simp
  have e2 : ⟪T, T⟫_ℝ * ⟪W, W⟫_ℝ * (⟪v, W⟫_ℝ / ⟪W, W⟫_ℝ) = ⟪T, T⟫_ℝ * ⟪v, W⟫_ℝ := by
    field_simp
  have e3 : ⟪T, T⟫_ℝ * ⟪W, W⟫_ℝ * (⟪v, normalQuarter T W⟫_ℝ / ⟪W, W⟫_ℝ) =
      ⟪T, T⟫_ℝ * ⟪v, normalQuarter T W⟫_ℝ := by
    field_simp
  rw [e1, e2, e3, hN]
  simpa using key

/-- A continuous function on an interval all of whose values are whole multiples of `2π` is
constant. -/
theorem eq_of_continuousOn_of_cos_eq_one {f : ℝ → ℝ} {c d : ℝ} (hf : ContinuousOn f (Icc c d))
    (h : ∀ s ∈ Icc c d, Real.cos (f s) = 1) {s s' : ℝ} (hs : s ∈ Icc c d)
    (hs' : s' ∈ Icc c d) : f s = f s' := by
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have key : ∀ s ∈ Icc c d, ∀ s' ∈ Icc c d, ¬ f s < f s' := by
    intro s hs s' hs' hlt
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 (h s hs)
    obtain ⟨m', hm'⟩ := (Real.cos_eq_one_iff _).1 (h s' hs')
    have hmm : m < m' := by
      by_contra hcon
      have h1 : (m' : ℝ) ≤ m := by exact_mod_cast not_lt.1 hcon
      have h2 : f s' ≤ f s := by
        rw [← hm, ← hm']
        exact mul_le_mul_of_nonneg_right h1 hπ.le
      linarith
    have hmm' : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hmm
    have hsub : uIcc s s' ⊆ Icc c d := uIcc_subset_Icc hs hs'
    have hmem : f s + Real.pi ∈ uIcc (f s) (f s') := by
      rw [uIcc_of_le hlt.le]
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      rw [← hm, ← hm']
      nlinarith [Real.pi_pos]
    obtain ⟨r, hr, hfr⟩ := intermediate_value_uIcc (hf.mono hsub) hmem
    have h1 := h r (hsub hr)
    rw [hfr, Real.cos_add_pi, h s hs] at h1
    norm_num at h1
  exact le_antisymm (not_lt.1 (key s' hs' s hs)) (not_lt.1 (key s hs s' hs'))


/-- **Turning a field onto a turned normal field.**  Along `[a, b]` let `W` be normal
to `T` and `V` nowhere a multiple of `T`; let `V` be a multiple of `W` by a factor in `(0, 1]`
on the end pieces `[a, a + δ₁]` and `[b - δ₂, b]`, and equal to `W` on the shorter end pieces
`[a, a + ε₁]` and `[b - ε₂, b]`.  Then there are an integer `K` and a smooth positive function
`R`, at most `1` outside `(a + δ₁, b - δ₂)` and with `V = R • W` on the end pieces, such that
for every smooth angle `φ₁` which vanishes on the first end piece and is `2πK` on the last one
there is a smooth family of fields `VF u` with `VF 0 = V` along `[a, b]`, with `VF 1` the field
`W` turned by `φ₁` about `T` and stretched by `R`, with `VF u = V` on the end pieces, and
transverse to `T` along `[a, b]`. -/
theorem exists_normalRot_family {T W V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hT : ContDiff ℝ ∞ T) (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V)
    (hT0 : ∀ s, T s ≠ 0) (hW0 : ∀ s, W s ≠ 0) {a b δ₁ δ₂ ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hεδ₁ : ε₁ ≤ δ₁) (hεδ₂ : ε₂ ≤ δ₂) (hab : a + δ₁ ≤ b - δ₂)
    (hWT : ∀ s ∈ Icc a b, ⟪W s, T s⟫_ℝ = 0)
    (hVT : ∀ s ∈ Icc a b, ∀ c : ℝ, V s ≠ c • T s)
    (hVa : ∀ s ∈ Icc a (a + δ₁), ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ V s = p • W s)
    (hVb : ∀ s ∈ Icc (b - δ₂) b, ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ V s = p • W s)
    (hVa1 : ∀ s ∈ Icc a (a + ε₁), V s = W s) (hVb1 : ∀ s ∈ Icc (b - ε₂) b, V s = W s) :
    ∃ (K : ℤ) (R : ℝ → ℝ), ContDiff ℝ ∞ R ∧ (∀ s, 0 < R s) ∧
      (∀ s, s ≤ a + δ₁ ∨ b - δ₂ ≤ s → R s ≤ 1) ∧
      (∀ s ∈ Icc a (a + δ₁), V s = R s • W s) ∧ (∀ s ∈ Icc (b - δ₂) b, V s = R s • W s) ∧
      ∀ φ₁ : ℝ → ℝ, ContDiff ℝ ∞ φ₁ → (∀ s ∈ Icc a (a + δ₁), φ₁ s = 0) →
        (∀ s ∈ Icc (b - δ₂) b, φ₁ s = 2 * Real.pi * K) →
        ∃ VF : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
          (ContDiff ℝ ∞ fun q : ℝ × ℝ => VF q.1 q.2) ∧
          (∀ s ∈ Icc a b, VF 0 s = V s) ∧
          (∀ s, VF 1 s = R s • normalRot (T s) (W s) (φ₁ s)) ∧
          (∀ u, ∀ s ∈ Icc a (a + δ₁), VF u s = V s) ∧
          (∀ u, ∀ s ∈ Icc (b - δ₂) b, VF u s = V s) ∧
          ∀ u, ∀ s ∈ Icc a b, ∀ x y : ℝ, x • T s + y • VF u s = 0 → x = 0 ∧ y = 0 := by
  have hδ₁ : 0 < δ₁ := hε₁.trans_le hεδ₁
  have hδ₂ : 0 < δ₂ := hε₂.trans_le hεδ₂
  have hTT : ∀ s, ⟪T s, T s⟫_ℝ ≠ 0 := fun s => inner_self_ne_zero.2 (hT0 s)
  have hWW : ∀ s, 0 < ⟪W s, W s⟫_ℝ := fun s => real_inner_self_pos.2 (hW0 s)
  have hsa : ∀ s ∈ Icc a (a + δ₁), s ∈ Icc a b := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hsb : ∀ s ∈ Icc (b - δ₂) b, s ∈ Icc a b := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hamem : a ∈ Icc a (a + δ₁) := ⟨le_rfl, by linarith⟩
  have hbmem : b ∈ Icc (b - δ₂) b := ⟨by linarith, le_rfl⟩
  -- the quarter turn of `W` and the coordinates of `V` in the frame `T`, `W`, `N`
  obtain ⟨N, hN⟩ : ∃ N : ℝ → EuclideanSpace ℝ (Fin 3),
      N = fun s => normalQuarter (T s) (W s) := ⟨_, rfl⟩
  have hNs : ContDiff ℝ ∞ N := by
    rw [hN]
    exact contDiff_normalQuarter hT hW hT0
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun s => ⟪V s, W s⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, y = fun s => ⟪V s, N s⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al : ℝ → ℝ, al = fun s => ⟪V s, T s⟫_ℝ / ⟪T s, T s⟫_ℝ := ⟨_, rfl⟩
  have hxs : ContDiff ℝ ∞ x := by
    rw [hx]
    exact hV.inner ℝ hW
  have hys : ContDiff ℝ ∞ y := by
    rw [hy]
    exact hV.inner ℝ hNs
  have hals : ContDiff ℝ ∞ al := by
    rw [hal]
    exact (hV.inner ℝ hT).div (hT.inner ℝ hT) hTT
  have hdec : ∀ s ∈ Icc a b, V s = al s • T s + (x s / ⟪W s, W s⟫_ℝ) • W s +
      (y s / ⟪W s, W s⟫_ℝ) • N s := by
    intro s hs
    rw [hal, hx, hy, hN]
    exact eq_smul_add_smul_add_smul_normalQuarter (hT0 s) (hW0 s) (hWT s hs) (V s)
  have hxy : ∀ s ∈ Icc a b, 0 < x s ^ 2 + y s ^ 2 := by
    intro s hs
    by_contra hcon
    have h0 : x s ^ 2 + y s ^ 2 ≤ 0 := not_lt.1 hcon
    have hx0 : x s = 0 := by
      have h1 : x s ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (y s)]) (sq_nonneg _)
      exact (pow_eq_zero_iff (by norm_num)).1 h1
    have hy0 : y s = 0 := by
      have h1 : y s ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (x s)]) (sq_nonneg _)
      exact (pow_eq_zero_iff (by norm_num)).1 h1
    refine hVT s hs (al s) ?_
    have h1 := hdec s hs
    rw [hx0, hy0, zero_div, zero_smul, zero_smul, add_zero, add_zero] at h1
    exact h1
  -- where `V` is a positive multiple of `W`
  have hend : ∀ s ∈ Icc a b, ∀ p : ℝ, 0 < p → V s = p • W s →
      x s = p * ⟪W s, W s⟫_ℝ ∧ y s = 0 ∧ al s = 0 := by
    intro s hs p hp hVp
    refine ⟨?_, ?_, ?_⟩
    · rw [hx]
      simp only
      rw [hVp, real_inner_smul_left]
    · rw [hy, hN]
      simp only
      rw [hVp, real_inner_smul_left, real_inner_comm, inner_normalQuarter_right, mul_zero]
    · rw [hal]
      simp only
      rw [hVp, real_inner_smul_left, hWT s hs, mul_zero, zero_div]
  -- the cut-off
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → ℝ, ν = fun s => Real.smoothTransition (3 / ε₁ * (s - a) - 1) *
      Real.smoothTransition (3 / ε₂ * (b - s) - 1) := ⟨_, rfl⟩
  have hνs : ContDiff ℝ ∞ ν := by
    rw [hν]
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hν01 : ∀ s, 0 ≤ ν s ∧ ν s ≤ 1 := by
    intro s
    rw [hν]
    simp only
    have h1 := Real.smoothTransition.nonneg (3 / ε₁ * (s - a) - 1)
    have h2 := Real.smoothTransition.le_one (3 / ε₁ * (s - a) - 1)
    have h3 := Real.smoothTransition.nonneg (3 / ε₂ * (b - s) - 1)
    have h4 := Real.smoothTransition.le_one (3 / ε₂ * (b - s) - 1)
    exact ⟨mul_nonneg h1 h3, by nlinarith⟩
  have hνout : ∀ s, s ∉ Icc a b → ν s = 0 := by
    intro s hs
    rw [hν]
    simp only
    rcases lt_or_ge s a with h | h
    · have h1 : 3 / ε₁ * (s - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · have hb : b < s := by
        by_contra hb
        exact hs ⟨h, not_lt.1 hb⟩
      have h1 : 3 / ε₂ * (b - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      rw [Real.smoothTransition.zero_of_nonpos (x := 3 / ε₂ * (b - s) - 1) (by linarith),
        mul_zero]
  have hνa : ν a = 0 := by
    rw [hν]
    simp only
    rw [sub_self, mul_zero, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]
  have hνmid : ∀ s, a + ε₁ ≤ s → s ≤ b - ε₂ → ν s = 1 := by
    intro s h1 h2
    rw [hν]
    simp only
    have e1 : 1 ≤ 3 / ε₁ * (s - a) - 1 := by
      have h3 : 3 / ε₁ * ε₁ ≤ 3 / ε₁ * (s - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [div_mul_cancel₀ _ hε₁.ne'] at h3
      linarith
    have e2 : 1 ≤ 3 / ε₂ * (b - s) - 1 := by
      have h3 : 3 / ε₂ * ε₂ ≤ 3 / ε₂ * (b - s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [div_mul_cancel₀ _ hε₂.ne'] at h3
      linarith
    rw [Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2, mul_one]
  -- where `V` is `W`
  have hend1 : ∀ s ∈ Icc a b, (s ≤ a + ε₁ ∨ b - ε₂ ≤ s) →
      x s = ⟪W s, W s⟫_ℝ ∧ y s = 0 := by
    intro s hs hcase
    have hVW : V s = (1 : ℝ) • W s := by
      rw [one_smul]
      rcases hcase with h | h
      · exact hVa1 s ⟨hs.1, h⟩
      · exact hVb1 s ⟨h, hs.2⟩
    obtain ⟨h1, h2, -⟩ := hend s hs 1 one_pos hVW
    rw [one_mul] at h1
    exact ⟨h1, h2⟩
  -- the width factor
  have hrad : ∀ s, 0 < ν s * ((x s ^ 2 + y s ^ 2) / ⟪W s, W s⟫_ℝ ^ 2) + (1 - ν s) := by
    intro s
    obtain ⟨h0, h1⟩ := hν01 s
    by_cases hs : s ∈ Icc a b
    · have h2 : 0 < (x s ^ 2 + y s ^ 2) / ⟪W s, W s⟫_ℝ ^ 2 :=
        div_pos (hxy s hs) (pow_pos (hWW s) 2)
      rcases le_or_gt (ν s) (1 / 2) with h | h
      · have := mul_nonneg h0 h2.le
        linarith
      · have := mul_pos (by linarith : 0 < ν s) h2
        linarith
    · rw [hνout s hs]
      norm_num
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun s =>
      Real.sqrt (ν s * ((x s ^ 2 + y s ^ 2) / ⟪W s, W s⟫_ℝ ^ 2) + (1 - ν s)) := ⟨_, rfl⟩
  have hRs : ContDiff ℝ ∞ R := by
    rw [hR]
    refine ContDiff.sqrt ?_ (fun s => (hrad s).ne')
    exact (hνs.mul (((hxs.pow 2).add (hys.pow 2)).div ((hW.inner ℝ hW).pow 2)
      (fun s => (pow_pos (hWW s) 2).ne'))).add (contDiff_const.sub hνs)
  have hRpos : ∀ s, 0 < R s := fun s => by
    rw [hR]
    exact Real.sqrt_pos.2 (hrad s)
  have hRab : ∀ s ∈ Icc a b, R s = Real.sqrt (x s ^ 2 + y s ^ 2) / ⟪W s, W s⟫_ℝ := by
    intro s hs
    rw [hR]
    simp only
    by_cases hcase : s ≤ a + ε₁ ∨ b - ε₂ ≤ s
    · obtain ⟨h1, h2⟩ := hend1 s hs hcase
      have h3 : (⟪W s, W s⟫_ℝ ^ 2 + 0 ^ 2) / ⟪W s, W s⟫_ℝ ^ 2 = 1 := by
        rw [zero_pow (by norm_num), add_zero, div_self (pow_pos (hWW s) 2).ne']
      have h4 : ν s * 1 + (1 - ν s) = 1 := by ring
      have h5 : ⟪W s, W s⟫_ℝ ^ 2 + 0 ^ 2 = ⟪W s, W s⟫_ℝ ^ 2 := by ring
      rw [h1, h2, h3, h4, h5, Real.sqrt_one, Real.sqrt_sq (hWW s).le, div_self (hWW s).ne']
    · rw [not_or, not_le, not_le] at hcase
      rw [hνmid s hcase.1.le hcase.2.le, one_mul, sub_self, add_zero,
        Real.sqrt_div (by positivity), Real.sqrt_sq (hWW s).le]
  have hRend : ∀ s ∈ Icc a b, ∀ p : ℝ, 0 < p → V s = p • W s → R s = p := by
    intro s hs p hp hVp
    obtain ⟨h1, h2, -⟩ := hend s hs p hp hVp
    rw [hRab s hs, h1, h2]
    have h3 : (p * ⟪W s, W s⟫_ℝ) ^ 2 + 0 ^ 2 = (p * ⟪W s, W s⟫_ℝ) ^ 2 := by ring
    rw [h3, Real.sqrt_sq (mul_pos hp (hWW s)).le, mul_div_assoc, div_self (hWW s).ne', mul_one]
  have hRle : ∀ s, s ≤ a + δ₁ ∨ b - δ₂ ≤ s → R s ≤ 1 := by
    intro s hcase
    by_cases hs : s ∈ Icc a b
    · have hp : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ V s = p • W s := by
        rcases hcase with h | h
        · exact hVa s ⟨hs.1, h⟩
        · exact hVb s ⟨h, hs.2⟩
      obtain ⟨p, hp, hp1, hVp⟩ := hp
      rw [hRend s hs p hp hVp]
      exact hp1
    · rw [hR]
      simp only
      rw [hνout s hs, zero_mul, zero_add, sub_zero, Real.sqrt_one]
  -- the complex function whose argument is the angle
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun s => ν s * x s + (1 - ν s) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ, B = fun s => ν s * y s := ⟨_, rfl⟩
  have hAs : ContDiff ℝ ∞ A := by
    rw [hA]
    exact (hνs.mul hxs).add (contDiff_const.sub hνs)
  have hBs : ContDiff ℝ ∞ B := by
    rw [hB]
    exact hνs.mul hys
  have hABend : ∀ s, 0 < x s → y s = 0 → 0 < A s ∧ B s = 0 := by
    intro s hxp hy0
    obtain ⟨h0, h1⟩ := hν01 s
    refine ⟨?_, ?_⟩
    · rw [hA]
      simp only
      rcases le_or_gt (ν s) (1 / 2) with h | h
      · have := mul_nonneg h0 hxp.le
        linarith
      · have := mul_pos (by linarith : 0 < ν s) hxp
        linarith
    · rw [hB]
      simp only
      rw [hy0, mul_zero]
  have hABmid : ∀ s, a + ε₁ ≤ s → s ≤ b - ε₂ → A s = x s ∧ B s = y s := by
    intro s h1 h2
    have hν1 := hνmid s h1 h2
    refine ⟨?_, ?_⟩
    · rw [hA]
      simp only
      rw [hν1]
      ring
    · rw [hB]
      simp only
      rw [hν1, one_mul]
  -- on the end pieces the two coordinates are a positive number and zero
  have hxyend : ∀ s ∈ Icc a b, (s ≤ a + δ₁ ∨ b - δ₂ ≤ s) → 0 < x s ∧ y s = 0 ∧ al s = 0 := by
    intro s hs hcase
    have hp : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ V s = p • W s := by
      rcases hcase with h | h
      · exact hVa s ⟨hs.1, h⟩
      · exact hVb s ⟨h, hs.2⟩
    obtain ⟨p, hp, -, hVp⟩ := hp
    obtain ⟨h1, h2, h3⟩ := hend s hs p hp hVp
    exact ⟨by rw [h1]; exact mul_pos hp (hWW s), h2, h3⟩
  have hAB : ∀ s, 0 < A s ^ 2 + B s ^ 2 := by
    intro s
    by_cases hs : s ∈ Icc a b
    · by_cases hcase : s ≤ a + δ₁ ∨ b - δ₂ ≤ s
      · obtain ⟨h1, h2, -⟩ := hxyend s hs hcase
        obtain ⟨h3, h4⟩ := hABend s h1 h2
        rw [h4]
        positivity
      · rw [not_or, not_le, not_le] at hcase
        obtain ⟨h1, h2⟩ := hABmid s (by linarith [hcase.1]) (by linarith [hcase.2])
        rw [h1, h2]
        exact hxy s hs
    · have hν0 := hνout s hs
      have h1 : A s = 1 := by
        rw [hA]
        simp only
        rw [hν0]
        ring
      have h2 : B s = 0 := by
        rw [hB]
        simp only
        rw [hν0, zero_mul]
      rw [h1, h2]
      norm_num
  have hzs : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((A p.1 : ℝ) : ℂ) + ((B p.1 : ℝ) : ℂ) * Complex.I := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((A p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hAs.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((B p.1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hBs.comp contDiff_fst)
    exact h1.add (h2.mul contDiff_const)
  have hz0 : ∀ p : ℝ × ℝ, ((A p.1 : ℝ) : ℂ) + ((B p.1 : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro p hp
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    simp at hre him
    have h1 := hAB p.1
    rw [hre, him] at h1
    norm_num at h1
  obtain ⟨θ, hθs, hθ⟩ := Skein.exists_contDiff_coe_circleExp_eq_smul hzs hz0
  have hρ : ∀ s, 0 < Real.sqrt (A s ^ 2 + B s ^ 2) := fun s => Real.sqrt_pos.2 (hAB s)
  have hθ' : ∀ s, (Circle.exp (θ (s, 0)) : ℂ) = ‖((A s : ℝ) : ℂ) + ((B s : ℝ) : ℂ) * Complex.I‖⁻¹ •
      (((A s : ℝ) : ℂ) + ((B s : ℝ) : ℂ) * Complex.I) := fun s => hθ (s, 0)
  have hcosθ : ∀ s, Real.cos (θ (s, 0)) = A s / Real.sqrt (A s ^ 2 + B s ^ 2) := by
    intro s
    have hre : (((A s : ℝ) : ℂ) + ((B s : ℝ) : ℂ) * Complex.I).re = A s := by simp
    have h := congrArg Complex.re (hθ' s)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.smul_re, smul_eq_mul,
      Complex.norm_add_mul_I, hre] at h
    rw [h, inv_mul_eq_div]
  have hsinθ : ∀ s, Real.sin (θ (s, 0)) = B s / Real.sqrt (A s ^ 2 + B s ^ 2) := by
    intro s
    have him : (((A s : ℝ) : ℂ) + ((B s : ℝ) : ℂ) * Complex.I).im = B s := by simp
    have h := congrArg Complex.im (hθ' s)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.smul_im, smul_eq_mul,
      Complex.norm_add_mul_I, him] at h
    rw [h, inv_mul_eq_div]
  -- the angle, normalised at `a`
  have hA1 : A a = 1 := by
    rw [hA]
    simp only
    rw [hνa]
    ring
  have hB0 : B a = 0 := by
    rw [hB]
    simp only
    rw [hνa, zero_mul]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = θ (a, 0) := by
    refine (Real.cos_eq_one_iff _).1 ?_
    rw [hcosθ a, hA1, hB0]
    norm_num
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun s => θ (s, 0) - m * (2 * Real.pi) := ⟨_, rfl⟩
  have hφs : ContDiff ℝ ∞ φ := by
    rw [hφ]
    exact (hθs.comp (contDiff_id.prodMk contDiff_const)).sub contDiff_const
  have hφa : φ a = 0 := by
    rw [hφ]
    simp only
    rw [hm, sub_self]
  have hcosφ : ∀ s, Real.cos (φ s) = A s / Real.sqrt (A s ^ 2 + B s ^ 2) := by
    intro s
    rw [hφ]
    simp only
    rw [Real.cos_sub_int_mul_two_pi, hcosθ]
  have hsinφ : ∀ s, Real.sin (φ s) = B s / Real.sqrt (A s ^ 2 + B s ^ 2) := by
    intro s
    rw [hφ]
    simp only
    rw [Real.sin_sub_int_mul_two_pi, hsinθ]
  -- on the end pieces the angle is a whole number of full turns
  have hcos1 : ∀ s ∈ Icc a b, (s ≤ a + δ₁ ∨ b - δ₂ ≤ s) → Real.cos (φ s) = 1 := by
    intro s hs hcase
    obtain ⟨h1, h2, -⟩ := hxyend s hs hcase
    obtain ⟨h3, h4⟩ := hABend s h1 h2
    have h5 : A s ^ 2 + B s ^ 2 = A s ^ 2 := by
      rw [h4]
      ring
    rw [hcosφ, h5, Real.sqrt_sq h3.le, div_self h3.ne']
  have hφentry : ∀ s ∈ Icc a (a + δ₁), φ s = 0 := by
    intro s hs
    rw [← hφa]
    exact eq_of_continuousOn_of_cos_eq_one hφs.continuous.continuousOn
      (fun r hr => hcos1 r (hsa r hr) (Or.inl hr.2)) hs hamem
  obtain ⟨K, hK⟩ : ∃ K : ℤ, (K : ℝ) * (2 * Real.pi) = φ b :=
    (Real.cos_eq_one_iff _).1 (hcos1 b (hsb b hbmem) (Or.inr hbmem.1))
  have hφexit : ∀ s ∈ Icc (b - δ₂) b, φ s = 2 * Real.pi * K := by
    intro s hs
    rw [mul_comm, hK]
    exact eq_of_continuousOn_of_cos_eq_one hφs.continuous.continuousOn
      (fun r hr => hcos1 r (hsb r hr) (Or.inr hr.1)) hs hbmem
  -- the field `V` in polar form along the interval
  have hpolar : ∀ s ∈ Icc a b,
      V s = al s • T s + R s • normalRot (T s) (W s) (φ s) := by
    intro s hs
    have hsq : 0 < Real.sqrt (x s ^ 2 + y s ^ 2) := Real.sqrt_pos.2 (hxy s hs)
    have hcs : Real.cos (φ s) = x s / Real.sqrt (x s ^ 2 + y s ^ 2) ∧
        Real.sin (φ s) = y s / Real.sqrt (x s ^ 2 + y s ^ 2) := by
      by_cases hcase : s ≤ a + δ₁ ∨ b - δ₂ ≤ s
      · obtain ⟨h1, h2, -⟩ := hxyend s hs hcase
        obtain ⟨h3, h4⟩ := hABend s h1 h2
        have h5 : x s ^ 2 + y s ^ 2 = x s ^ 2 := by
          rw [h2]
          ring
        rw [hcos1 s hs hcase, hsinφ, h4, h5, Real.sqrt_sq h1.le, div_self h1.ne', h2, zero_div,
          zero_div]
        exact ⟨rfl, rfl⟩
      · rw [not_or, not_le, not_le] at hcase
        obtain ⟨h1, h2⟩ := hABmid s (by linarith [hcase.1]) (by linarith [hcase.2])
        rw [hcosφ, hsinφ, h1, h2]
        exact ⟨rfl, rfl⟩
    have e1 : R s * Real.cos (φ s) = x s / ⟪W s, W s⟫_ℝ := by
      rw [hRab s hs, hcs.1]
      field_simp
    have e2 : R s * Real.sin (φ s) = y s / ⟪W s, W s⟫_ℝ := by
      rw [hRab s hs, hcs.2]
      field_simp
    have h1 := hdec s hs
    rw [normalRot, smul_add, smul_smul, smul_smul, e1, e2, ← add_assoc]
    rw [hN] at h1
    exact h1
  refine ⟨K, R, hRs, hRpos, hRle, fun s hs => ?_, fun s hs => ?_,
    fun φ₁ hφ₁ hφ₁a hφ₁b => ?_⟩
  · obtain ⟨p, hp, -, hVp⟩ := hVa s hs
    rw [hRend s (hsa s hs) p hp hVp]
    exact hVp
  · obtain ⟨p, hp, -, hVp⟩ := hVb s hs
    rw [hRend s (hsb s hs) p hp hVp]
    exact hVp
  · -- the family: slide the angle and the multiple of `T`
    have hendV : ∀ s ∈ Icc a b, (s ≤ a + δ₁ ∨ b - δ₂ ≤ s) → φ₁ s = φ s → ∀ u : ℝ,
        ((1 - u) * al s) • T s + R s • normalRot (T s) (W s) (φ s + u * (φ₁ s - φ s)) =
          V s := by
      intro s hs hcase hφeq u
      obtain ⟨-, -, h3⟩ := hxyend s hs hcase
      have h := hpolar s hs
      rw [h3, zero_smul, zero_add] at h
      rw [hφeq, sub_self, mul_zero, add_zero, h3, mul_zero, zero_smul, zero_add]
      exact h.symm
    refine ⟨fun u s => ((1 - u) * al s) • T s +
        R s • normalRot (T s) (W s) (φ s + u * (φ₁ s - φ s)), ?_, fun s hs => ?_, fun s => ?_,
      fun u s hs => ?_, fun u s hs => ?_, fun u s hs x' y' h => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 - q.1) * al q.2) • T q.2 :=
        ((contDiff_const.sub contDiff_fst).mul (hals.comp contDiff_snd)).smul
          (hT.comp contDiff_snd)
      have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
          R q.2 • normalRot (T q.2) (W q.2) (φ q.2 + q.1 * (φ₁ q.2 - φ q.2)) :=
        (hRs.comp contDiff_snd).smul (contDiff_normalRot (hT.comp contDiff_snd)
          (hW.comp contDiff_snd) ((hφs.comp contDiff_snd).add
            (contDiff_fst.mul ((hφ₁.comp contDiff_snd).sub (hφs.comp contDiff_snd))))
          (fun q => hT0 q.2))
      exact h1.add h2
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact (hpolar s hs).symm
    · simp only [sub_self, zero_mul, zero_smul, zero_add, one_mul, add_sub_cancel]
    · exact hendV s (hsa s hs) (Or.inl hs.2) (by rw [hφ₁a s hs, hφentry s hs]) u
    · exact hendV s (hsb s hs) (Or.inr hs.1) (by rw [hφ₁b s hs, hφexit s hs]) u
    · simp only at h
      by_cases hy' : y' = 0
      · rw [hy', zero_smul, add_zero] at h
        exact ⟨(smul_eq_zero.1 h).resolve_right (hT0 s), hy'⟩
      · exfalso
        refine normalRot_ne_smul (hT0 s) (hWT s hs) (hW0 s) (φ s + u * (φ₁ s - φ s))
          (-(x' + y' * ((1 - u) * al s)) / (y' * R s)) ?_
        have h1 : (y' * R s) • normalRot (T s) (W s) (φ s + u * (φ₁ s - φ s)) =
            (-(x' + y' * ((1 - u) * al s))) • T s := by
          have h2 : (y' * R s) • normalRot (T s) (W s) (φ s + u * (φ₁ s - φ s)) +
              (x' + y' * ((1 - u) * al s)) • T s = 0 := by
            rw [← h]
            module
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left h2
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul,
          inv_mul_cancel₀ (mul_ne_zero hy' (hRpos s).ne'), one_smul]

end Knot
