import Canon.Lemmas.StateIntegral.CutPlaneForm

/-!
# The state integral as a sum over the saddles of any generic band

For `A + B` odd no root of `g = 1` lies on `[1, ∞)`, so the closed form times the state sum is
defined at every saddle and does not change under `w ↦ w + i / s`. Hence the evaluation by
saddles holds for the band at any generic height `h`, and its summands take an explicit form
through the Rogers dilogarithm and the full cyclic dilogarithms. Each carries the factor
`exp (-j (X + iπ (2 (M + N) + 1)) / (2MN))` with `2πi j = B log (1 - e ^ X) - A (X - iπ)`, which
is `1` exactly when the principal logarithm of `1 - e ^ X` fits the lift `X`.

## Main results

* `StateIntegral.leftIntegrand_mul_bandSum_add`: invariance at a saddle.
* `StateIntegral.value_eq_finsum_saddles_generic`: the evaluation in any generic band.
* `StateIntegral.value_eq_finsum_rogers`: its explicit form.
-/

noncomputable section

open Complex MeasureTheory

namespace StateIntegral

variable {A B M N : ℕ} {P Q : ℤ} {s h h' : ℝ} {w X : ℂ}

/-- For `A + B` odd the roots of `g = 1` avoid the ray `[1, ∞)`. -/
theorem one_sub_mem_slitPlane_of_gluingFunction_eq_one (hB : 0 < B) (hodd : Odd (A + B)) {z : ℂ}
    (hg : gluingFunction A B z = 1) : 1 - z ∈ slitPlane := by
  by_contra hc
  simp only [mem_slitPlane_iff, not_or, not_lt, not_ne_iff, sub_re, sub_im, one_re, one_im,
    zero_sub, neg_eq_zero] at hc
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, Complex.ext (by simp) (by simp [hc.2])⟩
  have hr : 1 < r := lt_of_le_of_ne (by simpa using hc.1) fun e =>
    ne_one_of_gluingFunction_eq_one hB hg (by simp [← e])
  have he : (-r) ^ A = (1 - r) ^ B := by
    exact_mod_cast pow_eq_of_gluingFunction_eq_one hB hg
  have hprod : 0 < (-r) ^ A * (1 - r) ^ B := by
    rw [← he]
    exact mul_self_pos.2 (pow_ne_zero _ (by linarith))
  rw [show (-r) ^ A * (1 - r) ^ B = (-1 : ℝ) ^ (A + B) * (r ^ A * (r - 1) ^ B) by
    rw [neg_pow, show (1 : ℝ) - r = -(r - 1) by ring, neg_pow (r - 1), pow_add]; ring,
    hodd.neg_one_pow] at hprod
  nlinarith [mul_pos (pow_pos (show 0 < r by linarith) A) (pow_pos (sub_pos.2 hr) B)]

/-- The left closed form times the state sum does not change under `w ↦ w + i / s` at a root of
`g = 1`. -/
theorem leftIntegrand_mul_bandSum_add (hB : 0 < B) (hodd : Odd (A + B)) (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1) (hs : s ≠ 0)
    (hg : gluingFunction A B (exp (2 * Real.pi * s * w)) = 1) :
    leftIntegrand A B M N (2 * Real.pi * s * (w + I / s)) * bandSum A B M N P Q s (w + I / s) =
      leftIntegrand A B M N (2 * Real.pi * s * w) * bandSum A B M N P Q s w := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hshift := stateSum_shift (A := A) (B := B) hM hN hMN hPQ
    (x := exp (2 * Real.pi * s * w / N)) (y := exp (2 * Real.pi * s * w / M)) (exp_ne_zero _)
    (exp_ne_zero _) (by rw [bandVar_pow hN, bandVar_pow hM])
    (by rw [bandVar_pow hN]; exact ne_one_of_gluingFunction_eq_one hB hg)
  rw [bandVar_pow hN, hg, sub_self, add_zero] at hshift
  have hPQ' : (N : ℤ) * Q + M * P = 1 := by linarith
  rw [show 2 * (Real.pi : ℂ) * s * (w + I / s) = 2 * Real.pi * s * w + 2 * Real.pi * I by
      field_simp,
    leftIntegrand_add_two_pi_I_of_mem_slitPlane hM hN hMN hPQ
      (one_sub_mem_slitPlane_of_gluingFunction_eq_one hB hodd hg),
    bandSum, bandVar_add hN hPQ hs, bandVar_add hM hPQ' hs, bandSum, ← hshift]
  ring

/-- The value `exp (2πsw)` after a translation by a multiple of `i / s`. -/
theorem bandExp_add_int (hs : s ≠ 0) (w : ℂ) (n : ℤ) :
    exp (2 * Real.pi * s * (w + n * (I / s))) = exp (2 * Real.pi * s * w) := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  field_simp

/-- A function on the roots of `g = 1` that is invariant under `w ↦ w + i / s` is invariant
under all its multiples. -/
theorem eq_of_periodic_on_roots {f : ℂ → ℂ} (hs : s ≠ 0)
    (hper : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 → f (v + I / s) = f v)
    (hg : gluingFunction A B (exp (2 * Real.pi * s * w)) = 1) (n : ℤ) :
    f (w + n * (I / s)) = f w := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, ← hper (w + ((i : ℤ) : ℂ) * (I / s)) (by rwa [bandExp_add_int hs])]
    push_cast
    ring_nf
  | pred i ih =>
    rw [← ih, ← hper (w + ((-(i : ℤ) - 1 : ℤ) : ℂ) * (I / s)) (by rwa [bandExp_add_int hs])]
    push_cast
    ring_nf

/-- Sums of an invariant function over the saddles of two generic bands agree. -/
theorem finsum_saddles_eq_finsum_saddles {f : ℂ → ℂ} (hs : 0 < s)
    (hper : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 → f (v + I / s) = f v)
    (hgen : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 →
      ∀ n : ℤ, s * v.im - h ≠ n)
    (hgen' : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 →
      ∀ n : ℤ, s * v.im - h' ≠ n) :
    ∑ᶠ v ∈ saddles A B s h, f v = ∑ᶠ v ∈ saddles A B s h', f v := by
  have him : ∀ (v : ℂ) (n : ℤ), s * (v + n * (I / s)).im = s * v.im + n := fun v n => by
    simp [div_ofReal_im]
    field_simp
  have hband : ∀ {g : ℝ} {v : ℂ}, gluingFunction A B (exp (2 * Real.pi * s * v)) = 1 →
      (∀ n : ℤ, s * v.im - g ≠ n) →
      v + ((-⌊s * v.im - g⌋ : ℤ) : ℂ) * (I / s) ∈ saddles A B s g := by
    intro g v hv hg'
    refine ⟨by rwa [bandExp_add_int hs.ne'], ?_⟩
    rw [him, Int.cast_neg]
    have h1 := (Int.floor_le (s * v.im - g)).lt_of_ne (hg' _).symm
    have h2 := Int.lt_floor_add_one (s * v.im - g)
    constructor <;> linarith
  refine finsum_mem_eq_of_bijOn
    (fun v => v + ((-⌊s * v.im - h'⌋ : ℤ) : ℂ) * (I / s)) ⟨?_, ?_, ?_⟩ fun v hv => ?_
  · exact fun v hv => hband hv.1 (hgen' v hv.1)
  · intro u hu v hv he
    have he' := congrArg (fun t => exp (2 * Real.pi * s * t)) he
    simp only [bandExp_add_int hs.ne'] at he'
    refine eq_of_exp_eq_of_abs_im_lt hs.ne' he' (abs_lt.2 ⟨?_, ?_⟩) <;>
      linarith [hu.2.1, hu.2.2, hv.2.1, hv.2.2]
  · intro v hv
    have hmem := hband hv.1 (hgen v hv.1)
    refine ⟨_, hmem, eq_of_exp_eq_of_abs_im_lt hs.ne' ?_ (abs_lt.2 ?_)⟩
    · simp only [bandExp_add_int hs.ne']
    · have h1 := hband hmem.1 (hgen' _ hmem.1)
      constructor <;> linarith [h1.2.1, h1.2.2, hv.2.1, hv.2.2]
  · exact (eq_of_periodic_on_roots hs.ne' hper hv.1 _).symm

/-- The band with lower edge `s Im w = -1/2` is generic. -/
theorem saddle_im_sub_neg_half_ne (hA : 0 < A) (hAB : A < B) (hs : s ≠ 0)
    (hg : gluingFunction A B (exp (2 * Real.pi * s * w)) = 1) (n : ℤ) :
    s * w.im - -(1 / 2) ≠ n := by
  intro hn
  refine gluingFunction_ne_one_of_im_eq hA hAB (w := w + ((-n : ℤ) : ℂ) * (I / s)) ?_
    (by rwa [bandExp_add_int hs])
  simp [div_ofReal_im]
  field_simp
  linarith

/-- **The state integral at a rational point** is the sum over the saddles of any generic band. -/
theorem value_eq_finsum_saddles_generic (hA : 0 < A) (hAB : A < B) (hodd : Odd (A + B))
    (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1)
    (hgen : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * ratS M N * v)) = 1 →
      ∀ n : ℤ, ratS M N * v.im - h ≠ n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (ratB M N + (ratB M N)⁻¹) / 2) :
    value A B (ratB M N) ε = (I * (ratS M N : ℂ))⁻¹ *
      ∑ᶠ v ∈ saddles A B (ratS M N) h,
        leftIntegrand A B M N (2 * Real.pi * ratS M N * v) *
            bandSum A B M N P Q (ratS M N) v /
          ((A : ℂ) + B * exp (2 * Real.pi * ratS M N * v) /
            (1 - exp (2 * Real.pi * ratS M N * v))) := by
  have hs := ratS_pos hM hN
  have hB := hA.trans hAB
  rw [value_eq_finsum_saddles hA hAB hM hN hMN hPQ (h := -(1 / 2)) (by norm_num) (by norm_num)
    (fun v hv => gluingFunction_ne_one_of_im_eq hA hAB hv) hε hε']
  congr 1
  rw [finsum_saddles_eq_finsum_saddles (f := fun v =>
      leftIntegrand A B M N (2 * Real.pi * ratS M N * v) *
          bandSum A B M N P Q (ratS M N) v /
        ((A : ℂ) + B * exp (2 * Real.pi * ratS M N * v) /
          (1 - exp (2 * Real.pi * ratS M N * v))))
    hs (fun v hv => ?_) hgen fun v hv => saddle_im_sub_neg_half_ne hA hAB hs.ne' hv]
  · refine finsum_congr fun v => finsum_congr fun hv => ?_
    rw [bandIntegrand_eq_leftIntegrand hM hN hMN
      (one_sub_mem_slitPlane_of_gluingFunction_eq_one hB hodd hv.1)]
    have h1 := hv.2.1
    have h2 := hv.2.2
    rw [show (2 * (Real.pi : ℂ) * ratS M N * v).im = 2 * Real.pi * (ratS M N * v.im) by
      simp; ring, abs_lt]
    constructor <;> nlinarith [Real.pi_pos]
  · rw [bandExp_add hs.ne', leftIntegrand_mul_bandSum_add hB hodd hM hN hMN hPQ hs.ne' hv]

/-- The left closed form through the Rogers dilogarithm at `z = exp X` on the sheet of `X`, with
`2πi j = B log (1 - z) - A (X - iπ)` measuring the branch of `log (1 - z)`. -/
theorem inv_I_mul_leftIntegrand_eq (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hX : 1 - exp X ∈ slitPlane) :
    I⁻¹ * leftIntegrand A B M N X =
      exp (Real.pi * I * ((B : ℂ) + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) /
          (12 * M * N)) *
        (exp (B * I * rogersDilogAt (exp X) X / (2 * Real.pi * M * N)) *
          exp ((B : ℂ) * (2 * M + 1) * (2 * N + 1) / (4 * M * N) * log (1 - exp X)) *
          exp (-(((B : ℂ) * log (1 - exp X) - A * (X - I * Real.pi)) / (2 * Real.pi * I)) *
            (X + I * Real.pi * (2 * ((M : ℂ) + N) + 1)) / (2 * M * N)) /
          (cyclicDilogFull N (exp (X / N)) (rootOfUnity M N) ^ B *
            cyclicDilogFull M (exp (X / M)) (rootOfUnity N M) ^ B)) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [leftIntegrand, sub_eq_add_neg, exp_add, exp_nat_mul, exp_leftExponent_eq hM hN hMN hX,
    div_pow, ← exp_nat_mul, mul_pow, inv_I,
    show -I = exp (-(Real.pi / 2 * I)) by rw [exp_neg, exp_pi_div_two_mul_I, inv_I]]
  refine (show ∀ a b c p q D : ℂ, a * b * c = p * q → a * (b / D * c) = p * (q / D) from
    fun a b c p q D e => by linear_combination D⁻¹ * e) _ _ _ _ _ _ ?_
  simp only [← exp_add]
  congr 1
  rw [rogersDilogAt, bandArg]
  field_simp
  generalize log (1 - exp X) = l
  ring_nf
  linear_combination (-576 * Real.pi * I * X * A * ((M : ℂ) + N) -
    288 * Real.pi ^ 2 * A * ((M : ℂ) + N) ^ 2 * I ^ 2 +
    288 * (B * l * X - X ^ 2 * A)) * I_sq

/-- **The state integral at a rational point** in terms of the Rogers dilogarithm, the full
cyclic dilogarithms and the state sum, over the saddles of any generic band. -/
theorem value_eq_finsum_rogers (hA : 0 < A) (hAB : A < B) (hodd : Odd (A + B))
    (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) (hPQ : (M : ℤ) * P + N * Q = 1)
    (hgen : ∀ v : ℂ, gluingFunction A B (exp (2 * Real.pi * ratS M N * v)) = 1 →
      ∀ n : ℤ, ratS M N * v.im - h ≠ n)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < (ratB M N + (ratB M N)⁻¹) / 2) :
    value A B (ratB M N) ε =
      exp (Real.pi * I * ((B : ℂ) + 3 * A * ((M : ℂ) + N + 1) ^ 2 - 6 * M * N) /
          (12 * M * N)) * (ratS M N : ℂ)⁻¹ *
        ∑ᶠ v ∈ saddles A B (ratS M N) h,
          let X : ℂ := 2 * Real.pi * ratS M N * v
          exp (B * I * rogersDilogAt (exp X) X / (2 * Real.pi * M * N)) *
              exp ((B : ℂ) * (2 * M + 1) * (2 * N + 1) / (4 * M * N) * log (1 - exp X)) *
              exp (-(((B : ℂ) * log (1 - exp X) - A * (X - I * Real.pi)) / (2 * Real.pi * I)) *
                (X + I * Real.pi * (2 * ((M : ℂ) + N) + 1)) / (2 * M * N)) /
              (((A : ℂ) + B * exp X / (1 - exp X)) *
                (cyclicDilogFull N (exp (X / N)) (rootOfUnity M N) ^ B *
                  cyclicDilogFull M (exp (X / M)) (rootOfUnity N M) ^ B)) *
            stateSum A B M N P Q (exp (X / N)) (exp (X / M)) := by
  rw [value_eq_finsum_saddles_generic hA hAB hodd hM hN hMN hPQ hgen hε hε']
  have hfin := finite_saddles (h := h) hA hAB (ratS_pos hM hN).ne'
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hX := one_sub_mem_slitPlane_of_gluingFunction_eq_one (hA.trans hAB) hodd
    (hfin.mem_toFinset.1 hv).1
  set X : ℂ := 2 * Real.pi * ratS M N * v with hXdef
  have key := inv_I_mul_leftIntegrand_eq (A := A) (B := B) hM hN hMN hX
  simp only [bandSum, ← hXdef]
  generalize (A : ℂ) + B * exp X / (1 - exp X) = D
  linear_combination ((ratS M N : ℂ)⁻¹ * stateSum A B M N P Q (exp (X / N)) (exp (X / M)) /
    D) * key

end StateIntegral

end
