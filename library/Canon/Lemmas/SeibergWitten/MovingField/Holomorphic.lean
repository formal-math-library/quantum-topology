/-
The part of a solution along the vacuum is nearly holomorphic.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Bochner
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The first part is nearly holomorphic

We consider solutions of the Seiberg-Witten equations on `ℂ × ℂ` for a large field without zeros. At
a point where a solution has the expected size, the derivative of its part along the vacuum is
complex linear up to a bounded error, for the complex structure given by the field.

## Main results

* `SeibergWitten.MovingField.mul_covariantDeriv_firstPart`,
  `SeibergWitten.MovingField.covariantDeriv_secondPart`: the derivatives of the two parts of a
  spinor.
* `SeibergWitten.MovingField.exists_norm_covariantDeriv_firstPart_sub_le`: **the first part is
  nearly holomorphic**.
-/

open Complex EmbeddedContact SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

namespace SeibergWitten.MovingField

section Algebra

variable {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

private theorem ofReal_norm_sq_add (a b : ℂ) :
    ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = conj a * a + conj b * b := by
  simp [conj_mul']

/-- A real linear map in terms of its complex linear and its antilinear part. -/
private theorem apply_eq (L : ℂ × ℂ →L[ℝ] ℂ) (y : ℂ × ℂ) :
    L y = y.1 / 2 * (L (1, 0) - I * L (I, 0)) + conj y.1 / 2 * (L (1, 0) + I * L (I, 0)) +
      (y.2 / 2 * (L (0, 1) - I * L (0, I)) + conj y.2 / 2 * (L (0, 1) + I * L (0, I))) := by
  have h : y = y.1.re • ((1 : ℂ), (0 : ℂ)) + y.1.im • (I, (0 : ℂ)) + (y.2.re • ((0 : ℂ), (1 : ℂ)) +
      y.2.im • ((0 : ℂ), I)) := by
    ext <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, real_smul]
  apply Complex.ext <;> simp <;> ring

/-- How far a real linear map is from being complex linear for the structure given by the field. -/
theorem mul_apply_fieldStructure_sub (hm : conj (s p) * s p + conj (t p) * t p ≠ 0)
    (L : ℂ × ℂ →L[ℝ] ℂ) (x : ℂ × ℂ) :
    (conj (s p) * s p + conj (t p) * t p) * (L (fieldStructure s t p x) - I * L x) =
      -I * ((conj (t p) * x.1 + conj (s p) * conj x.2) *
        (s p * (L (0, 1) + I * L (0, I)) + t p * (L (1, 0) - I * L (I, 0))) +
      (conj (s p) * conj x.1 - conj (t p) * x.2) *
        (s p * (L (1, 0) + I * L (I, 0)) - t p * (L (0, 1) - I * L (0, I)))) := by
  have h1 : ((‖s p‖ ^ 2 - ‖t p‖ ^ 2 : ℝ) : ℂ) = conj (s p) * s p - conj (t p) * t p := by
    simp [conj_mul']
  have h2 : (fieldStructure s t p x).1 = I / (conj (s p) * s p + conj (t p) * t p) *
      ((conj (s p) * s p - conj (t p) * t p) * x.1 - 2 * conj (s p) * t p * conj x.2) := by
    simp only [fieldStructure, ← ofReal_norm_sq_add, ← h1]
    simp
  have h3 : (fieldStructure s t p x).2 = I / (conj (s p) * s p + conj (t p) * t p) *
      ((conj (s p) * s p - conj (t p) * t p) * x.2 + 2 * conj (s p) * t p * conj x.1) := by
    simp only [fieldStructure, ← ofReal_norm_sq_add, ← h1]
    simp
  have h4 : conj (conj (s p) * s p + conj (t p) * t p) = conj (s p) * s p + conj (t p) * t p := by
    simp [mul_comm]
  rw [apply_eq L (fieldStructure s t p x), apply_eq L x, h2, h3]
  simp only [map_mul, map_div₀, h4, map_sub, map_add, conj_I, conj_conj, map_ofNat]
  field_simp
  ring

variable (hs : DifferentiableAt ℝ s p) (ht : DifferentiableAt ℝ t p) (hα : DifferentiableAt ℝ α p)
  (hβ : DifferentiableAt ℝ β p)

include hs ht hα hβ

/-- The derivative of the part of a spinor along the vacuum. -/
theorem mul_covariantDeriv_firstPart (hm : conj (s p) * s p + conj (t p) * t p ≠ 0) (x : ℂ × ℂ) :
    (conj (s p) * s p + conj (t p) * t p) * covariantDeriv A (firstPart s t α β) p x =
      conj (s p) * covariantDeriv A α p x + conj (t p) * covariantDeriv A β p x +
        (conj (fderiv ℝ s p x) * α p + conj (fderiv ℝ t p x) * β p -
          (conj (fderiv ℝ s p x) * s p + conj (s p) * fderiv ℝ s p x +
            (conj (fderiv ℝ t p x) * t p + conj (t p) * fderiv ℝ t p x)) *
              firstPart s t α β p) := by
  have hc {η : ℂ × ℂ → ℂ} (hη : DifferentiableAt ℝ η p) :
      HasFDerivAt (fun q => conj (η q)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ η p)) p :=
    conjCLE.hasFDerivAt.comp p hη.hasFDerivAt
  have hM := ((hc hs).fun_mul hs.hasFDerivAt).fun_add ((hc ht).fun_mul ht.hasFDerivAt)
  have hN := ((hc hs).differentiableAt.fun_mul hα).fun_add ((hc ht).differentiableAt.fun_mul hβ)
  have h1 : firstPart s t α β = fun q => (conj (s q) * α q + conj (t q) * β q) /
      (conj (s q) * s q + conj (t q) * t q) := by
    funext q
    rw [firstPart, ofReal_norm_sq_add]
  have h2 : (fun q => (conj (s q) * s q + conj (t q) * t q) * firstPart s t α β q) =
      fun q => conj (s q) * α q + conj (t q) * β q := by
    funext q
    rcases eq_or_ne (conj (s q) * s q + conj (t q) * t q) 0 with h0 | h0
    · have h3 : ‖s q‖ ^ 2 + ‖t q‖ ^ 2 = 0 := by
        rw [← ofReal_norm_sq_add] at h0
        exact_mod_cast h0
      have h4 : s q = 0 ∧ t q = 0 := by
        constructor <;> rw [← norm_eq_zero] <;> nlinarith [sq_nonneg ‖s q‖, sq_nonneg ‖t q‖]
      simp [h4]
    · rw [h1]
      field_simp
  have hu : DifferentiableAt ℝ (firstPart s t α β) p := by
    simp only [h1, div_eq_mul_inv]
    exact hN.fun_mul (hM.differentiableAt.fun_inv hm)
  have h3 := covariantDeriv_mul (A := A) hM.differentiableAt hu x
  rw [h2, covariantDeriv_add ((hc hs).differentiableAt.fun_mul hα)
    ((hc ht).differentiableAt.fun_mul hβ), covariantDeriv_mul (hc hs).differentiableAt hα,
    covariantDeriv_mul (hc ht).differentiableAt hβ, hM.fderiv, (hc hs).fderiv, (hc ht).fderiv] at h3
  simp at h3
  linear_combination -h3

/-- The derivative of the part of a spinor across the vacuum. -/
theorem covariantDeriv_secondPart (x : ℂ × ℂ) :
    covariantDeriv A (secondPart s t α β) p x = s p * covariantDeriv A β p x -
      t p * covariantDeriv A α p x + (fderiv ℝ s p x * β p - fderiv ℝ t p x * α p) := by
  have h1 : secondPart s t α β = fun q => s q * β q + -t q * α q := by
    funext q
    rw [secondPart]
    ring
  rw [h1, covariantDeriv_add (hs.fun_mul hβ) (ht.fun_neg.fun_mul hα), covariantDeriv_mul hs hβ,
    covariantDeriv_mul ht.fun_neg hα, fderiv_fun_neg, neg_apply]
  ring

end Algebra

/-- **The first part is nearly holomorphic**. -/
theorem exists_norm_covariantDeriv_firstPart_sub_le (D K : ℝ) : ∃ K' : ℝ, 0 < K' ∧
    ∀ {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      1 ≤ κ → IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → p ∈ U → IsBoundedAt s t α β A K κ p → ∀ x,
      ‖covariantDeriv A (firstPart s t α β) p (fieldStructure s t p x) -
        I * covariantDeriv A (firstPart s t α β) p x‖ ≤ K' * ‖x‖ := by
  refine ⟨640 * (1 + |D| + |K|) ^ 9, by positivity, fun {κ U s t α β A p} hκ hv h hp hb x => ?_⟩
  have hR : 1 ≤ 1 + |D| + |K| := by linarith [abs_nonneg D, abs_nonneg K]
  have hD : D ≤ 1 + |D| + |K| := by linarith [le_abs_self D, abs_nonneg K]
  have hK : K ≤ 1 + |D| + |K| := by linarith [le_abs_self K, abs_nonneg D]
  generalize 1 + |D| + |K| = R at hR hD hK ⊢
  have hn := hv.isOpen.mem_nhds hp
  have hs := (hv.contDiffOn_fst.contDiffAt hn).differentiableAt (by simp)
  have ht := (hv.contDiffOn_snd.contDiffAt hn).differentiableAt (by simp)
  have hα := (h.contDiffOn_first.contDiffAt hn).differentiableAt (by simp)
  have hβ := (h.contDiffOn_second.contDiffAt hn).differentiableAt (by simp)
  -- the values of the vacuum, of the spinor and of its first part
  have hs0 : ‖s p‖ ≤ R := by simpa using (hv.norm_iteratedFDeriv_le p hp 0 (by simp)).1.trans hD
  have ht0 : ‖t p‖ ≤ R := by simpa using (hv.norm_iteratedFDeriv_le p hp 0 (by simp)).2.trans hD
  have hm : 1 ≤ R * (‖s p‖ ^ 2 + ‖t p‖ ^ 2) :=
    (hv.one_le p hp).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  have hM : ‖conj (s p) * s p + conj (t p) * t p‖ = ‖s p‖ ^ 2 + ‖t p‖ ^ 2 := by
    rw [← ofReal_norm_sq_add, norm_real, Real.norm_of_nonneg (by positivity)]
  have hM0 : conj (s p) * s p + conj (t p) * t p ≠ 0 := by
    rw [← norm_ne_zero_iff, hM]
    exact fun h0 => by norm_num [h0] at hm
  have hq : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ (2 * R) ^ 2 := by
    have h1 := hb.defect_nonneg
    have h2 : K / κ ≤ R := (div_le_div_of_nonneg_right hK (by positivity)).trans
      (div_le_self (by positivity) hκ)
    rw [defect] at h1
    nlinarith [norm_nonneg (s p), norm_nonneg (t p)]
  have hα0 : ‖α p‖ ≤ 2 * R :=
    (abs_le_of_sq_le_sq' ((le_add_of_nonneg_right (sq_nonneg ‖β p‖)).trans hq) (by positivity)).2
  have hβ0 : ‖β p‖ ≤ 2 * R :=
    (abs_le_of_sq_le_sq' ((le_add_of_nonneg_left (sq_nonneg ‖α p‖)).trans hq) (by positivity)).2
  have hu0 : ‖firstPart s t α β p‖ ≤ 4 * R ^ 3 := by
    have h1 : ‖conj (s p) * α p + conj (t p) * β p‖ ≤ R * (2 * R) + R * (2 * R) := by
      refine norm_add_le_of_le ?_ ?_ <;> rw [norm_mul, norm_conj] <;> gcongr
    rw [firstPart, norm_div, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by
      nlinarith)]
    nlinarith [pow_pos (by positivity : 0 < R) 2]
  -- the errors in the derivatives of the two parts
  have hx (i : Fin 4) : ‖axis i‖ ≤ 1 := by fin_cases i <;> simp [axis]
  have hs1 (i : Fin 4) : ‖fderiv ℝ s p (axis i)‖ ≤ R := by
    have h1 := (hv.norm_iteratedFDeriv_le p hp 1 (by simp)).1.trans hD
    rw [norm_iteratedFDeriv_one] at h1
    simpa using (fderiv ℝ s p).le_of_opNorm_le_of_le h1 (hx i)
  have ht1 (i : Fin 4) : ‖fderiv ℝ t p (axis i)‖ ≤ R := by
    have h1 := (hv.norm_iteratedFDeriv_le p hp 1 (by simp)).2.trans hD
    rw [norm_iteratedFDeriv_one] at h1
    simpa using (fderiv ℝ t p).le_of_opNorm_le_of_le h1 (hx i)
  let r (i : Fin 4) : ℂ :=
    conj (fderiv ℝ s p (axis i)) * α p + conj (fderiv ℝ t p (axis i)) * β p -
      (conj (fderiv ℝ s p (axis i)) * s p + conj (s p) * fderiv ℝ s p (axis i) +
        (conj (fderiv ℝ t p (axis i)) * t p + conj (t p) * fderiv ℝ t p (axis i))) *
          firstPart s t α β p
  let v (i : Fin 4) : ℂ := covariantDeriv A (secondPart s t α β) p (axis i) -
    (fderiv ℝ s p (axis i) * β p - fderiv ℝ t p (axis i) * α p)
  have hr (i : Fin 4) : ‖r i‖ ≤ 20 * R ^ 5 := by
    have h1 : ‖r i‖ ≤ R * (2 * R) + R * (2 * R) +
        (R * R + R * R + (R * R + R * R)) * (4 * R ^ 3) := by
      refine norm_sub_le_of_le (norm_add_le_of_le ?_ ?_) (norm_mul_le_of_le (norm_add_le_of_le
        (norm_add_le_of_le ?_ ?_) (norm_add_le_of_le ?_ ?_)) hu0) <;> refine norm_mul_le_of_le ?_ ?_
      all_goals simp only [norm_conj, hs0, ht0, hs1, ht1, hα0, hβ0]
    have h2 : R ^ 2 ≤ R ^ 5 := pow_le_pow_right₀ hR (by norm_num)
    nlinarith
  have hv (i : Fin 4) : ‖v i‖ ≤ 20 * R ^ 5 := by
    have h1 : ‖covariantDeriv A (secondPart s t α β) p (axis i)‖ ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (f := fun i => ‖covariantDeriv A (secondPart s t α β) p (axis i)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans
          (hb.gradientSq_secondPart_le.trans (hK.trans (le_self_pow₀ hR (by norm_num))))
    have h2 : ‖v i‖ ≤ R + (R * (2 * R) + R * (2 * R)) :=
      norm_sub_le_of_le (abs_le_of_sq_le_sq' h1 (by positivity)).2
        (norm_sub_le_of_le (norm_mul_le_of_le (hs1 i) hβ0) (norm_mul_le_of_le (ht1 i) hα0))
    have h3 : R ^ 2 ≤ R ^ 5 := pow_le_pow_right₀ hR (by norm_num)
    have h4 : R ≤ R ^ 5 := le_self_pow₀ hR (by norm_num)
    nlinarith
  -- the equations
  have hu (i : Fin 4) := mul_covariantDeriv_firstPart (A := A) hs ht hα hβ hM0 (axis i)
  have hw (i : Fin 4) := covariantDeriv_secondPart (A := A) hs ht hα hβ (axis i)
  have he1 := h.dbarAlong_fst p hp
  have he2 := h.dbarAlong_snd p hp
  let L : ℂ × ℂ →L[ℝ] ℂ := fderiv ℝ (firstPart s t α β) p +
    (A p).smulRight (I * firstPart s t α β p)
  have hL (x : ℂ × ℂ) : covariantDeriv A (firstPart s t α β) p x = L x := by
    simp [L, covariantDeriv]
    ring
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have hE1 : (conj (s p) * s p + conj (t p) * t p) *
      (s p * (L (1, 0) + I * L (I, 0)) - t p * (L (0, 1) - I * L (0, I))) =
        conj (s p) * (v 2 - I * v 3) + conj (t p) * (v 0 + I * v 1) +
          (s p * (r 0 + I * r 1) - t p * (r 2 - I * r 3)) := by
    simp only [v, r, hw]
    simp only [hL, dbarAlong, delAlong, axis, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero] at h0 h1 h2 h3 he1 ⊢
    linear_combination s p * (h0 + I * h1) - t p * (h2 - I * h3) +
      (conj (s p) * s p + conj (t p) * t p) * he1
  have hE2 : (conj (s p) * s p + conj (t p) * t p) *
      (s p * (L (0, 1) + I * L (0, I)) + t p * (L (1, 0) - I * L (I, 0))) =
        conj (t p) * (v 2 + I * v 3) - conj (s p) * (v 0 - I * v 1) +
          (s p * (r 2 + I * r 3) + t p * (r 0 - I * r 1)) := by
    simp only [v, r, hw]
    simp only [hL, dbarAlong, delAlong, axis, Matrix.cons_val, Prod.smul_mk, smul_eq_mul, mul_one,
      mul_zero] at h0 h1 h2 h3 he2 ⊢
    linear_combination s p * (h2 + I * h3) + t p * (h0 - I * h1) +
      (conj (s p) * s p + conj (t p) * t p) * he2
  -- the bound
  have h4 {a y z : ℂ} (ha : ‖a‖ ≤ R) (hy : ‖y‖ ≤ 20 * R ^ 5) (hz : ‖z‖ ≤ 20 * R ^ 5) :
      ‖a * (y + I * z)‖ ≤ 40 * R ^ 6 ∧ ‖a * (y - I * z)‖ ≤ 40 * R ^ 6 := by
    have h5 : ‖I * z‖ ≤ 20 * R ^ 5 := by simpa using hz
    rw [show 40 * R ^ 6 = R * (20 * R ^ 5 + 20 * R ^ 5) by ring]
    exact ⟨norm_mul_le_of_le ha (norm_add_le_of_le hy h5),
      norm_mul_le_of_le ha (norm_sub_le_of_le hy h5)⟩
  have hs2 := (norm_conj (s p)).trans_le hs0
  have ht2 := (norm_conj (t p)).trans_le ht0
  have h5 := norm_add_le_of_le
    (norm_add_le_of_le (h4 hs2 (hv 2) (hv 3)).2 (h4 ht2 (hv 0) (hv 1)).1)
    (norm_sub_le_of_le (h4 hs0 (hr 0) (hr 1)).1 (h4 ht0 (hr 2) (hr 3)).2)
  have h6 := norm_add_le_of_le
    (norm_sub_le_of_le (h4 ht2 (hv 2) (hv 3)).1 (h4 hs2 (hv 0) (hv 1)).2)
    (norm_add_le_of_le (h4 hs0 (hr 2) (hr 3)).1 (h4 ht0 (hr 0) (hr 1)).2)
  rw [← hE1] at h5
  rw [← hE2] at h6
  have hx1 := norm_fst_le x
  have hx2 := norm_snd_le x
  have h7 : ‖conj (t p) * x.1 + conj (s p) * conj x.2‖ ≤ R * ‖x‖ + R * ‖x‖ :=
    norm_add_le_of_le (norm_mul_le_of_le ht2 hx1)
      (norm_mul_le_of_le hs2 ((norm_conj _).trans_le hx2))
  have h8 : ‖conj (s p) * conj x.1 - conj (t p) * x.2‖ ≤ R * ‖x‖ + R * ‖x‖ :=
    norm_sub_le_of_le (norm_mul_le_of_le hs2 ((norm_conj _).trans_le hx1))
      (norm_mul_le_of_le ht2 hx2)
  have h9 := norm_add_le_of_le (norm_mul_le_of_le h7 h6) (norm_mul_le_of_le h8 h5)
  have h10 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 * ‖L (fieldStructure s t p x) - I * L x‖ ≤
      640 * R ^ 7 * ‖x‖ := by
    rw [← hM, sq, mul_assoc, ← norm_mul, ← norm_mul, mul_apply_fieldStructure_sub hM0,
      mul_left_comm, norm_mul, norm_neg, norm_I, one_mul, mul_add, mul_left_comm,
      mul_left_comm _ (_ - _)]
    exact h9.trans_eq (by ring)
  rw [hL, hL]
  calc _ ≤ R ^ 2 * (‖s p‖ ^ 2 + ‖t p‖ ^ 2) ^ 2 * ‖L (fieldStructure s t p x) - I * L x‖ := by
        rw [← mul_pow]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hm)
    _ ≤ R ^ 2 * (640 * R ^ 7 * ‖x‖) := by
        rw [mul_assoc]
        gcongr
    _ = _ := by ring

end SeibergWitten.MovingField
