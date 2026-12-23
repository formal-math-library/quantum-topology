import Canon.Lemmas.Subfactor.TowerExpectation
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Subfactor.RelativeCommutant

/-!
# Orthogonal families in the second box

Let an algebraic Jones tower have scalars as the only elements of `T 1` commuting with `T 0`, and
let `z i` in `(T 0)' ∩ T 2` be orthogonal for the trace, none zero. The elements
`z i e₂ (z i)⋆ / tr ((z i)⋆ z i)` are orthogonal projections of trace `τ`, so there are at most
`τ⁻¹` of them. When `τ⁻¹ < 3` the box is spanned by `1` and `e₁`.

## Main results

* `FarTopology.Subfactor.card_mul_tau_le_one`
* `FarTopology.Subfactor.exists_eq_smul_one_add_smul_e`
-/

open Subfactor Subfactor.Tower

namespace FarTopology.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  (h : IsAlgebraicJonesTower T e tr)
  (hirr : ∀ x ∈ T 1, (∀ n ∈ T 0, n * x = x * n) → ∃ c : ℂ, x = c • (1 : B))
include h hirr

/-- The second Jones projection turns an element of the box into its trace. -/
theorem e_two_mul_mul_e_two {z : B} (hz : z ∈ T 2) (hcomm : ∀ n ∈ T 0, n * z = z * n) :
    e 2 * z * e 2 = tr z • e 2 := by
  obtain ⟨c, hc⟩ := hirr (cexp T tr 1 z) (cexp_mem T tr 1 z) fun n hn => by
    rw [← cexp_mul_left h (h.mono 0 hn) hz, ← cexp_mul_right h (h.mono 0 hn) hz, hcomm n hn]
  rw [e_mul_mul_e_eq_cexp h hz, hc, smul_mul_assoc, one_mul,
    show c = tr z by rw [← tr_cexp h hz, hc, map_smul, smul_eq_mul, h.tr_one, mul_one]]

/-- **A bound on orthogonal families.** -/
theorem card_mul_tau_le_one {m : ℕ} {z : Fin m → B} {s : Fin m → ℝ} (hz : ∀ i, z i ∈ T 2)
    (hcomm : ∀ i, ∀ n ∈ T 0, n * z i = z i * n) (hs : ∀ i, 0 < s i)
    (horth : ∀ i j, tr (star (z i) * z j) = if i = j then (s i : ℂ) else 0) :
    (m : ℝ) * (tr (e 1)).re ≤ 1 := by
  classical
  let q : Fin m → B := fun i => (s i : ℂ)⁻¹ • (z i * e 2 * star (z i))
  have hq3 : ∀ i, q i ∈ T 3 := fun i =>
    (T 3).smul_mem (mul_mem (mul_mem (h.mono 2 (hz i)) (h.e_mem 1))
      (star_mem (h.mono 2 (hz i)))) _
  have hcomm' : ∀ i j, ∀ n ∈ T 0, n * (star (z i) * z j) = star
      (z i) * z j * n := fun i j n hn => by
    have hi := congrArg star (hcomm i (star n) (star_mem hn))
    rw [star_mul, star_mul, star_star] at hi
    rw [← mul_assoc, ← hi, mul_assoc, hcomm j n hn, mul_assoc]
  have hqq : ∀ i j, q i * q j = if i = j then q i else 0 := fun i j => by
    have hmid : e 2 * (star (z i) * z j) * e 2 = tr (star (z i) * z j) • e 2 :=
      e_two_mul_mul_e_two h hirr (mul_mem (star_mem (hz i)) (hz j)) (hcomm' i j)
    calc q i * q j = ((s i : ℂ)⁻¹ * (s j : ℂ)⁻¹) •
          (z i * (e 2 * (star (z i) * z j) * e 2) * star (z j)) := by
            simp only [q, smul_mul_smul_comm, mul_assoc]
      _ = _ := by
            rw [hmid, horth, mul_smul_comm, smul_mul_assoc, smul_smul]
            split_ifs with hij
            · subst hij
              simp only [q]
              rw [mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hs i).ne'), mul_one]
            · rw [mul_zero, zero_smul]
  have hqstar : ∀ i, star (q i) = q i := fun i => by
    simp only [q]
    rw [star_smul, star_mul, star_mul, star_star, h.star_e 1, mul_assoc, star_inv₀,
      RCLike.star_def, Complex.conj_ofReal]
  have htrq : ∀ i, tr (q i) = tr (e 1) := fun i => by
    simp only [q]
    rw [map_smul, smul_eq_mul,
      h.tr_mul_comm 3 _ (mul_mem (h.mono 2 (hz i)) (h.e_mem 1)) _ (star_mem (h.mono 2 (hz i))),
      ← mul_assoc, h.markov 1 _ (mul_mem (star_mem (hz i)) (hz i)), horth, if_pos rfl,
      mul_left_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hs i).ne'), mul_one]
  have hQQ : (∑ i, q i) * ∑ i, q i = ∑ i, q i := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_congr rfl fun j _ => hqq i j, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ i)]
  have hQ : star (1 - ∑ i, q i) * (1 - ∑ i, q i) = 1 - ∑ i, q i := by
    rw [star_sub, star_one, star_sum, Finset.sum_congr rfl fun i _ => hqstar i, sub_mul, one_mul,
      mul_sub, mul_one, hQQ, sub_self, sub_zero]
  have hQ3 : 1 - ∑ i, q i ∈ T 3 := sub_mem (one_mem _) (sum_mem fun i _ => hq3 i)
  have htr : tr (star (1 - ∑ i, q i) * (1 - ∑ i, q i)) = 1 - (m : ℂ) * tr (e 1) := by
    rw [hQ, map_sub, h.tr_one, map_sum, Finset.sum_congr rfl fun i _ => htrq i, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h0 : 1 - ∑ i, q i = 0
  · rw [h0, mul_zero, map_zero] at htr
    have := congrArg Complex.re htr
    simp at this
    linarith
  · obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos 3 _ hQ3 h0
    rw [htr] at hr'
    have := congrArg Complex.re hr'
    simp at this
    linarith

/-- **The box below index three** is spanned by `1` and `e₁`. -/
theorem exists_eq_smul_one_add_smul_e (hτ : 1 < 3 * (tr (e 1)).re) (hτ1 : (tr (e 1)).re < 1)
    {U : B} (hU : U ∈ T 2) (hcomm : ∀ n ∈ T 0, n * U = U * n) :
    ∃ a b : ℂ, U = a • 1 + b • e 1 := by
  classical
  obtain ⟨t, ht, ht'⟩ := h.exists_tau_pos
  rw [ht', Complex.ofReal_re] at hτ hτ1
  have he : ∀ n ∈ T 0, n * e 1 = e 1 * n := fun n hn => (h.e_commute 0 hn).symm
  have he2 := h.e_mem 0
  let f : B := 1 - e 1
  have hf2 : f ∈ T 2 := sub_mem (one_mem _) he2
  have hfc : ∀ n ∈ T 0, n * f = f * n := fun n hn => by
    simp only [f, mul_sub, sub_mul, mul_one, one_mul, he n hn]
  have hfe : f * e 1 = 0 := by simp only [f, sub_mul, one_mul, h.e_mul_self, sub_self]
  have hef : e 1 * f = 0 := by simp only [f, mul_sub, mul_one, h.e_mul_self, sub_self]
  have hfs : star f = f := by simp only [f, star_sub, star_one, h.star_e 0]
  have hff : f * f = f := by
    nth_rewrite 2 [show f = 1 - e 1 from rfl]
    rw [mul_sub, mul_one, hfe, sub_zero]
  have htf : tr f = ((1 - t : ℝ) : ℂ) := by
    simp only [f, map_sub, h.tr_one, ht']; push_cast; ring
  let a : ℂ := tr (f * U) / ((1 - t : ℝ) : ℂ)
  let c : ℂ := tr (e 1 * U) / (t : ℂ)
  let z : B := U - a • f - c • e 1
  have ht1 : (0 : ℝ) < 1 - t := by linarith
  have hze : tr (e 1 * z) = 0 := by
    simp only [z, mul_sub, mul_smul_comm, hef, h.e_mul_self, smul_zero, sub_zero, map_sub,
      map_smul, smul_eq_mul, ht']
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne'), sub_self]
  have hzf : tr (f * z) = 0 := by
    simp only [z, mul_sub, mul_smul_comm, hfe, hff, smul_zero, sub_zero, map_sub, map_smul,
      smul_eq_mul, htf]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 ht1.ne'), sub_self]
  have hz2 : z ∈ T 2 := sub_mem (sub_mem hU ((T 2).smul_mem hf2 _)) ((T 2).smul_mem he2 _)
  have hzc : ∀ n ∈ T 0, n * z = z * n := fun n hn => by
    simp only [z, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hcomm n hn, hfc n hn, he n hn]
  by_cases hz0 : z = 0
  · refine ⟨a, c - a, ?_⟩
    rw [show z = U - (a • f + c • e 1) from sub_sub _ _ _, sub_eq_zero] at hz0
    rw [hz0]
    simp only [f, smul_sub, sub_smul]
    abel
  exfalso
  obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos 2 z hz2 hz0
  have hez : tr (star z * e 1) = 0 := by
    rw [← h.star_e 0, ← star_mul, h.tr_star (mul_mem he2 hz2), hze, map_zero]
  have hfz : tr (star z * f) = 0 := by
    rw [← hfs, ← star_mul, h.tr_star (mul_mem hf2 hz2), hzf, map_zero]
  have hb := card_mul_tau_le_one h hirr (z := ![e 1, f, z]) (s := ![t, 1 - t, r])
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [h.star_e 0, hfs, h.e_mul_self, hef, hfe, hff, hze, hzf, hez, hfz, hr', ht', htf])
  rw [ht', Complex.ofReal_re] at hb
  push_cast at hb
  linarith

end FarTopology.Subfactor
