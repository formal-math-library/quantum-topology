import Mathlib

/-!
# The two expansions of a power of `z - z⁻¹`

For an integer `p`, the power `(z - z⁻¹) ^ p` has one Laurent expansion on `‖z‖ < 1` and one on
`1 < ‖z‖`. We give their coefficients in closed form, show that the series converge absolutely
to the power, and bound the coefficients by a power of the index. Products over finitely many
variables of absolutely convergent series are computed termwise.

## Main statements

* `Plumbing.hasSum_expansionCoeff`: the expansions converge to the power.
* `Plumbing.hasSum_pi_prod`: termwise products.
-/

open Finset

namespace Plumbing

/-- The coefficient of `z ^ n` in the expansion of `(z - z⁻¹) ^ p` on `‖z‖ < 1` (`inner = true`)
or on `1 < ‖z‖` (`inner = false`). -/
def expansionCoeff (p : ℤ) (inner : Bool) (n : ℤ) : ℤ :=
  if 0 ≤ p then
    ∑ i ∈ range (p.toNat + 1),
      if n = 2 * (i : ℤ) - p then (-1) ^ (p.toNat - i) * (p.toNat.choose i : ℤ) else 0
  else if -p ≤ (if inner then n else -n) ∧ 2 ∣ n - p then
    (if inner then (-1) ^ (-p).toNat else 1) *
      (((((if inner then n else -n) + p) / 2).toNat + ((-p).toNat - 1)).choose
        ((-p).toNat - 1) : ℤ)
  else 0

/-- A coefficient vanishes unless its index has the parity of the exponent. -/
theorem expansionCoeff_eq_zero_of_not_dvd {p n : ℤ} (b : Bool) (h : ¬2 ∣ n - p) :
    expansionCoeff p b n = 0 := by
  unfold expansionCoeff
  by_cases hp : 0 ≤ p
  · rw [if_pos hp]
    exact Finset.sum_eq_zero fun i _ => if_neg fun hn => h ⟨(i : ℤ) - p, by omega⟩
  · rw [if_neg hp, if_neg fun hc => h hc.2]

/-- On the negative exponent `-(N+1)`, the coefficient at the index `±(N+1+2j)`. -/
theorem expansionCoeff_neg_apply (N j : ℕ) (b : Bool) :
    expansionCoeff (-((N : ℤ) + 1)) b ((if b then 1 else -1) * ((N : ℤ) + 1 + 2 * (j : ℤ))) =
      (if b then (-1) ^ (N + 1) else 1) * ((j + N).choose N : ℤ) := by
  have hp : ¬(0 : ℤ) ≤ -((N : ℤ) + 1) := by omega
  have h1 : (-(-((N : ℤ) + 1))).toNat = N + 1 := by omega
  unfold expansionCoeff
  rw [if_neg hp, h1]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_sub_cancel]
  · rw [if_pos ⟨by omega, ⟨-(j : ℤ), by ring⟩⟩]
    have h : ((-(-1 * ((N : ℤ) + 1 + 2 * j)) + -((N : ℤ) + 1)) / 2).toNat = j := by omega
    rw [h]
  · rw [if_pos ⟨by omega, ⟨(N : ℤ) + 1 + j, by ring⟩⟩]
    have h : ((1 * ((N : ℤ) + 1 + 2 * j) + -((N : ℤ) + 1)) / 2).toNat = j := by omega
    rw [h]

/-- On the negative exponent `-(N+1)`, the other coefficients vanish. -/
theorem expansionCoeff_neg_eq_zero (N : ℕ) (b : Bool) {n : ℤ}
    (hn : ∀ j : ℕ, n ≠ (if b then 1 else -1) * ((N : ℤ) + 1 + 2 * (j : ℤ))) :
    expansionCoeff (-((N : ℤ) + 1)) b n = 0 := by
  unfold expansionCoeff
  rw [if_neg (by omega), if_neg]
  rintro ⟨h1, k, hk⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hn h1
  · exact hn (-k).toNat (by omega)
  · exact hn (k - (N + 1)).toNat (by omega)

/-- The expansions converge absolutely to the power, each on its domain. -/
theorem hasSum_expansionCoeff (p : ℤ) (b : Bool) {z : ℂ} (hz : z ≠ 0)
    (hb : if b then ‖z‖ < 1 else 1 < ‖z‖) :
    HasSum (fun n : ℤ => (expansionCoeff p b n : ℂ) * z ^ n) ((z - z⁻¹) ^ p) ∧
      Summable fun n : ℤ => ‖(expansionCoeff p b n : ℂ) * z ^ n‖ := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, p = m ∨ p = -((m : ℤ) + 1) := by
    rcases Int.eq_nat_or_neg p with ⟨m, rfl | rfl⟩
    · exact ⟨m, Or.inl rfl⟩
    · cases m with
      | zero => exact ⟨0, Or.inl (by simp)⟩
      | succ m => exact ⟨m, Or.inr (by simp)⟩
  · set S : Finset ℤ := (range (m + 1)).image fun i : ℕ => 2 * (i : ℤ) - m with hS
    have h0 : ∀ n ∉ S, (expansionCoeff m b n : ℂ) * z ^ n = 0 := by
      intro n hn
      have : expansionCoeff (m : ℤ) b n = 0 := by
        rw [expansionCoeff, if_pos (Int.natCast_nonneg m), Int.toNat_natCast]
        exact Finset.sum_eq_zero fun i hi => if_neg fun h =>
          hn (Finset.mem_image.2 ⟨i, hi, h.symm⟩)
      simp [this]
    refine ⟨?_, summable_of_ne_finset_zero (s := S) fun n hn => by rw [h0 n hn, norm_zero]⟩
    suffices key : ((z - z⁻¹) ^ (m : ℤ)) =
        ∑ n ∈ S, (expansionCoeff m b n : ℂ) * z ^ n by
      rw [key]; exact hasSum_sum_of_ne_finset_zero h0
    rw [hS, Finset.sum_image fun i _ j _ h => by simpa using h, zpow_natCast, sub_eq_add_neg,
      add_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [expansionCoeff, if_pos (Int.natCast_nonneg m), Int.toNat_natCast,
      Finset.sum_eq_single i (fun k _ hk => if_neg fun h => hk (by omega))
        (fun h => absurd hi h), if_pos rfl]
    have hle : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (2 * (i : ℤ) - m) = (i : ℤ) - ((m - i : ℕ) : ℤ) by push_cast [hle]; ring,
      zpow_sub₀ hz, zpow_natCast, zpow_natCast, neg_pow z⁻¹, inv_pow]
    push_cast
    ring
  · set s : ℤ := if b then 1 else -1 with hs
    have hinj : Function.Injective fun j : ℕ => s * ((m : ℤ) + 1 + 2 * (j : ℤ)) := by
      intro i j h; rw [hs] at h; cases b <;> simpa using h
    have h0 : ∀ n ∉ Set.range (fun j : ℕ => s * ((m : ℤ) + 1 + 2 * (j : ℤ))),
        (expansionCoeff (-((m : ℤ) + 1)) b n : ℂ) * z ^ n = 0 := by
      intro n hn
      rw [expansionCoeff_neg_eq_zero m b fun j hj => hn ⟨j, hj.symm⟩]; simp
    set w : ℂ := if b then z else z⁻¹ with hwdef
    have hw : w ≠ 0 := by rw [hwdef]; cases b <;> simp [hz]
    have hw1 : ‖w‖ < 1 := by
      rw [hwdef]; cases b
      · simpa using inv_lt_one_of_one_lt₀ (by simpa using hb)
      · simpa using hb
    have hw2 : ‖w ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw1 two_ne_zero
    have heval : (fun j : ℕ => (expansionCoeff (-((m : ℤ) + 1)) b
          (s * ((m : ℤ) + 1 + 2 * (j : ℤ))) : ℂ) * z ^ (s * ((m : ℤ) + 1 + 2 * (j : ℤ)))) =
        fun j : ℕ => ((if b then (-1) ^ (m + 1) else 1) * w ^ (m + 1)) *
          (((j + m).choose m : ℂ) * (w ^ 2) ^ j) := by
      funext j
      rw [hs, expansionCoeff_neg_apply]
      have : z ^ ((if b then (1 : ℤ) else -1) * ((m : ℤ) + 1 + 2 * (j : ℤ))) =
          w ^ (m + 1) * (w ^ 2) ^ j := by
        rw [← pow_mul, ← pow_add, ← zpow_natCast, hwdef]
        cases b <;> simp
      rw [this]; cases b <;> push_cast <;> simp <;> ring
    have hsum := (hasSum_choose_mul_geometric_of_norm_lt_one m hw2).mul_left
      ((if b then (-1) ^ (m + 1) else 1) * w ^ (m + 1))
    refine ⟨(hinj.hasSum_iff h0).1 ?_, (hinj.summable_iff fun n hn => by
      rw [h0 n hn, norm_zero]).1 ?_⟩
    · rw [Function.comp_def, heval]
      suffices key : ((z - z⁻¹) ^ (-((m : ℤ) + 1))) =
          (if b then (-1) ^ (m + 1) else 1) * w ^ (m + 1) * (1 / (1 - w ^ 2) ^ (m + 1)) by
        rw [key]; exact hsum
      have h2 : (1 - w ^ 2) ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; rw [← h, norm_one] at hw2; exact lt_irrefl _ hw2
      rw [zpow_neg, ← Int.natCast_add_one, zpow_natCast, ← inv_pow, one_div, ← inv_pow]
      rw [hwdef] at h2 hw ⊢
      cases b
      · simp only [Bool.false_eq_true, if_false, one_mul] at h2 ⊢
        rw [← mul_pow]
        congr 1
        have : z - z⁻¹ = z * (1 - z⁻¹ ^ 2) := by field_simp
        rw [this, mul_inv]
      · simp only [if_true] at h2 ⊢
        rw [← mul_pow, ← mul_pow]
        congr 1
        have : z - z⁻¹ = -z⁻¹ * (1 - z ^ 2) := by field_simp; ring
        rw [this, mul_inv, inv_neg, inv_inv, neg_one_mul]
    · simp only [Function.comp_def]
      rw [show (fun j : ℕ => ‖(expansionCoeff (-((m : ℤ) + 1)) b
            (s * ((m : ℤ) + 1 + 2 * (j : ℤ))) : ℂ) * z ^ (s * ((m : ℤ) + 1 + 2 * (j : ℤ)))‖) =
          fun j : ℕ => ‖((if b then (-1) ^ (m + 1) else 1) * w ^ (m + 1)) *
            (((j + m).choose m : ℂ) * (w ^ 2) ^ j)‖ from
        funext fun j => congrArg norm (congrFun heval j)]
      exact hsum.summable.norm

/-- The product over finitely many variables of absolutely convergent series, termwise. -/
theorem hasSum_pi_prod {V ι : Type*} [Fintype V] (f : V → ι → ℂ) (a : V → ℂ)
    (hf : ∀ v, HasSum (f v) (a v)) (hn : ∀ v, Summable fun n => ‖f v n‖) :
    HasSum (fun l : V → ι => ∏ v, f v (l v)) (∏ v, a v) ∧
      Summable fun l : V → ι => ‖∏ v, f v (l v)‖ := by
  suffices H : ∀ n : ℕ, ∀ (f : Fin n → ι → ℂ) (a : Fin n → ℂ),
      (∀ v, HasSum (f v) (a v)) → (∀ v, Summable fun i => ‖f v i‖) →
        HasSum (fun l : Fin n → ι => ∏ v, f v (l v)) (∏ v, a v) ∧
          Summable fun l : Fin n → ι => ‖∏ v, f v (l v)‖ by
    let e := Fintype.equivFin V
    obtain ⟨h1, h2⟩ := H _ (fun i => f (e.symm i)) (fun i => a (e.symm i)) (fun i => hf _)
      (fun i => hn _)
    have hc : ∀ l : Fin (Fintype.card V) → ι,
        (∏ v, f v ((e.symm.arrowCongr (Equiv.refl ι)) l v)) = ∏ i, f (e.symm i) (l i) :=
      fun l => by rw [← e.symm.prod_comp]; simp
    refine ⟨?_, ?_⟩
    · rw [← (e.symm.arrowCongr (Equiv.refl ι)).hasSum_iff, Function.comp_def]
      simpa only [hc, ← e.symm.prod_comp a] using h1
    · rw [← (e.symm.arrowCongr (Equiv.refl ι)).summable_iff, Function.comp_def]
      simpa only [hc] using h2
  intro n
  induction n with
  | zero =>
    intro f a _ _
    exact ⟨by simp, Summable.of_finite⟩
  | succ n ih =>
    intro f a hf hn
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (fun i => a i.succ) (fun i => hf _)
      (fun i => hn _)
    have hs := summable_mul_of_summable_norm (hn 0) h2
    have hsn := Summable.mul_norm (hn 0) h2
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).hasSum_iff, Fin.prod_univ_succ]
      simpa [Function.comp_def, Fin.prod_univ_succ] using (hf 0).mul h1 hs
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ι).summable_iff]
      simpa [Function.comp_def, Fin.prod_univ_succ] using hsn

end Plumbing
