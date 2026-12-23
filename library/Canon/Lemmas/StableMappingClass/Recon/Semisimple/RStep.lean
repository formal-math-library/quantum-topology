/-
Products of R-matrices and the change of one coefficient of the inverse series.
-/
import Canon.Lemmas.StableMappingClass.CohFT.RMatrix
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Changing one coefficient

`R`-matrices form a group.  For `δ` with `η(δu, w) + (-1)^k η(u, δw) = 0` the series
`exp(-δ z^k)` is one, and `R exp(-δ z^k)` has the inverse of `R` with the same coefficients below
`z^k` and `δ` added to that of `z^k`.

## Main results

* `StableMappingClass.Recon.exists_rMatrix_mul`: products.
* `StableMappingClass.Recon.exists_rMatrix_exp_monomial`: the exponential of a monomial.
* `StableMappingClass.Recon.exists_rMatrix_invCoeff_add`: the change of one coefficient.
* `StableMappingClass.Recon.exists_rMatrix_limit`: matrices agreeing to higher and higher order.
-/

open Finset PowerSeries

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {η : LinearMap.BilinForm ℂ V}

/-- **A product of `R`-matrices is an `R`-matrix.** -/
theorem exists_rMatrix_mul (R S : RMatrix η) : ∃ T : RMatrix η, T.series = R.series * S.series := by
  refine ⟨⟨R.series * S.series, by rw [map_mul, R.constantCoeff_series, S.constantCoeff_series,
    one_mul], fun k u w => ?_⟩, rfl⟩
  have hS : ∀ (i : ℕ) (x : V), coeff i (R.series * S.series) x =
      ∑ q ∈ antidiagonal i, coeff q.1 R.series (coeff q.2 S.series x) := fun i x => by
    simp [coeff_mul, LinearMap.sum_apply]
  calc ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.2 *
        η (coeff p.1 (R.series * S.series) u) (coeff p.2 (R.series * S.series) w)
      = ∑ x ∈ (antidiagonal k).sigma fun p => antidiagonal p.1 ×ˢ antidiagonal p.2,
          (-1 : ℂ) ^ x.1.2 * η (coeff x.2.1.1 R.series (coeff x.2.1.2 S.series u))
            (coeff x.2.2.1 R.series (coeff x.2.2.2 S.series w)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product, hS, hS, map_sum, Finset.mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
    _ = ∑ x ∈ (antidiagonal k).sigma fun p => antidiagonal p.1 ×ˢ antidiagonal p.2,
          (-1 : ℂ) ^ (x.2.1.2 + x.2.2.2) * η (coeff x.2.1.1 R.series (coeff x.2.2.1 S.series u))
            (coeff x.2.1.2 R.series (coeff x.2.2.2 S.series w)) := by
        refine Finset.sum_bij' (fun x _ =>
            ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
          (fun x _ =>
            ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
          ?_ ?_ ?_ ?_ ?_
        all_goals
          rintro ⟨⟨p, q⟩, ⟨a, b⟩, c, d⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_product,
            Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
        · obtain ⟨h1, h2, h3⟩ := hx
          exact ⟨by omega, trivial, trivial⟩
        · obtain ⟨h1, h2, h3⟩ := hx
          exact ⟨by omega, trivial, trivial⟩
        · obtain ⟨-, rfl, rfl⟩ := hx; rfl
        · obtain ⟨-, rfl, rfl⟩ := hx; rfl
        · obtain ⟨-, rfl, rfl⟩ := hx; rfl
    _ = ∑ p ∈ antidiagonal k, ∑ q ∈ antidiagonal p.2, (-1 : ℂ) ^ q.2 *
          (if p.1 = 0 then η (coeff q.1 S.series u) (coeff q.2 S.series w) else 0) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← R.symplectic p.1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = if k = 0 then η u w else 0 := by
        rw [Finset.sum_eq_single (0, k)]
        · simpa using S.symplectic k u w
        · rintro ⟨p, q⟩ hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have hp0 : p ≠ 0 := fun h => hne (by simp only [Prod.mk.injEq]; omega)
          simp [hp0]
        · intro h
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) h

/-- `exp z · exp (-z) = 1`, coefficient by coefficient. -/
theorem sum_antidiagonal_neg_one_pow_div (m : ℕ) :
    ∑ p ∈ antidiagonal m, (-1 : ℂ) ^ p.2 / (p.1.factorial * p.2.factorial) =
      if m = 0 then 1 else 0 := by
  have h := congrArg (coeff m) (exp_mul_exp_neg_eq_one (A := ℂ))
  rw [coeff_mul, coeff_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [evalNegHom, coeff_rescale, div_eq_mul_inv]
  ring

/-- A sum over an antidiagonal of terms living at multiples of `k` only. -/
theorem sum_antidiagonal_of_dvd {A : Type*} [AddCommMonoid A] {k : ℕ} (hk : 1 ≤ k) (j : ℕ)
    (F : ℕ × ℕ → A) (hF : ∀ p, ¬ (k ∣ p.1 ∧ k ∣ p.2) → F p = 0) :
    ∑ p ∈ antidiagonal j, F p =
      if k ∣ j then ∑ p ∈ antidiagonal (j / k), F (k * p.1, k * p.2) else 0 := by
  split_ifs with hj
  · obtain ⟨m, rfl⟩ := hj
    rw [Nat.mul_div_cancel_left m hk, ← Finset.sum_image (g := fun p : ℕ × ℕ => (k * p.1, k * p.2))]
    · refine (Finset.sum_subset ?_ ?_).symm
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        rw [← hq, mul_add]
      · rintro ⟨a, b⟩ hp hne
        refine hF _ fun ⟨ha, hb⟩ => hne ?_
        obtain ⟨a, rfl⟩ := ha
        obtain ⟨b, rfl⟩ := hb
        rw [Finset.HasAntidiagonal.mem_antidiagonal, ← mul_add] at hp
        exact Finset.mem_image.2 ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.2
          (Nat.eq_of_mul_eq_mul_left hk hp), rfl⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk h.1) (Nat.eq_of_mul_eq_mul_left hk h.2)
  · refine Finset.sum_eq_zero fun p hp => hF p fun h => hj ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact hp ▸ dvd_add h.1 h.2

/-- **The exponential of a monomial**: if `η(δu, w) + (-1)^k η(u, δw) = 0` there is an `R`-matrix
whose inverse starts `1 + δ z^k`. -/
theorem exists_rMatrix_exp_monomial {k : ℕ} (hk : 1 ≤ k) (δ : Module.End ℂ V)
    (hδ : ∀ u w, η (δ u) w + (-1) ^ k * η u (δ w) = 0) :
    ∃ S : RMatrix η, (∀ j < k, j ≠ 0 → S.invCoeff j = 0) ∧ S.invCoeff k = δ := by
  classical
  let s : ℂ → ℕ → Module.End ℂ V := fun c j =>
    if k ∣ j then (c ^ (j / k) / (j / k).factorial) • δ ^ (j / k) else 0
  have hs : ∀ c m, s c (k * m) = (c ^ m / m.factorial) • δ ^ m := fun c m => by
    simp [s, Nat.mul_div_cancel_left m hk]
  have hs0 : ∀ c, s c 0 = 1 := fun c => by simpa using hs c 0
  have hflip : ∀ l u w, η u ((δ ^ l) w) = (-(-1 : ℂ) ^ k) ^ l * η ((δ ^ l) u) w := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro u w
      have h1 : ∀ x y, η x (δ y) = -(-1 : ℂ) ^ k * η (δ x) y := fun x y => by
        have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
        linear_combination (-1 : ℂ) ^ k * hδ x y + -η x (δ y) * h2
      rw [pow_succ', Module.End.mul_apply, h1, ih, ← Module.End.mul_apply, ← pow_succ,
        pow_succ' (-(-1 : ℂ) ^ k), mul_assoc, ← pow_succ' δ, pow_succ δ]
  let S : RMatrix η :=
    { series := mk (s (-1))
      constantCoeff_series := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hs0]
      symplectic := fun j u w => by
        simp only [coeff_mk]
        rw [sum_antidiagonal_of_dvd hk j]
        · rcases eq_or_ne j 0 with rfl | hj
          · simp [hs0]
          rw [if_neg hj]
          split_ifs with hd
          · obtain ⟨m, rfl⟩ := hd
            have hm : m ≠ 0 := fun h => hj (by simp [h])
            rw [Nat.mul_div_cancel_left m hk]
            calc ∑ p ∈ antidiagonal m, (-1 : ℂ) ^ (k * p.2) *
                  η (s (-1) (k * p.1) u) (s (-1) (k * p.2) w)
                = ∑ p ∈ antidiagonal m, ((-1 : ℂ) ^ p.2 / (p.1.factorial * p.2.factorial)) *
                    ((-1 : ℂ) ^ m * η ((δ ^ m) u) w) := by
                  refine Finset.sum_congr rfl fun p hp => ?_
                  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
                  rw [hs, hs]
                  simp only [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
                  rw [hflip, ← Module.End.mul_apply, ← pow_add, add_comm p.2, hp,
                    neg_pow ((-1 : ℂ) ^ k), ← pow_mul, ← hp, pow_add]
                  have h2 : (-1 : ℂ) ^ (k * p.2) * (-1) ^ (k * p.2) = 1 := by
                    rw [← mul_pow]; simp
                  linear_combination ((-1 : ℂ) ^ p.1 / p.1.factorial) *
                    ((-1) ^ p.2 / p.2.factorial) * ((-1) ^ p.2) * η ((δ ^ p.1 * δ ^ p.2) u) w * h2
              _ = 0 := by
                  rw [← Finset.sum_mul, sum_antidiagonal_neg_one_pow_div, if_neg hm, zero_mul]
          · rfl
        · intro p hp
          rcases not_and_or.1 hp with h | h <;> simp [s, h] }
  have hinv : mk (s 1) * S.series = 1 := by
    ext1 j
    show coeff j (mk (s 1) * mk (s (-1))) = _
    rw [coeff_mul, coeff_one]
    simp only [coeff_mk]
    rw [sum_antidiagonal_of_dvd hk j]
    · rcases eq_or_ne j 0 with rfl | hj
      · simp [hs0]
      rw [if_neg hj]
      split_ifs with hd
      · obtain ⟨m, rfl⟩ := hd
        have hm : m ≠ 0 := fun h => hj (by simp [h])
        rw [Nat.mul_div_cancel_left m hk]
        calc ∑ p ∈ antidiagonal m, s 1 (k * p.1) * s (-1) (k * p.2)
            = ∑ p ∈ antidiagonal m,
                ((-1 : ℂ) ^ p.2 / (p.1.factorial * p.2.factorial)) • δ ^ m := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
              rw [hs, hs, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, hp]
              congr 1
              rw [one_pow]
              ring
          _ = 0 := by rw [← Finset.sum_smul, sum_antidiagonal_neg_one_pow_div, if_neg hm, zero_smul]
      · rfl
    · intro p hp
      rcases not_and_or.1 hp with h | h <;> simp [s, h]
  have hc : ∀ j, S.invCoeff j = s 1 j := fun j => by
    have h1 : S.series * invOfUnit S.series 1 = 1 :=
      mul_invOfUnit _ 1 (by rw [S.constantCoeff_series, Units.val_one])
    rw [RMatrix.invCoeff, ← left_inv_eq_right_inv hinv h1, coeff_mk]
  refine ⟨S, fun j hj hj0 => ?_, by rw [hc]; simpa using hs 1 1⟩
  rw [hc]
  exact if_neg fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd) (not_le.2 hj)

/-- **One coefficient of the inverse may be changed.** -/
theorem exists_rMatrix_invCoeff_add (R : RMatrix η) {k : ℕ} (hk : 1 ≤ k) (δ : Module.End ℂ V)
    (hδ : ∀ u w, η (δ u) w + (-1) ^ k * η u (δ w) = 0) :
    ∃ R' : RMatrix η, (∀ j < k, R'.invCoeff j = R.invCoeff j) ∧
      R'.invCoeff k = R.invCoeff k + δ := by
  obtain ⟨S, hS, hSk⟩ := exists_rMatrix_exp_monomial hk δ hδ
  obtain ⟨T, hT⟩ := exists_rMatrix_mul R S
  have hinv : ∀ j, T.invCoeff j = ∑ p ∈ antidiagonal j, S.invCoeff p.1 * R.invCoeff p.2 := by
    intro j
    have hR1 : R.series * invOfUnit R.series 1 = 1 :=
      mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
    have hS1 : S.series * invOfUnit S.series 1 = 1 :=
      mul_invOfUnit _ 1 (by rw [S.constantCoeff_series, Units.val_one])
    have hT1 : T.series * invOfUnit T.series 1 = 1 :=
      mul_invOfUnit _ 1 (by rw [T.constantCoeff_series, Units.val_one])
    have h : T.series * (invOfUnit S.series 1 * invOfUnit R.series 1) = 1 := by
      rw [hT, mul_assoc, ← mul_assoc S.series, hS1, one_mul, hR1]
    have hleft : invOfUnit T.series 1 * T.series = 1 := by
      ext1 i
      rw [coeff_mul, coeff_one]
      exact sum_invCoeff_mul_coeff T i
    rw [RMatrix.invCoeff, left_inv_eq_right_inv hleft h, coeff_mul]
    rfl
  refine ⟨T, fun j hj => ?_, ?_⟩
  · rw [hinv, Finset.sum_eq_single (0, j)]
    · rw [invCoeff_zero, one_mul]
    · rintro ⟨a, b⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have ha : a ≠ 0 := fun h => hne (by simp only [Prod.mk.injEq]; omega)
      rw [hS a (by omega) ha, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add j)) h
  · rw [hinv, Finset.sum_eq_add (0, k) (k, 0) (by simp; omega) (fun p hp hne => ?_)
        (fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) h)
        (fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero k)) h)]
    · rw [invCoeff_zero, invCoeff_zero, hSk, one_mul, mul_one]
    · obtain ⟨a, b⟩ := p
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne
      rw [hS a (by omega) (by omega), zero_mul]

/-- **`R`-matrices agreeing to higher and higher order have a limit.** -/
theorem exists_rMatrix_limit (R : ℕ → RMatrix η)
    (h : ∀ k j, j ≤ k → (R (k + 1)).invCoeff j = (R k).invCoeff j) :
    ∃ S : RMatrix η, ∀ k j, j ≤ k → S.invCoeff j = (R k).invCoeff j := by
  have hinv : ∀ m k j, j ≤ k → k ≤ m → (R m).invCoeff j = (R k).invCoeff j := by
    intro m k j hj hkm
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hkm ih => rw [h m j (by omega), ih]
  have hser : ∀ m k j, j ≤ k → k ≤ m → coeff j (R m).series = coeff j (R k).series := by
    intro m k j hj hkm
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    have e : ∀ T : RMatrix η, coeff j T.series = (if j = 0 then 1 else 0) -
        ∑ p ∈ (antidiagonal j).erase (j, 0), coeff p.1 T.series * T.invCoeff p.2 := fun T => by
      rw [eq_sub_iff_add_eq, ← sum_coeff_mul_invCoeff T j,
        ← Finset.add_sum_erase _ _
          (Finset.HasAntidiagonal.mem_antidiagonal (a := (j, 0)) |>.2 (add_zero j)),
        invCoeff_zero, mul_one]
    rw [e, e]
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hlt : p.1 < j := by
      rcases p with ⟨a, b⟩
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne
      simp only at hp ⊢
      omega
    rw [ih p.1 hlt (by omega), hinv m k p.2 (by omega) hkm]
  let S : RMatrix η :=
    { series := mk fun j => coeff j (R j).series
      constantCoeff_series := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, coeff_zero_eq_constantCoeff_apply,
          (R 0).constantCoeff_series]
      symplectic := fun k u w => by
        rw [← (R k).symplectic k u w]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        simp only [coeff_mk]
        rw [hser k p.1 p.1 le_rfl (by omega), hser k p.2 p.2 le_rfl (by omega)] }
  refine ⟨S, fun k j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have e : ∀ T : RMatrix η, T.invCoeff j = (if j = 0 then 1 else 0) -
      ∑ p ∈ (antidiagonal j).erase (0, j), coeff p.1 T.series * T.invCoeff p.2 := fun T => by
    rw [eq_sub_iff_add_eq, ← sum_coeff_mul_invCoeff T j,
      ← Finset.add_sum_erase _ _
        (Finset.HasAntidiagonal.mem_antidiagonal (a := (0, j)) |>.2 (zero_add j)),
      coeff_zero_series, one_mul]
  rw [e, e]
  refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
  obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hlt : p.2 < j := by
    rcases p with ⟨a, b⟩
    simp only [ne_eq, Prod.mk.injEq, not_and] at hne
    simp only at hp ⊢
    omega
  rw [ih p.2 hlt (by omega)]
  show coeff p.1 (mk fun i => coeff i (R i).series) * _ = _
  rw [coeff_mk, hser k p.1 p.1 le_rfl (by omega)]

end StableMappingClass.Recon
