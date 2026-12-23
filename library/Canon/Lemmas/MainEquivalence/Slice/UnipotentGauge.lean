import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Unipotent gauge transformations with an integral result

Let the indices of matrices have degrees, and let `C = C₀ + a A + b B` be a connection over power
series with `C₀`, `A` and `B` in the degrees `0`, `1` and `-1`.  A unipotent matrix `N` of negative
degrees takes it to a connection whose entries of degree `-δ` are divisible by `X ^ (r * δ)`, for
all `δ > 0`.  If `B` is not exact and there are no horizontal matrices of negative degrees, then the
entries of `N` are divisible by the same powers, and `b` is divisible by `X ^ r`.

The proof compares leading terms, after a root of the variable has made their orders integral.

## Main results

* `Matrix.pow_dvd_of_gauge`
-/

open Matrix
open scoped PowerSeries

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The leading coefficient of a product. -/
theorem coeff_add_mul_of_dvd {f g : R⟦X⟧} {p q : ℕ} (hf : X ^ p ∣ f) (hg : X ^ q ∣ g) :
    coeff (p + q) (f * g) = coeff p f * coeff q g := by
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  have h : X ^ p * f * (X ^ q * g) = X ^ (p + q) * (f * g) := by ring
  have e (n : ℕ) (f : R⟦X⟧) : coeff n (X ^ n * f) = constantCoeff f := by
    simpa using coeff_X_pow_mul f n 0
  rw [h, e, e, e, map_mul]

/-- Products of series of large orders. -/
theorem coeff_mul_eq_zero_of_dvd {f g : R⟦X⟧} {p q m : ℕ} (hf : X ^ p ∣ f) (hg : X ^ q ∣ g)
    (hm : m < p + q) : coeff m (f * g) = 0 :=
  X_pow_dvd_iff.1 ((pow_add (X : R⟦X⟧) p q).symm ▸ mul_dvd_mul hf hg) m hm

end PowerSeries

namespace Matrix

open PowerSeries

/-- Entries of products with equal terms. -/
theorem mul_apply_congr {R ι : Type*} [CommRing R] [Fintype ι] {P Q P' Q' : Matrix ι ι R} {i j : ι}
    (h : ∀ l, P i l * Q l j = P' i l * Q' l j) : (P * Q) i j = (P' * Q') i j := by
  simp only [mul_apply, h]

variable {E ν : Type*} [Field E] [Fintype ν] [DecidableEq ν]
  (D : Derivation ℤ E E) (d : ν → ℤ) {C₀ A B : Matrix ν ν E} (hC₀ : ∀ i j, d i ≠ d j → C₀ i j = 0)
  (hA : ∀ i j, d i ≠ d j + 1 → A i j = 0) (hB : ∀ i j, d i + 1 ≠ d j → B i j = 0)
  (h : ∀ (Y : Matrix ν ν E) (β : E), D β = 0 → (∀ i j, d j ≤ d i → Y i j = 0) →
    Y.map D = C₀ * Y - Y * C₀ + β • B → Y = 0 ∧ β = 0)
  {a b : E⟦X⟧} (hb : ∀ m, D (coeff m b) = 0) {N C' : Matrix ν ν E⟦X⟧}
  (hN : ∀ i j, d j ≤ d i → N i j = if i = j then 1 else 0)
  (hD : ∀ i j m, D (coeff m (N i j)) = coeff m
    (((C₀.map C + a • A.map C + b • B.map C) * N - N * C') i j))
  {r : ℕ} (hC' : ∀ i j, d i < d j → X ^ (r * (d j - d i).toNat) ∣ C' i j)
  (h0 : (X ∣ b ∧ ∀ i j, d i < d j → X ∣ N i j) ∨ X ∣ a ∧ ∀ i j, d j < d i → X ∣ C' i j)

include hC₀ hA hB h hb hN hD hC' h0

/-- The leading terms of a gauge transformation with an integral result vanish. -/
theorem leading_eq_zero_of_gauge {n : ℕ} (hn : n < r) (hbn : X ^ n ∣ b)
    (hNn : ∀ i j, d i < d j → X ^ (n * (d j - d i).toNat) ∣ N i j) :
    coeff n b = 0 ∧ ∀ i j, d i < d j → coeff (n * (d j - d i).toNat) (N i j) = 0 := by
  let Y : Matrix ν ν E := fun i j => coeff (n * (d j - d i).toNat) (N i j)
  have hY (i j) (hij : d j ≤ d i) : Y i j = (1 : Matrix ν ν E) i j := by
    have e : (d j - d i).toNat = 0 := by omega
    simp only [Y, e, mul_zero, hN i j hij, one_apply]
    split <;> simp
  have hNn' (i j) : X ^ (n * (d j - d i).toNat) ∣ N i j := by
    by_cases hij : d i < d j
    · exact hNn i j hij
    · have e : (d j - d i).toNat = 0 := by omega
      simp [e]
  have z₁ (l j) (hlj : d l < d j) : constantCoeff a * constantCoeff (N l j) = 0 := by
    rcases h0 with ⟨-, h0⟩ | ⟨h0, -⟩
    · rw [X_dvd_iff.1 (h0 l j hlj), mul_zero]
    · rw [X_dvd_iff.1 h0, zero_mul]
  have z₂ (i l j) (hil : d i < d l) (hjl : d j < d l) :
      constantCoeff (N i l) * constantCoeff (C' l j) = 0 := by
    rcases h0 with ⟨-, h0⟩ | ⟨-, h0⟩
    · rw [X_dvd_iff.1 (h0 i l hil), zero_mul]
    · rw [X_dvd_iff.1 (h0 l j hjl), mul_zero]
  have hc (i l) : (C₀.map C + a • A.map C + b • B.map C) i l =
      C (C₀ i l) + a * C (A i l) + b * C (B i l) := by simp [Matrix.smul_apply]
  have hC₁ (l j) (hlj : d l = d j) : constantCoeff (C' l j) = C₀ l j := by
    have e := hD l j 0
    have e₀ : D (coeff 0 (N l j)) = 0 := by
      rw [hN l j hlj.ge]
      split <;> simp
    rw [e₀, sub_apply, map_sub, mul_apply, mul_apply, map_sum, map_sum,
      Finset.sum_eq_single j (fun m _ hm => ?_) (by simp),
      Finset.sum_eq_single l (fun m _ hm => ?_) (by simp), hN j j le_rfl, hN l l le_rfl, if_pos rfl,
      if_pos rfl, mul_one, one_mul, hc, hA l j (by omega), hB l j (by omega)] at e
    · exact (sub_eq_zero.1 (by simpa using e.symm)).symm
    · rw [coeff_zero_eq_constantCoeff_apply, map_mul]
      rcases lt_or_ge (d l) (d m) with h' | h'
      · exact z₂ l m j h' (hlj ▸ h')
      · rw [hN l m h', if_neg hm.symm, map_zero, zero_mul]
    · rw [coeff_zero_eq_constantCoeff_apply, map_mul, hc]
      rcases lt_or_ge (d m) (d j) with h' | h'
      · rw [hC₀ l m (by omega), hB l m (by omega)]
        simp [mul_comm, mul_left_comm, z₁ m j h']
      · rw [hN m j h', if_neg hm, map_zero, mul_zero]
  have t₁ (i j) (hij : d i < d j) (l) : coeff (n * (d j - d i).toNat)
      ((C₀.map C + a • A.map C + b • B.map C) i l * N l j) =
        C₀ i l * Y l j + coeff n b * (B i l * Y l j) := by
    rw [hc]
    obtain h' | h' | h' | h' : d l = d i ∨ d i = d l + 1 ∨ d i + 1 = d l ∨
      (d i ≠ d l ∧ d i ≠ d l + 1 ∧ d i + 1 ≠ d l) := by omega
    · rw [hA i l (by omega), hB i l (by omega)]
      simp [Y, h']
    · have e : coeff (n * (d j - d i).toNat) (a * C (A i l) * N l j) = 0 := by
        rcases n.eq_zero_or_pos with rfl | hn'
        · simp [mul_right_comm, z₁ l j (by omega)]
        · have hlt : n * (d j - d i).toNat < n * (d j - d l).toNat :=
            Nat.mul_lt_mul_of_pos_left (by omega) hn'
          exact coeff_mul_eq_zero_of_dvd (p := 0) (by simp) (hNn' l j) (by omega)
      rw [hC₀ i l (by omega), hB i l (by omega)]
      simpa using e
    · have e : n * (d j - d i).toNat = n + n * (d j - d l).toNat := by
        rw [show (d j - d i).toNat = 1 + (d j - d l).toNat by omega, mul_add, mul_one]
      have e' : coeff (n * (d j - d i).toNat) (b * C (B i l) * N l j) =
          coeff n b * B i l * Y l j := by
        rw [e, coeff_add_mul_of_dvd (hbn.mul_right _) (hNn' l j), coeff_mul_C]
      rw [hC₀ i l (by omega), hA i l (by omega)]
      simpa [mul_assoc] using e'
    · rw [hC₀ i l h'.1, hA i l h'.2.1, hB i l h'.2.2]
      simp
  have t₂ (i j) (hij : d i < d j) (l) : coeff (n * (d j - d i).toNat) (N i l * C' l j) =
      Y i l * C₀ l j := by
    obtain h' | h' | h' | h' : d l ≤ d i ∨ (d i < d l ∧ d l < d j) ∨ (d i < d l ∧ d l = d j) ∨
      (d i < d l ∧ d j < d l) := by omega
    · rw [hC₀ l j (by omega), mul_zero, hN i l h']
      split
      · subst i
        rw [one_mul]
        exact X_pow_dvd_iff.1 (hC' l j hij) _ (Nat.mul_lt_mul_of_pos_right hn (by omega))
      · simp
    · have hlt : n * (d j - d l).toNat < r * (d j - d l).toNat :=
        Nat.mul_lt_mul_of_pos_right hn (by omega)
      have e : n * (d j - d i).toNat = n * (d l - d i).toNat + n * (d j - d l).toNat := by
        rw [← mul_add]
        exact congrArg _ (by omega)
      rw [hC₀ l j (by omega), mul_zero]
      exact coeff_mul_eq_zero_of_dvd (hNn' i l) (hC' l j h'.2) (by omega)
    · have e := coeff_add_mul_of_dvd (q := 0) (hNn' i l) (show X ^ 0 ∣ C' l j by simp)
      rw [← hC₁ l j h'.2, ← h'.2]
      simpa using e
    · rw [hC₀ l j (by omega), mul_zero]
      rcases n.eq_zero_or_pos with rfl | hn'
      · simpa using z₂ i l j h'.1 h'.2
      · have hlt : n * (d j - d i).toNat < n * (d l - d i).toNat :=
          Nat.mul_lt_mul_of_pos_left (by omega) hn'
        exact coeff_mul_eq_zero_of_dvd (q := 0) (hNn' i l) (by simp) (by omega)
  have key : Y.map D = C₀ * Y - Y * C₀ + coeff n b • (B * Y) := by
    ext i j
    rcases lt_or_ge (d i) (d j) with hij | hij
    · have e := hD i j (n * (d j - d i).toNat)
      rw [sub_apply, map_sub, mul_apply, mul_apply, map_sum, map_sum,
        Finset.sum_congr rfl fun l _ => t₁ i j hij l, Finset.sum_congr rfl fun l _ => t₂ i j hij l,
        Finset.sum_add_distrib, ← Finset.mul_sum] at e
      rw [map_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, mul_apply, mul_apply, mul_apply]
      exact e.trans (by ring)
    · have e₁ : (C₀ * Y) i j = C₀ i j := by
        refine (mul_apply_congr fun l => ?_).trans (congr_fun₂ (mul_one C₀) i j)
        by_cases hil : d i = d l
        · rw [hY l j (by omega)]
        · rw [hC₀ i l hil, zero_mul, zero_mul]
      have e₂ : (Y * C₀) i j = C₀ i j := by
        refine (mul_apply_congr fun l => ?_).trans (congr_fun₂ (one_mul C₀) i j)
        by_cases hlj : d l = d j
        · rw [hY i l (by omega)]
        · rw [hC₀ l j hlj, mul_zero, mul_zero]
      have e₃ : (B * Y) i j = 0 := by
        rw [mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hil : d i + 1 = d l
        · rw [hY l j (by omega), one_apply_ne (by rintro rfl; omega), mul_zero]
        · rw [hB i l hil, zero_mul]
      rw [map_apply, hY i j hij, add_apply, sub_apply, smul_apply, e₁, e₂, e₃, one_apply]
      split <;> simp
  have hβ : coeff n b = 0 := by
    let Y₁ : Matrix ν ν E := fun i j => if d j = d i + 1 then Y i j else 0
    refine (h Y₁ _ (hb n) (fun i j hij => if_neg (by omega)) ?_).2
    ext i j
    rw [map_apply, add_apply, sub_apply, smul_apply]
    by_cases hij : d j = d i + 1
    · have e₁ : (C₀ * Y₁) i j = (C₀ * Y) i j := mul_apply_congr fun l => by
        by_cases hil : d i = d l
        · rw [show Y₁ l j = Y l j from if_pos (by omega)]
        · rw [hC₀ i l hil, zero_mul, zero_mul]
      have e₂ : (Y₁ * C₀) i j = (Y * C₀) i j := mul_apply_congr fun l => by
        by_cases hlj : d l = d j
        · rw [show Y₁ i l = Y i l from if_pos (by omega)]
        · rw [hC₀ l j hlj, mul_zero, mul_zero]
      have e₃ : (B * Y) i j = B i j := by
        refine (mul_apply_congr fun l => ?_).trans (congr_fun₂ (mul_one B) i j)
        by_cases hil : d i + 1 = d l
        · rw [hY l j (by omega)]
        · rw [hB i l hil, zero_mul, zero_mul]
      rw [e₁, e₂, ← e₃, show Y₁ i j = Y i j from if_pos hij]
      exact congr_fun₂ key i j
    · have e₁ : (C₀ * Y₁) i j = 0 := by
        refine (mul_apply_congr fun l => ?_).trans (congr_fun₂ (mul_zero C₀) i j)
        by_cases hil : d i = d l
        · exact congrArg _ (if_neg (by omega))
        · rw [hC₀ i l hil, zero_mul, zero_mul]
      have e₂ : (Y₁ * C₀) i j = 0 := by
        refine (mul_apply_congr fun l => ?_).trans (congr_fun₂ (zero_mul C₀) i j)
        by_cases hlj : d l = d j
        · exact congrArg (· * _) (if_neg (by omega))
        · rw [hC₀ l j hlj, mul_zero, mul_zero]
      rw [e₁, e₂, hB i j (by omega), show Y₁ i j = 0 from if_neg hij]
      simp
  refine ⟨hβ, fun i j hij => ?_⟩
  rw [hβ, zero_smul, add_zero] at key
  have hY₁ : Y - 1 = 0 := by
    refine (h (Y - 1) 0 (map_zero D) (fun i j hij => ?_) ?_).1
    · rw [sub_apply, hY i j hij, sub_self]
    · have e : (1 : Matrix ν ν E).map D = 0 := by
        ext i j
        rw [map_apply, one_apply]
        split <;> simp
      rw [Matrix.map_sub _ (map_sub D), e, key]
      simp [mul_sub, sub_mul]
  exact (congr_fun₂ (sub_eq_zero.1 hY₁) i j).trans (one_apply_ne (by rintro rfl; omega))

/-- **A unipotent gauge transformation with an integral result is integral.** -/
theorem pow_dvd_of_gauge :
    X ^ r ∣ b ∧ ∀ i j, d i < d j → X ^ (r * (d j - d i).toNat) ∣ N i j := by
  obtain ⟨L, hL, hdL⟩ : ∃ L : ℕ, L ≠ 0 ∧ ∀ i j, d i < d j → (d j - d i).toNat ∣ L := by
    refine ⟨∏ p : ν × ν, max 1 (d p.2 - d p.1).toNat,
      Finset.prod_ne_zero_iff.2 fun p _ => by omega, fun i j hij => ?_⟩
    have e := Finset.dvd_prod_of_mem (fun p : ν × ν => max 1 (d p.2 - d p.1).toNat)
      (Finset.mem_univ (i, j))
    rwa [max_eq_right (by dsimp only; omega)] at e
  let ψ : E⟦X⟧ →ₐ[E] E⟦X⟧ := expand L hL
  have hψ (f : E⟦X⟧) (n : ℕ) (hf : X ^ n ∣ f) : X ^ (L * n) ∣ ψ f := by
    simpa [ψ, pow_mul] using map_dvd ψ hf
  have hψX {f : E⟦X⟧} (hf : X ∣ f) : X ∣ ψ f := by
    rw [X_dvd_iff] at hf ⊢
    exact (constantCoeff_expand L hL f).trans hf
  have hψD {f g : E⟦X⟧} (hf : ∀ m, D (coeff m f) = coeff m g) (m : ℕ) :
      D (coeff m (ψ f)) = coeff m (ψ g) := by
    rw [coeff_expand, coeff_expand]
    split
    · exact hf _
    · exact map_zero D
  have hψC (c : E) : ψ (C c) = C c := expand_C L hL c
  have hN' (i j) (hij : d j ≤ d i) : (N.map ψ) i j = if i = j then 1 else 0 := by
    rw [map_apply, hN i j hij]
    split <;> simp
  have hD' (i j m) : D (coeff m ((N.map ψ) i j)) = coeff m (((C₀.map C + ψ a • A.map C +
      ψ b • B.map C) * N.map ψ - N.map ψ * C'.map ψ) i j) := by
    rw [map_apply, hψD (hD i j) m]
    simp only [sub_apply, mul_apply, map_sub, map_sum, map_mul, map_apply, add_apply, smul_apply,
      smul_eq_mul, map_add, hψC]
  have key (n : ℕ) (hn : n ≤ L * r) : X ^ n ∣ ψ b ∧
      ∀ i j, d i < d j → X ^ (n * (d j - d i).toNat) ∣ ψ (N i j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      obtain ⟨h₃, h₄⟩ := leading_eq_zero_of_gauge D d hC₀ hA hB h (a := ψ a) (b := ψ b)
        (N := N.map ψ) (C' := C'.map ψ) (r := L * r) (fun m => (hψD (g := 0) (by simpa using hb)
          m).trans (by simp)) hN' hD' (fun i j hij => mul_assoc L r _ ▸ hψ _ _ (hC' i j hij))
        (h0.imp (fun h => ⟨hψX h.1, fun i j hij => hψX (h.2 i j hij)⟩)
          fun h => ⟨hψX h.1, fun i j hij => hψX (h.2 i j hij)⟩) hn h₁ h₂
      refine ⟨X_pow_dvd_iff.2 fun m hm => ?_, fun i j hij => X_pow_dvd_iff.2 fun m hm => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact X_pow_dvd_iff.1 h₁ m hm
        · exact h₃
      · by_cases hLm : L ∣ m
        · obtain ⟨m, rfl⟩ := (hdL i j hij).trans hLm
          rw [mul_comm] at hm ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_mul_lt_mul_right hm) with hm | rfl
          · exact X_pow_dvd_iff.1 (h₂ i j hij) _ (Nat.mul_lt_mul_of_pos_right hm (by omega))
          · exact h₄ i j hij
        · exact coeff_expand_of_not_dvd L hL _ hLm
  obtain ⟨h₁, h₂⟩ := key (L * r) le_rfl
  have e (f : E⟦X⟧) (m : ℕ) : coeff m f = coeff (L * m) (ψ f) := (coeff_expand_mul L hL f m).symm
  refine ⟨X_pow_dvd_iff.2 fun m hm => ?_, fun i j hij => X_pow_dvd_iff.2 fun m hm => ?_⟩
  · rw [e]
    exact X_pow_dvd_iff.1 h₁ _ (Nat.mul_lt_mul_of_pos_left hm (Nat.pos_of_ne_zero hL))
  · rw [e]
    refine X_pow_dvd_iff.1 (h₂ i j hij) _ ?_
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hm (Nat.pos_of_ne_zero hL)

end Matrix
