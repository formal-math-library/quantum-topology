import Canon.Lemmas.ModularData.ClassEquation
import Canon.Lemmas.ModularData.Kronecker
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Burnside's argument for the fusion rule of a braided fusion category

Let `N` be the fusion rule of a braided spherical fusion category whose simple objects have
positive integral dimensions `n x`, with the numerical data of its Drinfeld centre
(`ModularData.IsCenterData`), over a field of characteristic zero.

* `IsCenterData.sum_sq_dvd_sum_sq`: for a set of labels closed under the fusion rule, the sum
  of the squares of the dimensions of its members divides the sum over all labels.
* `IsCenterData.exists_eq_one_or_isFusionClosed`: if the sum of the squares of the dimensions
  is a product of two prime powers and there is a label other than the unit, then some label
  other than the unit has dimension one, or some set of labels closed under the fusion rule is
  neither the unit alone nor everything.

The second statement is Burnside's argument for groups of order `p ^ a * q ^ b`, carried out
with the class equation of `Canon.Lemmas.ModularData.ClassEquation`: a character `χ` other
than the dimension whose class has prime power size `c(χ)` is, by the integrality of
`c(χ) χ(x) / n x` and Kronecker's theorem, zero or of absolute value `n x` at every label whose
dimension is prime to `c(χ)`, and the orthogonality of `χ` to the dimension function gives a
label other than the unit at which its absolute value is the dimension; the labels with this
property are closed under the fusion rule.
-/

namespace ModularData

open Finset

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {N : I → I → I → ℕ} {dual : I → I} {one : I} {n : I → ℕ}
variable {M : J → J → J → ℕ} {dualJ : J → J} {oneJ : J}
variable {Fm : J → I → ℕ} {g : I → J}

section Complex

variable {S : Matrix J J ℂ} {dJ : J → ℂ}

/-- The dimensions of centre data with integral dimensions are positive. -/
private theorem IsCenterData.natDim_pos
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g) (x : I) :
    0 < n x :=
  Nat.pos_of_ne_zero fun h0 => h.d_ne_zero x (by simp [h0])

/-- The integral dimension function is multiplicative over the real numbers. -/
private theorem IsCenterData.natDim_mul
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g) (x y : I) :
    (n x : ℝ) * n y = ∑ z, (N x y z : ℝ) * n z := by
  have h1 : (n x : ℂ) * n y = ∑ z, (N x y z : ℂ) * n z := h.hd x y
  have h2 : n x * n y = ∑ z, N x y z * n z := by exact_mod_cast h1
  exact_mod_cast h2

/-- The unit label has integral dimension one. -/
private theorem IsCenterData.natDim_one
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g) : n one = 1 := by
  have h1 : (n one : ℂ) = 1 := h.hd1
  exact_mod_cast h1

/-- Dual labels have the same integral dimension. -/
private theorem IsCenterData.natDim_dual
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g) (x : I) :
    n (dual x) = n x := by
  have h1 : (n (dual x) : ℂ) = n x := h.hddual x
  exact_mod_cast h1

/-- **Burnside's lemma.** Let `χ` be a character of the fusion rule and `c` a positive integer
such that `c * χ x / n x` is an algebraic integer.  If `c` is prime to `n x`, then `χ x` is zero
or has absolute value `n x`. -/
theorem IsCenterData.eq_zero_or_norm_eq_of_coprime
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g)
    {χ : I → ℂ} (hχ : ∀ x y, χ x * χ y = ∑ z, (N x y z : ℂ) * χ z) (hχ1 : χ one = 1)
    {c : ℕ} {x : I} (hc : IsIntegral ℤ ((c : ℂ) * χ x / n x)) (hcop : Nat.Coprime c (n x)) :
    χ x = 0 ∨ ‖χ x‖ = n x := by
  have hχ0 : χ ≠ 0 := fun h0 => by
    have h1 := congrFun h0 one
    rw [hχ1] at h1
    exact one_ne_zero h1
  have hnpos : 0 < n x := h.natDim_pos x
  have hn0 : (n x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  have hnR : (0 : ℝ) < n x := Nat.cast_pos.mpr hnpos
  have hint : IsIntegral ℤ (χ x) := isIntegral_of_mul_eq_sum hχ hχ0 x
  obtain ⟨u, v, huv⟩ : IsCoprime (c : ℤ) (n x : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hα : IsIntegral ℤ (χ x / n x) := by
    have huv' : (u : ℂ) * c + v * n x = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) huv
    have e : χ x / n x = (u : ℂ) * ((c : ℂ) * χ x / n x) + (v : ℂ) * χ x := by
      field_simp
      linear_combination (-χ x) * huv'
    rw [e]
    exact ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := u)).mul hc).add
      ((isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := v)).mul hint)
  by_cases h0 : χ x = 0
  · exact Or.inl h0
  right
  have hα0 : χ x / n x ≠ 0 := div_ne_zero h0 hn0
  have hnorm : ‖χ x / n x‖ = 1 := by
    refine norm_eq_one_of_isIntegral_of_forall_aeval hα hα0 fun r hr => ?_
    let P : MvPolynomial I ℚ := MvPolynomial.C (1 / (n x : ℚ)) * MvPolynomial.X x
    have hP : ∀ ψ : I → ℂ, MvPolynomial.aeval ψ P = ψ x / n x := fun ψ => by
      simp [P, div_eq_inv_mul]
    rw [← hP χ] at hr
    obtain ⟨χ', hχ', -, rfl⟩ := exists_mul_eq_sum_of_aeval_minpoly hχ hχ0 P hr
    rw [hP χ', norm_div, Complex.norm_natCast, div_le_one hnR]
    exact norm_le_of_mul_eq_sum (δ := fun x => (n x : ℝ)) h.natDim_mul
      (fun x => Nat.cast_pos.mpr (h.natDim_pos x)) hχ' x
  rwa [norm_div, Complex.norm_natCast, div_eq_one_iff_eq hnR.ne'] at hnorm

/-- A natural number other than one that divides `p ^ a * q ^ b` and is not divisible by a
prime divisor of `p ^ a * q ^ b` is a positive power of a prime. -/
private theorem exists_prime_pow_eq_of_dvd_of_not_dvd {p q a b l m : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hl : l.Prime) (hlD : l ∣ p ^ a * q ^ b) (hm : m ∣ p ^ a * q ^ b)
    (hm1 : m ≠ 1) (hlm : ¬ l ∣ m) : ∃ r i : ℕ, r.Prime ∧ i ≠ 0 ∧ m = r ^ i := by
  rcases (Nat.Prime.dvd_mul hl).mp hlD with hlp | hlq
  · have hlp' : l = p := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hlp)
    subst hlp'
    have hcop : Nat.Coprime m (l ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlm).symm
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).mp (hcop.dvd_of_dvd_mul_left hm)
    refine ⟨q, i, hq, fun h0 => hm1 (by rw [hi, h0, pow_zero]), hi⟩
  · have hlq' : l = q := (Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow hlq)
    subst hlq'
    have hcop : Nat.Coprime m (l ^ b) :=
      Nat.Coprime.pow_right b ((Nat.Prime.coprime_iff_not_dvd hl).mpr hlm).symm
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp (hcop.dvd_of_dvd_mul_right hm)
    refine ⟨p, i, hp, fun h0 => hm1 (by rw [hi, h0, pow_zero]), hi⟩

/-- The inverse of a prime number, with a sign, is not an algebraic integer. -/
private theorem not_isIntegral_neg_one_div_prime {r : ℕ} (hr : r.Prime) :
    ¬ IsIntegral ℤ (-1 / (r : ℂ)) := by
  intro hint
  have e : (-1 / (r : ℂ)) = algebraMap ℚ ℂ (-1 / (r : ℚ)) := by simp
  rw [e, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have h1 : (y : ℚ) * r = -1 := by
    have : (y : ℚ) = -1 / (r : ℚ) := by simpa using hy
    rw [this]
    field_simp
  have h2 : y * (r : ℤ) = -1 := by exact_mod_cast h1
  have h3 : (r : ℤ) ∣ 1 := ⟨-y, by linarith⟩
  have h4 : r ∣ 1 := by exact_mod_cast h3
  exact hr.one_lt.ne' (Nat.dvd_one.mp h4)

/-- **Burnside's step over the complex numbers.** -/
theorem IsCenterData.exists_eq_one_or_isFusionClosed_complex
    (h : IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S dJ Fm g)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hD : ∑ x, n x ^ 2 = p ^ a * q ^ b)
    (hI : ∃ x, x ≠ one) :
    (∃ x, x ≠ one ∧ n x = 1) ∨
      ∃ P : I → Prop, IsFusionClosed N dual one P ∧ (∃ x, P x ∧ x ≠ one) ∧ ∃ x, ¬ P x := by
  classical
  obtain ⟨X, c, hX, hc, hcν, hsum, -⟩ := h.exists_classEquation
  have hνX : (fun x => (n x : ℂ)) ∈ X := (hX _).mpr ⟨h.hd, h.hd1⟩
  have hδ : ∀ x y, (n x : ℝ) * n y = ∑ z, (N x y z : ℝ) * n z := h.natDim_mul
  have hδpos : ∀ x, (0 : ℝ) < n x := fun x => Nat.cast_pos.mpr (h.natDim_pos x)
  have hδ1 : (n one : ℝ) = 1 := by rw [h.natDim_one, Nat.cast_one]
  have hδdual : ∀ x, (n (dual x) : ℝ) = n x := fun x => by rw [h.natDim_dual]
  -- a character whose absolute value is the dimension everywhere has a class of size one
  have hone : ∀ χ ∈ X, (∀ x, ‖χ x‖ = (n x : ℝ)) → c χ = 1 := by
    intro χ hχX hnorm
    obtain ⟨hχ, hχ1⟩ := (hX χ).mp hχX
    have hχ0 : χ ≠ 0 := fun h0 => by
      have h1 := congrFun h0 one
      rw [hχ1] at h1
      exact one_ne_zero h1
    obtain ⟨-, hcod, -, -⟩ := hc χ hχX
    rw [sum_mul_dual_eq_sum_norm_sq h.hdual h.hfrob h.hcomm hχ hχ0] at hcod
    have h1 : ((∑ x, ‖χ x‖ ^ 2 : ℝ) : ℂ) = ∑ x, (n x : ℂ) ^ 2 := by
      rw [sum_congr rfl fun x _ => by rw [hnorm x]]
      push_cast
      rfl
    rw [h1] at hcod
    have h2 : (∑ x, (n x : ℂ) ^ 2) ≠ 0 := by
      have h3 : (∑ x, (n x : ℂ) ^ 2) = ((∑ x, n x ^ 2 : ℕ) : ℂ) := by push_cast; rfl
      rw [h3, Nat.cast_ne_zero]
      have h4 : n one ^ 2 ≤ ∑ x, n x ^ 2 :=
        single_le_sum (f := fun x => n x ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ one)
      rw [h.natDim_one] at h4
      omega
    have h5 : (c χ : ℂ) = 1 := mul_right_cancel₀ h2 (by rw [hcod, one_mul])
    exact_mod_cast h5
  by_cases hcase : ∃ χ ∈ X, χ ≠ (fun x => (n x : ℂ)) ∧ c χ = 1
  · -- a second character with a class of size one
    obtain ⟨χ, hχX, hχν, hcχ⟩ := hcase
    obtain ⟨hχ, hχ1⟩ := (hX χ).mp hχX
    have hχ0 : χ ≠ 0 := fun h0 => by
      have h1 := congrFun h0 one
      rw [hχ1] at h1
      exact one_ne_zero h1
    obtain ⟨-, hcod, -, -⟩ := hc χ hχX
    rw [hcχ, Nat.cast_one, one_mul,
      sum_mul_dual_eq_sum_norm_sq h.hdual h.hfrob h.hcomm hχ hχ0] at hcod
    have hsumsq : ∑ x, ‖χ x‖ ^ 2 = ∑ x, (n x : ℝ) ^ 2 := by
      apply Complex.ofReal_injective
      rw [hcod]
      push_cast
      rfl
    have hnorm : ∀ x, ‖χ x‖ = (n x : ℝ) :=
      forall_norm_eq_of_sum_eq (δ := fun x => (n x : ℝ)) hδ hδpos hχ hsumsq
    have hclosed : IsFusionClosed N dual one fun x => χ x = ((n x : ℝ) : ℂ) :=
      isFusionClosed_eq (δ := fun x => (n x : ℝ)) h.hdual h.hfrob h.hcomm hδ hδpos hδ1 hδdual
        hχ hχ1
    by_cases hker : ∃ x, χ x = ((n x : ℝ) : ℂ) ∧ x ≠ one
    · right
      refine ⟨_, hclosed, hker, ?_⟩
      by_contra hall
      push Not at hall
      exact hχν (funext fun x => by rw [hall x]; simp)
    · left
      push Not at hker
      obtain ⟨x, hx⟩ := hI
      refine ⟨x, hx, ?_⟩
      have h1 : (n x : ℝ) = 1 :=
        forall_eq_one_of_forall_norm_eq (δ := fun x => (n x : ℝ)) h.hdual h.hN1 h.hfrob
          h.hcomm hδ hδpos hδ1 hδdual hχ hχ1 hnorm hker x
      exact_mod_cast h1
  · -- every other character has a class of size other than one
    push Not at hcase
    right
    have hDge : 2 ≤ ∑ x, n x ^ 2 := by
      obtain ⟨x, hx⟩ := hI
      have h1 : ∑ y ∈ ({one, x} : Finset I), n y ^ 2 ≤ ∑ y, n y ^ 2 :=
        sum_le_sum_of_subset (subset_univ _)
      rw [sum_pair (Ne.symm hx)] at h1
      have h2 := Nat.one_le_pow 2 _ (h.natDim_pos one)
      have h3 := Nat.one_le_pow 2 _ (h.natDim_pos x)
      omega
    have hsplit : 1 + ∑ χ ∈ X.erase (fun x => (n x : ℂ)), c χ = ∑ x, n x ^ 2 := by
      rw [← hsum, ← add_sum_erase X c hνX, hcν]
    obtain ⟨l, hl, hlD⟩ : ∃ l : ℕ, l.Prime ∧ l ∣ ∑ x, n x ^ 2 :=
      ⟨_, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
    obtain ⟨χ, hχmem, hlχ⟩ : ∃ χ ∈ X.erase (fun x => (n x : ℂ)), ¬ l ∣ c χ := by
      by_contra hall
      push Not at hall
      have h1 : l ∣ ∑ χ ∈ X.erase (fun x => (n x : ℂ)), c χ := dvd_sum hall
      have h2 : l ∣ 1 := (Nat.dvd_add_left h1).mp (hsplit ▸ hlD)
      exact hl.one_lt.ne' (Nat.dvd_one.mp h2)
    have hχX : χ ∈ X := mem_of_mem_erase hχmem
    have hχν : χ ≠ (fun x => (n x : ℂ)) := ne_of_mem_erase hχmem
    obtain ⟨hχ, hχ1⟩ := (hX χ).mp hχX
    obtain ⟨-, -, hcdvd, hcint⟩ := hc χ hχX
    obtain ⟨r, i, hr, hi, hcr⟩ := exists_prime_pow_eq_of_dvd_of_not_dvd hp hq hl (hD ▸ hlD)
      (hD ▸ hcdvd) (hcase χ hχX hχν) hlχ
    have hχ0 : χ ≠ 0 := fun h0 => by
      have h1 := congrFun h0 one
      rw [hχ1] at h1
      exact one_ne_zero h1
    have hclosed : IsFusionClosed N dual one fun x => ‖χ x‖ = (n x : ℝ) :=
      isFusionClosed_norm_eq (δ := fun x => (n x : ℝ)) h.hdual h.hfrob h.hcomm hδ hδpos hδ1
        hδdual hχ hχ1
    refine ⟨_, hclosed, ?_, ?_⟩
    · -- the orthogonality of `χ` to the dimension gives a label where the bound is attained
      by_contra hnone
      push Not at hnone
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
      have horth : ∑ x, χ x * (n (dual x) : ℂ) = 0 :=
        sum_mul_dual_eq_zero_of_ne h.hdual h.hfrob h.hcomm hχ h.hd hχν
      have hterm : ∀ x, x ≠ one → IsIntegral ℤ (χ x * (n (dual x) : ℂ) / r) := by
        intro x hx
        rw [h.natDim_dual]
        by_cases hrx : r ∣ n x
        · obtain ⟨m, hm⟩ := hrx
          have e : χ x * (n x : ℂ) / r = χ x * (m : ℂ) := by
            rw [hm]
            push_cast
            field_simp
          rw [e]
          exact (isIntegral_of_mul_eq_sum hχ hχ0 x).mul isIntegral_algebraMap
        · have hcop : Nat.Coprime (c χ) (n x) := by
            rw [hcr]
            exact Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrx)
          rcases h.eq_zero_or_norm_eq_of_coprime hχ hχ1 (hcint x) hcop with h0 | h1
          · rw [h0, zero_mul, zero_div]
            exact isIntegral_zero
          · exact absurd (hnone x h1) hx
      have hint : IsIntegral ℤ (∑ x ∈ univ.erase one, χ x * (n (dual x) : ℂ) / r) :=
        IsIntegral.sum _ fun x hx => hterm x (ne_of_mem_erase hx)
      have e : ∑ x ∈ univ.erase one, χ x * (n (dual x) : ℂ) / r = -1 / r := by
        rw [← sum_div]
        congr 1
        have h1 := add_sum_erase univ (fun x => χ x * (n (dual x) : ℂ)) (mem_univ one)
        rw [horth, hχ1, h.natDim_dual, h.natDim_one, Nat.cast_one, one_mul] at h1
        linear_combination h1
      rw [e] at hint
      exact not_isIntegral_neg_one_div_prime hr hint
    · -- the bound is not attained everywhere
      by_contra hall
      push Not at hall
      exact hcase χ hχX hχν (hone χ hχX hall)

end Complex

variable {k : Type*} [Field k] [CharZero k] {S : Matrix J J k} {dJ : J → k}

/-- Centre data with integral dimensions over a field of characteristic zero give centre data
with the same dimensions over the complex numbers. -/
theorem IsCenterData.exists_complex_natCast
    (h : IsCenterData N dual one (fun x => (n x : k)) M dualJ oneJ S dJ Fm g) :
    ∃ (S' : Matrix J J ℂ) (dJ' : J → ℂ),
      IsCenterData N dual one (fun x => (n x : ℂ)) M dualJ oneJ S' dJ' Fm g := by
  obtain ⟨K, φ, d₀, S₀, dJ₀, hd₀, -, -, h'⟩ := h.exists_complex
  refine ⟨S₀.map φ, fun z => φ (dJ₀ z), ?_⟩
  have hd : ∀ x, d₀ x = (n x : K) := fun x => Subtype.ext (by rw [hd₀]; simp)
  have hfun : (fun x => φ (d₀ x)) = fun x => (n x : ℂ) := funext fun x => by rw [hd x, map_natCast]
  rwa [hfun] at h'

/-- **Lagrange's theorem for fusion subcategories.** For centre data with integral dimensions
`n` over a field of characteristic zero and a set `P` of labels closed under the fusion rule,
the sum of the `n x ^ 2` over `P` divides the sum over all labels. -/
theorem IsCenterData.sum_sq_dvd_sum_sq
    (h : IsCenterData N dual one (fun x => (n x : k)) M dualJ oneJ S dJ Fm g)
    {P : I → Prop} [DecidablePred P] (hP : IsFusionClosed N dual one P) :
    (∑ x with P x, n x ^ 2) ∣ ∑ x, n x ^ 2 := by
  obtain ⟨S', dJ', h'⟩ := h.exists_complex_natCast
  obtain ⟨X, c, -, -, -, -, hL⟩ := h'.exists_classEquation
  exact Dvd.intro_left _ (hL P hP)

/-- **Burnside's step.** For centre data with integral dimensions `n` over a field of
characteristic zero, if `∑ x, n x ^ 2 = p ^ a * q ^ b` for primes `p` and `q` and there is a
label other than the unit, then some label other than the unit has dimension one, or some set
of labels closed under the fusion rule contains a label other than the unit and is not
everything. -/
theorem IsCenterData.exists_eq_one_or_isFusionClosed
    (h : IsCenterData N dual one (fun x => (n x : k)) M dualJ oneJ S dJ Fm g)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hD : ∑ x, n x ^ 2 = p ^ a * q ^ b)
    (hI : ∃ x, x ≠ one) :
    (∃ x, x ≠ one ∧ n x = 1) ∨
      ∃ P : I → Prop, IsFusionClosed N dual one P ∧ (∃ x, P x ∧ x ≠ one) ∧ ∃ x, ¬ P x := by
  obtain ⟨S', dJ', h'⟩ := h.exists_complex_natCast
  exact h'.exists_eq_one_or_isFusionClosed_complex hp hq hD hI

end ModularData
