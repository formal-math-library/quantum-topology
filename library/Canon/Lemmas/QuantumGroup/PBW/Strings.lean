/-
Strings under twisted adjoint actions: the generic algebra behind Lusztig's braid operators.
-/
import Canon.Lemmas.QuantumGroup.Triangular.SerreCommute
import Canon.Lemmas.QuantumGroup.Sl2Commutation
import Mathlib.Tactic.LinearCombination

/-!
# Strings under a twisted adjoint action

Let `x`, `f`, `K`, `K'` be a quantum `sl₂`-triple in an algebra `A` over a commutative ring `k`
(`K x = p x K`, `K f = p' f K` with `p p' = 1`, `K K' = 1`, `x f - f x = c (K - K')`), and let
`z` be an element of weight `ρ` (`K z = ρ z K`) that commutes with `f`.  The *string* of `z`
under `x` is the sequence of iterated twisted commutators

`qString ρ p x z 0 = z`, `qString ρ p x z (m + 1) = x * s_m - (ρ p ^ m) • (s_m * x)`.

For the generators of a quantized enveloping algebra, `x = E_i`, `z = E_j` and
`ρ = q_i ^ (a_ij)`, the element `s_m` with `m = -a_ij` is, up to a quantum factorial, the value
of Lusztig's braid operator `T_i` on `E_j`, and `s_(m+1) = 0` is the quantum Serre relation.

## Main results

* `IsString`: the setting; `IsString.swap`: its mirror image, for the string of an element `w`
  under `f`.
* `IsString.qString_succ_mul_f`: the commutator of a string element with `f` is a multiple of
  the previous string element times `K'`.
* `IsString.qString_mul_comm`: the strings of `z` under `x` and of `w` under `f` commute
  elementwise when `z` and `w` commute.
* `IsString.qString_mul_sub_aux`: when `z w - w z = cj (L - L')`, the commutator of the `m`-th
  elements of the two strings is `stringA m • (L K ^ m - L' K' ^ m)`; below the diagonal the
  commutators are multiples of `f ^ n L' K' ^ m`.
* `IsString.twAd_f_qString`: the twisted adjoint action of `f` lowers a string.
* `twAd_mul_right`: twisted commutators with `f K` in terms of those with `f`.
-/

namespace QuantumGroup

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The `m`-th element of the string of `z` under the twisted adjoint action of `x`: the
iterated twisted commutator of `x` on `z` with twists `ρ, ρ p, …, ρ p^(m-1)`. -/
def qString (ρ p : k) (x z : A) (m : ℕ) : A := twAd x (serreTwists ρ p m) z

/-- The string starts at `z`. -/
@[simp] theorem qString_zero (ρ p : k) (x z : A) : qString ρ p x z 0 = z := rfl

/-- The recursion of the string: a twisted commutator with `x`. -/
theorem qString_succ (ρ p : k) (x z : A) (m : ℕ) :
    qString ρ p x z (m + 1) =
      x * qString ρ p x z m - (ρ * p ^ m) • (qString ρ p x z m * x) := rfl

/-- The scalar of the commutator of the `t`-th string element with the lowering element. -/
def stringCoeff (ρ ρ' p p' c : k) (t : ℕ) : k :=
  c * ∑ s ∈ Finset.range t, (ρ * p ^ s - ρ' * p' ^ s)

/-- The relations between a quantum `sl₂`-triple `x`, `f`, `K`, `K'` (with
`K x = p x K`, `x f - f x = c (K - K')`) and an element `z` of weight `ρ` that commutes with
`f`: the setting in which the string `qString ρ p x z` is a lowest weight string. -/
structure IsString (p p' ρ ρ' c : k) (x f K K' z : A) : Prop where
  /-- the scalars `p` and `p'` are inverse to each other -/
  p_mul : p * p' = 1
  /-- the scalars `ρ` and `ρ'` are inverse to each other -/
  ρ_mul : ρ * ρ' = 1
  /-- `K'` is a right inverse of `K` -/
  K_mul : K * K' = 1
  /-- `K'` is a left inverse of `K` -/
  K'_mul : K' * K = 1
  /-- `K` commutes with `x` up to `p` -/
  K_x : K * x = p • (x * K)
  /-- `K'` commutes with `x` up to `p'` -/
  K'_x : K' * x = p' • (x * K')
  /-- `K` commutes with `f` up to `p'` -/
  K_f : K * f = p' • (f * K)
  /-- `K'` commutes with `f` up to `p` -/
  K'_f : K' * f = p • (f * K')
  /-- `K` commutes with `z` up to `ρ` -/
  K_z : K * z = ρ • (z * K)
  /-- `K'` commutes with `z` up to `ρ'` -/
  K'_z : K' * z = ρ' • (z * K')
  /-- the commutator of `x` and `f` -/
  x_f : x * f = f * x + c • (K - K')
  /-- `z` commutes with `f` -/
  z_f : z * f = f * z

namespace IsString

variable {p p' ρ ρ' c : k} {x f K K' z : A}

/-- The mirror image of the setting: the string of an element `w` of weight `ρ'` that commutes
with `x`, under the twisted adjoint action of `f`. -/
theorem swap (h : IsString p p' ρ ρ' c x f K K' z) {w : A} (hKw : K * w = ρ' • (w * K))
    (hK'w : K' * w = ρ • (w * K')) (hwx : w * x = x * w) :
    IsString p p' ρ ρ' c f x K' K w where
  p_mul := h.p_mul
  ρ_mul := h.ρ_mul
  K_mul := h.K'_mul
  K'_mul := h.K_mul
  K_x := h.K'_f
  K'_x := h.K_f
  K_f := h.K'_x
  K'_f := h.K_x
  K_z := hK'w
  K'_z := hKw
  x_f := by rw [h.x_f]; module
  z_f := hwx

/-- `K` commutes with the string elements up to scalars. -/
theorem K_mul_qString (h : IsString p p' ρ ρ' c x f K K' z) (m : ℕ) :
    K * qString ρ p x z m = (ρ * p ^ m) • (qString ρ p x z m * K) := by
  have := twAd_semiconj h.K_x h.K_z (serreTwists ρ p m)
  rwa [length_serreTwists] at this

/-- `K'` commutes with the string elements up to scalars. -/
theorem K'_mul_qString (h : IsString p p' ρ ρ' c x f K K' z) (m : ℕ) :
    K' * qString ρ p x z m = (ρ' * p' ^ m) • (qString ρ p x z m * K') := by
  have := twAd_semiconj h.K'_x h.K'_z (serreTwists ρ p m)
  rwa [length_serreTwists] at this

/-- The commutator of a string element with the lowering element is a multiple of the
previous string element times `K'`. -/
theorem qString_succ_mul_f (h : IsString p p' ρ ρ' c x f K K' z) (m : ℕ) :
    qString ρ p x z (m + 1) * f = f * qString ρ p x z (m + 1) +
      stringCoeff ρ ρ' p p' c (m + 1) • (qString ρ p x z m * K') :=
  twAd_serreTwists_mul_same h.p_mul h.K_x h.K'_x h.K_z h.K'_z h.x_f h.z_f m

end IsString

/-- The commutator of a twisted commutator `x S - τ S x` with an element `R` whose commutator
with `x` is `γ R₀ K`, when `K` commutes with `S` up to `τ`. -/
theorem twComm_mul_sub_mul_twComm {x S R R₀ K : A} {γ τ : k}
    (hR : R * x = x * R + γ • (R₀ * K)) (hK : K * S = τ • (S * K)) :
    (x * S - τ • (S * x)) * R - R * (x * S - τ • (S * x)) =
      x * (S * R - R * S) - τ • ((S * R - R * S) * x) +
        (γ * τ) • ((S * R₀ - R₀ * S) * K) := by
  have e1 : S * x * R = S * R * x - γ • (S * R₀ * K) := by
    have : x * R = R * x - γ • (R₀ * K) := by rw [hR]; abel
    rw [mul_assoc, this, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc]
  have e2 : R * (x * S) = x * R * S + (γ * τ) • (R₀ * S * K) := by
    rw [← mul_assoc, hR, add_mul, smul_mul_assoc, mul_assoc R₀, hK, mul_smul_comm, smul_smul,
      ← mul_assoc]
  have e3 : R * (S * x) = R * S * x := (mul_assoc _ _ _).symm
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, e1, e2, e3]
  simp only [mul_sub, sub_mul, smul_sub, smul_smul, mul_assoc]
  module

namespace IsString

variable {p p' ρ ρ' σ σ' c : k} {x f K K' z w : A}

/-- **Strings of different generators commute.**  If `z` commutes with `w` (and, as always, `z`
with `f` and `w` with `x`), every element of the `x`-string of `z` commutes with every element
of the `f`-string of `w`. -/
theorem qString_mul_comm (h₁ : IsString p p' ρ ρ' c x f K K' z)
    (h₂ : IsString p p' σ σ' c f x K' K w) (hzw : z * w = w * z) (m t : ℕ) :
    qString ρ p x z m * qString σ p f w t = qString σ p f w t * qString ρ p x z m := by
  induction m generalizing t with
  | zero =>
    exact (twAd_mul_comm h₁.z_f.symm hzw.symm (serreTwists σ p t)).symm
  | succ m ih =>
    rw [← sub_eq_zero, qString_succ]
    cases t with
    | zero =>
      have hR : qString σ p f w 0 * x = x * qString σ p f w 0 + (0 : k) • ((0 : A) * K) := by
        simpa using h₂.z_f
      rw [twComm_mul_sub_mul_twComm hR (h₁.K_mul_qString m), ih 0]
      simp
    | succ t =>
      rw [twComm_mul_sub_mul_twComm (h₂.qString_succ_mul_f t) (h₁.K_mul_qString m), ih (t + 1),
        ih t]
      simp

end IsString

/-- The geometric sums of mutually inverse scalars are proportional. -/
theorem sum_pow_eq_pow_mul_sum {p p' : k} (h : p * p' = 1) (n : ℕ) :
    ∑ a ∈ Finset.range (n + 1), p' ^ a = p' ^ n * ∑ a ∈ Finset.range (n + 1), p ^ a := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have h1 : p' ^ n = p' ^ (n + 1 - 1 - a) * p' ^ a := by
    rw [← pow_add]; congr 1; omega
  have h2 : p' ^ a * p ^ a = 1 := by rw [← mul_pow, mul_comm, h, one_pow]
  rw [h1, mul_assoc, h2, mul_one]

/-- The scalar of the commutator of a string element with the lowering element, in closed
form. -/
theorem stringCoeff_succ_mul {ρ ρ' p p' : k} (c : k) (hp : p * p' = 1) (hρ : ρ * ρ' = 1)
    (t : ℕ) :
    stringCoeff ρ ρ' p p' c (t + 1) * (ρ * p ^ t) =
      -(c * ∑ a ∈ Finset.range (t + 1), p ^ a) * (1 - ρ * p ^ t * ρ) := by
  have h1 : p' ^ t * p ^ t = 1 := by rw [← mul_pow, mul_comm, hp, one_pow]
  rw [stringCoeff, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_pow_eq_pow_mul_sum hp]
  linear_combination (-(c * (∑ a ∈ Finset.range (t + 1), p ^ a) * (p' ^ t * p ^ t))) * hρ -
    (c * ∑ a ∈ Finset.range (t + 1), p ^ a) * h1

/-- The scalars of the commutators of the `m`-th element of a raising string with the later
elements of the opposite lowering string. -/
def stringC (ρ p c cj : k) : ℕ → ℕ → k
  | 0, t => -(cj * ∏ i ∈ Finset.range t, (1 - ρ * p ^ i * ρ))
  | m + 1, t => stringC ρ p c cj m t * -(c * ∑ a ∈ Finset.range (t - m), p ^ a)

/-- The scalars of the commutators of the `m`-th elements of a raising string and of the
opposite lowering string. -/
def stringA (ρ p c cj : k) : ℕ → k
  | 0 => cj
  | m + 1 => stringA ρ p c cj m *
      (-(c * ∑ a ∈ Finset.range (m + 1), p ^ a) * (1 - ρ * p ^ m * ρ))

/-- A telescoping identity for the scalars `stringC`. -/
theorem stringC_succ_mul (ρ p c cj : k) {m t : ℕ} (h : m ≤ t) :
    stringC ρ p c cj m (t + 1) * ∑ a ∈ Finset.range (t + 1 - m), p ^ a =
      stringC ρ p c cj m t * (1 - ρ * p ^ t * ρ) * ∑ a ∈ Finset.range (t + 1), p ^ a := by
  induction m with
  | zero =>
    simp only [stringC, Nat.sub_zero, Finset.prod_range_succ]
    ring
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le h)
    have e1 : t + 1 - (m + 1) = t - m := by omega
    simp only [stringC, e1]
    linear_combination (-(c * ∑ a ∈ Finset.range (t - m), p ^ a)) * ih'

/-- The diagonal scalars `stringA` are the first off-diagonal scalars `stringC`, times `c`. -/
theorem mul_stringC_succ (ρ p c cj : k) (m : ℕ) :
    c * stringC ρ p c cj m (m + 1) = stringA ρ p c cj (m + 1) := by
  induction m with
  | zero => simp [stringC, stringA]; ring
  | succ m ih =>
    have h := stringC_succ_mul ρ p c cj (m := m) (t := m + 1) (Nat.le_add_right m 1)
    have e1 : m + 1 + 1 - m = 2 := by omega
    rw [e1] at h
    have e2 : m + 1 + 1 - m = 2 := by omega
    rw [stringA, ← ih]
    simp only [stringC, e2]
    linear_combination (-(c * c)) * h

namespace IsString

variable {p p' ρ ρ' c cj : k} {x f K K' z w L L' : A}

/-- The twisted commutator of `x` with a monomial `f ^ (n + 1) * L' * K' ^ m`, for an element
`L'` that commutes with `x` up to `ρ'` and with `K`, `K'`. -/
theorem twComm_x_monomial (h : IsString p p' ρ ρ' c x f K K' z)
    (hL'x : L' * x = ρ' • (x * L')) (hKL' : K * L' = L' * K) (hK'L' : K' * L' = L' * K')
    (m n : ℕ) :
    x * (f ^ (n + 1) * L' * K' ^ m) - (ρ * p ^ m) • (f ^ (n + 1) * L' * K' ^ m * x) =
      (c * ∑ a ∈ Finset.range (n + 1), p' ^ a) • (f ^ n * L' * K' ^ m * K) -
        (c * ∑ a ∈ Finset.range (n + 1), p ^ a) • (f ^ n * L' * K' ^ (m + 1)) := by
  have e1 : (ρ * p ^ m) • (L' * K' ^ m * x) = x * (L' * K' ^ m) := by
    have h1 : p ^ m * p' ^ m = 1 := by rw [← mul_pow, h.p_mul, one_pow]
    have h2 : ρ * p ^ m * p' ^ m * ρ' = 1 := by
      linear_combination (ρ * ρ') * h1 + h.ρ_mul
    rw [mul_assoc, pow_mul_of_mul_eq_smulB h.K'_x, mul_smul_comm, ← mul_assoc, hL'x,
      smul_mul_assoc, smul_smul, smul_smul, h2, one_smul, mul_assoc]
  have e2 : K * (L' * K' ^ m) = L' * K' ^ m * K := by
    have hc : Commute K (K' ^ m) :=
      (show Commute K K' from h.K_mul.trans h.K'_mul.symm).pow_right m
    rw [← mul_assoc, hKL', mul_assoc, hc.eq, mul_assoc]
  have e3 : K' * (L' * K' ^ m) = L' * K' ^ (m + 1) := by
    rw [← mul_assoc, hK'L', mul_assoc, ← pow_succ']
  have e4 : f ^ (n + 1) * L' * K' ^ m * x = f ^ (n + 1) * (L' * K' ^ m * x) := by
    simp only [mul_assoc]
  calc x * (f ^ (n + 1) * L' * K' ^ m) - (ρ * p ^ m) • (f ^ (n + 1) * L' * K' ^ m * x)
      = (x * f ^ (n + 1) - f ^ (n + 1) * x) * (L' * K' ^ m) := by
        rw [e4, ← mul_smul_comm, e1]; simp only [sub_mul, mul_assoc]
    _ = c • (f ^ n * ((∑ a ∈ Finset.range (n + 1), p' ^ a) • K -
          (∑ a ∈ Finset.range (n + 1), p ^ a) • K')) * (L' * K' ^ m) := by
        rw [mul_pow_succ_of_commutator h.x_f h.K_f h.K'_f n, add_sub_cancel_left]
    _ = _ := by
        rw [smul_mul_assoc, mul_assoc, sub_mul, smul_mul_assoc, smul_mul_assoc, e2, e3]
        simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, mul_assoc]

/-- The commutators of the elements of a raising string with the elements of the opposite
lowering string of the same generator, below and on the diagonal. -/
theorem qString_mul_sub_aux (h₁ : IsString p p' ρ ρ' c x f K K' z)
    (h₂ : IsString p p' ρ ρ' c f x K' K w) (hzw : z * w = w * z + cj • (L - L'))
    (hLf : L * f = ρ' • (f * L)) (hL'f : L' * f = ρ • (f * L'))
    (hL'x : L' * x = ρ' • (x * L')) (hKL' : K * L' = L' * K) (hK'L' : K' * L' = L' * K')
    (m : ℕ) :
    (∀ n, qString ρ p x z m * qString ρ p f w (m + n + 1) -
        qString ρ p f w (m + n + 1) * qString ρ p x z m =
      stringC ρ p c cj m (m + n + 1) • (f ^ (n + 1) * L' * K' ^ m)) ∧
    qString ρ p x z m * qString ρ p f w m - qString ρ p f w m * qString ρ p x z m =
      stringA ρ p c cj m • (L * K ^ m - L' * K' ^ m) := by
  induction m with
  | zero =>
    refine ⟨fun n => ?_, ?_⟩
    · have hb := twAd_serreTwists_mul_other (p := p) (r := ρ) hL'f hLf h₁.z_f.symm
        (show w * z = z * w + cj • (L' - L) by rw [hzw]; module) (n + 1)
      have h0 : ∏ i ∈ Finset.range (n + 1), (1 - ρ * p ^ i * ρ') = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 (Nat.succ_pos n)) (by simp [h₁.ρ_mul])
      rw [h0, zero_smul, sub_zero] at hb
      simp only [qString_zero, zero_add, pow_zero, mul_one, stringC]
      rw [qString, hb]
      module
    · simp only [qString_zero, stringA, pow_zero, mul_one]
      rw [hzw]; abel
  | succ m ih =>
    obtain ⟨ihP, ihD⟩ := ih
    refine ⟨fun n => ?_, ?_⟩
    · have e : m + 1 + n + 1 = m + (n + 1) + 1 := by omega
      have hP1 := ihP (n + 1)
      have hP0 : qString ρ p x z m * qString ρ p f w (m + (n + 1)) -
          qString ρ p f w (m + (n + 1)) * qString ρ p x z m =
          stringC ρ p c cj m (m + (n + 1)) • (f ^ (n + 1) * L' * K' ^ m) := ihP n
      have key := h₁.twComm_x_monomial hL'x hKL' hK'L' m (n + 1)
      have hiii := stringC_succ_mul ρ p c cj (m := m) (t := m + (n + 1)) (by omega)
      have e2 : m + (n + 1) + 1 - m = n + 1 + 1 := by omega
      rw [e2] at hiii
      have hN' := sum_pow_eq_pow_mul_sum h₁.p_mul (n + 1)
      have hγ := stringCoeff_succ_mul c h₁.p_mul h₁.ρ_mul (m + (n + 1))
      have hpp : p ^ (m + (n + 1)) * p' ^ (n + 1) = p ^ m := by
        rw [pow_add, mul_assoc, ← mul_pow, h₁.p_mul, one_pow, mul_one]
      have hS1 : stringC ρ p c cj m (m + (n + 1) + 1) *
            (c * ∑ a ∈ Finset.range (n + 1 + 1), p' ^ a) +
          stringCoeff ρ ρ' p p' c (m + (n + 1) + 1) * (ρ * p ^ m) *
            stringC ρ p c cj m (m + (n + 1)) = 0 := by
        linear_combination (c * stringC ρ p c cj m (m + (n + 1) + 1)) * hN' +
          (c * p' ^ (n + 1)) * hiii -
          (stringCoeff ρ ρ' p p' c (m + (n + 1) + 1) * ρ * stringC ρ p c cj m (m + (n + 1))) * hpp +
          (p' ^ (n + 1) * stringC ρ p c cj m (m + (n + 1))) * hγ
      have hS2 : stringC ρ p c cj (m + 1) (m + (n + 1) + 1) =
          -(stringC ρ p c cj m (m + (n + 1) + 1) *
            (c * ∑ a ∈ Finset.range (n + 1 + 1), p ^ a)) := by
        simp only [stringC, e2]; ring
      rw [e, qString_succ, twComm_mul_sub_mul_twComm (h₂.qString_succ_mul_f (m + (n + 1)))
        (h₁.K_mul_qString m), hP1, hP0]
      have step1 : x * (stringC ρ p c cj m (m + (n + 1) + 1) • (f ^ (n + 1 + 1) * L' * K' ^ m)) -
          (ρ * p ^ m) • (stringC ρ p c cj m (m + (n + 1) + 1) •
            (f ^ (n + 1 + 1) * L' * K' ^ m) * x) =
          stringC ρ p c cj m (m + (n + 1) + 1) • (x * (f ^ (n + 1 + 1) * L' * K' ^ m) -
            (ρ * p ^ m) • (f ^ (n + 1 + 1) * L' * K' ^ m * x)) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm (ρ * p ^ m)]
      rw [step1, key, smul_mul_assoc, hS2]
      simp only [smul_sub, smul_smul]
      have hS1' : stringC ρ p c cj m (m + (n + 1) + 1) *
            (c * ∑ a ∈ Finset.range (n + 1 + 1), p' ^ a) =
          -(stringCoeff ρ ρ' p p' c (m + (n + 1) + 1) * (ρ * p ^ m) *
            stringC ρ p c cj m (m + (n + 1))) := eq_neg_of_add_eq_zero_left hS1
      rw [hS1']
      module
    · have hP0 : qString ρ p x z m * qString ρ p f w (m + 1) -
          qString ρ p f w (m + 1) * qString ρ p x z m =
          stringC ρ p c cj m (m + 1) • (f ^ (0 + 1) * L' * K' ^ m) := ihP 0
      have key := h₁.twComm_x_monomial hL'x hKL' hK'L' m 0
      have hS4 := mul_stringC_succ ρ p c cj m
      have hS3 : stringCoeff ρ ρ' p p' c (m + 1) * (ρ * p ^ m) * stringA ρ p c cj m =
          stringA ρ p c cj (m + 1) := by
        rw [stringCoeff_succ_mul c h₁.p_mul h₁.ρ_mul m, stringA]; ring
      rw [qString_succ, twComm_mul_sub_mul_twComm (h₂.qString_succ_mul_f m)
        (h₁.K_mul_qString m), hP0, ihD]
      have step1 : x * (stringC ρ p c cj m (m + 1) • (f ^ (0 + 1) * L' * K' ^ m)) -
          (ρ * p ^ m) • (stringC ρ p c cj m (m + 1) • (f ^ (0 + 1) * L' * K' ^ m) * x) =
          stringC ρ p c cj m (m + 1) • (x * (f ^ (0 + 1) * L' * K' ^ m) -
            (ρ * p ^ m) • (f ^ (0 + 1) * L' * K' ^ m * x)) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm (ρ * p ^ m)]
      rw [step1, key, smul_mul_assoc, smul_smul, hS3, ← hS4]
      simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, one_mul, smul_sub, smul_smul,
        sub_mul, mul_assoc, ← pow_succ]
      module

end IsString

namespace IsString

variable {p p' ρ ρ' c : k} {x f K K' z : A}

/-- **Lowering a string.**  The iterated twisted commutator of the lowering element `f` with
twists `1, p', …, p'^(n-1)` takes the `(a + n)`-th element of a raising string to a multiple of
the `a`-th element times `K' ^ n`. -/
theorem twAd_f_qString (h : IsString p p' ρ ρ' c x f K K' z) (n a : ℕ) :
    twAd f (serreTwists 1 p' n) (qString ρ p x z (a + n)) =
      (∏ u ∈ Finset.range n, -stringCoeff ρ ρ' p p' c (a + u + 1)) •
        (qString ρ p x z a * K' ^ n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have e : a + (n + 1) = a + 1 + n := by omega
    have h1 : p' ^ n * p ^ n = 1 := by rw [← mul_pow, mul_comm, h.p_mul, one_pow]
    have h2 : f * (qString ρ p x z (a + 1) * K' ^ n) -
        (1 * p' ^ n) • (qString ρ p x z (a + 1) * K' ^ n * f) =
        (-stringCoeff ρ ρ' p p' c (a + 1)) • (qString ρ p x z a * K' ^ (n + 1)) := by
      rw [mul_assoc (qString ρ p x z (a + 1)), pow_mul_of_mul_eq_smulB h.K'_f, mul_smul_comm,
        smul_smul, one_mul, h1, one_smul, ← mul_assoc, ← mul_assoc, ← sub_mul,
        h.qString_succ_mul_f a, sub_add_cancel_left, neg_mul, smul_mul_assoc, mul_assoc,
        ← pow_succ', neg_smul]
    rw [serreTwists_succ, twAd_cons, e, ih (a + 1), mul_smul_comm, smul_mul_assoc,
      smul_comm (1 * p' ^ n), ← smul_sub, h2, smul_smul, Finset.prod_range_succ' _ n]
    congr 2
    · refine Finset.prod_congr rfl fun u _ => ?_
      congr 2; omega

/-- The iterated twisted commutator of the lowering element with twists `1, p', …, p'^n`
kills the `n`-th element of a raising string. -/
theorem twAd_f_qString_eq_zero (h : IsString p p' ρ ρ' c x f K K' z) (n : ℕ) :
    twAd f (serreTwists 1 p' (n + 1)) (qString ρ p x z n) = 0 := by
  have h0 := h.twAd_f_qString n 0
  rw [zero_add, qString_zero] at h0
  have h1 : p' ^ n * p ^ n = 1 := by rw [← mul_pow, mul_comm, h.p_mul, one_pow]
  rw [serreTwists_succ, twAd_cons, h0, mul_smul_comm, smul_mul_assoc, smul_comm (1 * p' ^ n),
    ← smul_sub, mul_assoc z, pow_mul_of_mul_eq_smulB h.K'_f, mul_smul_comm, smul_smul, one_mul,
    h1, one_smul, ← mul_assoc, ← mul_assoc, h.z_f, sub_self, smul_zero]

end IsString

/-- **Twisted commutators with `f * K`.**  If `K` commutes with `f` up to `p'` and with `W` up
to `κ`, the iterated twisted commutator of `f * K` on `W` is a multiple of the iterated twisted
commutator of `f` on `W` with the twists divided by `κ`, times a power of `K`. -/
theorem twAd_mul_right {f K W : A} {p' κ κ' : k} (hKf : K * f = p' • (f * K))
    (hKW : K * W = κ • (W * K)) (hκ : κ * κ' = 1) (ts : List k) :
    twAd (f * K) ts W = (∏ u ∈ Finset.range ts.length, (κ * p' ^ u)) •
      (twAd f (ts.map (· * κ')) W * K ^ ts.length) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have hKU := twAd_semiconj hKf hKW (ts.map (· * κ'))
    rw [List.length_map] at hKU
    set U := twAd f (ts.map (· * κ')) W with hU
    set n := ts.length with hn
    have e1 : f * K * (U * K ^ n) = (κ * p' ^ n) • (f * U * K ^ (n + 1)) := by
      rw [mul_assoc f, ← mul_assoc K, hKU, smul_mul_assoc, mul_smul_comm, mul_assoc U,
        ← pow_succ', mul_assoc]
    have e2 : U * K ^ n * (f * K) = p' ^ n • (U * f * K ^ (n + 1)) := by
      rw [mul_assoc U, ← mul_assoc (K ^ n), pow_mul_of_mul_eq_smulB hKf, smul_mul_assoc,
        mul_smul_comm, mul_assoc f, ← pow_succ, mul_assoc]
    rw [twAd_cons, ih, List.map_cons, twAd_cons, ← hU, List.length_cons, ← hn,
      Finset.prod_range_succ, mul_smul_comm, smul_mul_assoc, e1, e2, sub_mul, smul_mul_assoc]
    simp only [smul_sub, smul_smul]
    have e3 : t * ((∏ u ∈ Finset.range n, κ * p' ^ u) * p' ^ n) =
        (∏ u ∈ Finset.range n, κ * p' ^ u) * (κ * p' ^ n) * (t * κ') := by
      linear_combination (-(t * p' ^ n * ∏ u ∈ Finset.range n, κ * p' ^ u)) * hκ
    rw [e3]

/-- The first twisted commutator of an element `X` with `f * K`, when the commutator of `X`
with `f` is `Y * K'` and the twist is inverse to the scalar by which `K` commutes with `X`. -/
theorem mul_mul_sub_smul_mul_mul {X f K K' Y : A} {κ κ' : k} (hXf : X * f = f * X + Y * K')
    (hKX : K * X = κ • (X * K)) (hκ : κ' * κ = 1) (hK : K' * K = 1) :
    X * (f * K) - κ' • (f * K * X) = Y := by
  rw [mul_assoc f, hKX, mul_smul_comm, smul_smul, hκ, one_smul, ← mul_assoc, ← mul_assoc, hXf,
    add_mul, add_sub_cancel_left, mul_assoc, hK, mul_one]

/-- Splitting off the first twisted commutator: the twists `c, c p, …, c p^m` are `c` followed
by the twists `c p, …, c p^m`. -/
theorem twAd_serreTwists_succ' (x z : A) (c p : k) (m : ℕ) :
    twAd x (serreTwists c p (m + 1)) z =
      twAd x (serreTwists (c * p) p m) (x * z - c • (z * x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [serreTwists_succ, twAd_cons, ih, serreTwists_succ, twAd_cons]
    have : c * p ^ (m + 1) = c * p * p ^ m := by ring
    rw [this]

/-- In a quantum `sl₂`-triple the elements `-(f K)` and `-(K' x)` satisfy the commutation
relation of the triple with `K` and `K'` exchanged. -/
theorem neg_mul_mul_neg_mul {x f K K' : A} {p p' c : k} (hp : p * p' = 1) (hKK' : K * K' = 1)
    (hK'K : K' * K = 1) (hK'x : K' * x = p' • (x * K')) (hK'f : K' * f = p • (f * K'))
    (hxf : x * f = f * x + c • (K - K')) :
    -(f * K) * -(K' * x) = -(K' * x) * -(f * K) + c • (K' - K) := by
  have h1 : f * K * (K' * x) = f * x := by
    rw [mul_assoc, ← mul_assoc K, hKK', one_mul]
  have h2 : K' * x * (f * K) = f * x + c • (K - K') := by
    have h3 : K' * (f * x) * K = f * x := by
      rw [← mul_assoc, hK'f, smul_mul_assoc, mul_assoc f, hK'x, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, smul_smul, hp, one_smul, mul_assoc, mul_assoc, hK'K, mul_one]
    have h4 : K' * (K - K') * K = K - K' := by
      rw [mul_sub, sub_mul, hK'K, one_mul, mul_assoc, hK'K, mul_one]
    calc K' * x * (f * K) = K' * (x * f) * K := by simp only [mul_assoc]
      _ = K' * (f * x) * K + c • (K' * (K - K') * K) := by
          rw [hxf, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [h3, h4]
  rw [neg_mul_neg, neg_mul_neg, h1, h2]
  module

namespace IsString

variable {p p' ρ ρ' c : k} {x f K K' z : A}

/-- If the string of `z` under `x` stops after its `m`-th element, this element commutes with
`K' x`. -/
theorem qString_mul_K'_mul (h : IsString p p' ρ ρ' c x f K K' z) {m : ℕ}
    (h0 : qString ρ p x z (m + 1) = 0) :
    qString ρ p x z m * (K' * x) = K' * x * qString ρ p x z m := by
  have h1 : x * qString ρ p x z m = (ρ * p ^ m) • (qString ρ p x z m * x) := by
    rw [qString_succ, sub_eq_zero] at h0
    exact h0
  have h2 : p ^ m * p' ^ m = 1 := by rw [← mul_pow, h.p_mul, one_pow]
  have h3 : ρ * p ^ m * (ρ' * p' ^ m) = 1 := by
    linear_combination (p ^ m * p' ^ m) * h.ρ_mul + h2
  rw [mul_assoc K', h1, mul_smul_comm, ← mul_assoc K', h.K'_mul_qString, smul_mul_assoc,
    smul_smul, h3, one_smul, mul_assoc]

/-- If the string of `z` under `x` stops after its `m`-th element, this element commutes with
`x K'`. -/
theorem qString_mul_mul_K' (h : IsString p p' ρ ρ' c x f K K' z) {m : ℕ}
    (h0 : qString ρ p x z (m + 1) = 0) :
    qString ρ p x z m * (x * K') = x * K' * qString ρ p x z m := by
  have h1 : x * qString ρ p x z m = (ρ * p ^ m) • (qString ρ p x z m * x) := by
    rw [qString_succ, sub_eq_zero] at h0
    exact h0
  have h2 : p ^ m * p' ^ m = 1 := by rw [← mul_pow, h.p_mul, one_pow]
  have h3 : ρ' * p' ^ m * (ρ * p ^ m) = 1 := by
    linear_combination (p ^ m * p' ^ m) * h.ρ_mul + h2
  rw [mul_assoc x, h.K'_mul_qString, mul_smul_comm, ← mul_assoc x, h1, smul_mul_assoc,
    smul_smul, h3, one_smul, mul_assoc]

end IsString

end QuantumGroup
