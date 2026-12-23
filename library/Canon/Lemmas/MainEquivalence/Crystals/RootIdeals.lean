import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Ideals with logarithmic connections

Let `v` be an element of a domain. An ideal with the connection `δ - δ v / m v` for the derivations
`δ` is, up to a factor, determined by `v` up to powers. On the affine line it contains an element
that the derivative along the line sends to zero, so a translation along the line changes the ideal
by a factor.

## Main results

* `MainEquivalence.exists_mul_eq_of_mul_pow_eq`: ideals with logarithmic connections.
* `MainEquivalence.exists_derivative_eq`: horizontal elements along the affine line.
* `MainEquivalence.taylor_mul_pow_eq`: translations along the affine line.
-/

noncomputable section

open Polynomial

namespace MainEquivalence

section Comparison

variable {k A : Type*} [CommRing k] [CommRing A] [IsDomain A] [Algebra k A] {m : ℕ} {v v' h h' : A}

/-- Logarithmic derivatives of elements with proportional powers. -/
theorem derivation_mul_eq_of_mul_pow_eq (δ : Derivation k A A) (hm : m ≠ 0) (hv : v ≠ 0)
    (hh' : h' ≠ 0) (e : v' * h ^ m = v * h' ^ m) :
    m * (δ h * h' - δ h' * h) * (v * v') = (δ v * v' - δ v' * v) * (h * h') := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  have hd := congrArg δ e
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, Nat.add_sub_cancel,
    nsmul_eq_mul] at hd
  refine mul_left_cancel₀ (mul_ne_zero hv (pow_ne_zero (n + 1) hh')) ?_
  linear_combination (v * v' * h * h') * hd -
    (((n + 1 : ℕ) : A) * δ h * h' * v * v' + δ v' * v * h * h') * e

/-- **Ideals with logarithmic connections whose residues have proportional powers are
proportional.** -/
theorem exists_mul_eq_of_mul_pow_eq
    (hsimple : ∀ I : Ideal A, I ≠ ⊥ → (∀ δ : Derivation k A A, ∀ a ∈ I, δ a ∈ I) → I = ⊤)
    {N N' : Ideal A} (hN : N ≠ ⊥) (hm : (m : A) ≠ 0) (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hh' : h' ≠ 0) (e : v' * h ^ m = v * h' ^ m)
    (hδ : ∀ δ : Derivation k A A, ∀ x ∈ N, ∃ y ∈ N, m * v * y = m * v * δ x - δ v * x)
    (hδ' : ∀ δ : Derivation k A A, ∀ x ∈ N', ∃ y ∈ N', m * v' * y = m * v' * δ x - δ v' * x)
    {y : A} (hy : y ∈ N') : ∃ x ∈ N, h' * x = h * y := by
  let I : Ideal A :=
    { carrier := {a | ∀ y ∈ N', ∃ x ∈ N, h' * x = a * (h * y)}
      add_mem' := fun {a b} ha hb y hy => by
        obtain ⟨x, hx, h₁⟩ := ha y hy
        obtain ⟨x', hx', h₂⟩ := hb y hy
        exact ⟨x + x', N.add_mem hx hx', by rw [mul_add, h₁, h₂, add_mul]⟩
      zero_mem' := fun y _ => ⟨0, N.zero_mem, by rw [mul_zero, zero_mul]⟩
      smul_mem' := fun c a ha y hy => by
        obtain ⟨x, hx, h₁⟩ := ha y hy
        exact ⟨c * x, N.mul_mem_left c hx, by rw [mul_left_comm, h₁, smul_eq_mul, mul_assoc]⟩ }
  have hI : I = ⊤ := by
    refine hsimple I (fun hI => ?_) fun δ a ha y hy => ?_
    · obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
      have : h' * x ∈ I := fun y hy => ⟨h * y * x, N.mul_mem_left _ hx, by ring⟩
      rw [hI, Ideal.mem_bot] at this
      exact mul_ne_zero hh' hx' this
    · obtain ⟨x, hx, h₁⟩ := ha y hy
      obtain ⟨X, hX, h₂⟩ := hδ δ x hx
      obtain ⟨Y, hY, h₃⟩ := hδ' δ y hy
      obtain ⟨Z, hZ, h₄⟩ := ha Y hY
      refine ⟨X - Z, N.sub_mem hX hZ, ?_⟩
      have h₅ := congrArg δ h₁
      simp only [Derivation.leibniz, smul_eq_mul] at h₅
      have h₆ := derivation_mul_eq_of_mul_pow_eq δ (by rintro rfl; exact hm Nat.cast_zero) hv hh' e
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hm hv) (mul_ne_zero hv' hh')) ?_
      linear_combination v' * h' ^ 2 * h₂ - m * v * v' * h' * h₄ - v * h' * a * h * h₃ +
        m * v * v' * h' * h₅ - (m * v * v' * δ h' + v' * h' * δ v) * h₁ + a * y * h₆
  simpa using (hI ▸ Submodule.mem_top : (1 : A) ∈ I) y hy

end Comparison

section Line

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p q v h : R[X]} {m : ℕ}

/-- Polynomials with the same logarithmic derivative have the same degree. -/
theorem natDegree_eq_of_derivative_mul_eq (hp : p ≠ 0) (hq : q ≠ 0)
    (e : derivative p * q = p * derivative q) : p.natDegree = q.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [derivative_of_natDegree_zero h, zero_mul, eq_comm, mul_eq_zero, or_iff_right hp] at e
    rw [h, derivative_eq_zero.1 e]
  rcases Nat.eq_zero_or_pos q.natDegree with h' | h'
  · rw [derivative_of_natDegree_zero h', mul_zero, mul_eq_zero, or_iff_left hq] at e
    rw [h', derivative_eq_zero.1 e]
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_one_of_ne_zero h'.ne'
  have h₁ := coeff_mul_add_eq_of_natDegree_le (df := a) (dg := b + 1)
    ((natDegree_derivative_le p).trans (by lia)) hb.le
  have h₂ := coeff_mul_add_eq_of_natDegree_le (df := a + 1) (dg := b) ha.le
    ((natDegree_derivative_le q).trans (by lia))
  rw [e, show a + (b + 1) = a + 1 + b by lia, h₂, coeff_derivative, coeff_derivative, ← ha, ← hb,
    coeff_natDegree, coeff_natDegree] at h₁
  have h₃ : ((b : R) + 1) = (a : R) + 1 := by
    refine mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq)) ?_
    linear_combination h₁
  rw [ha, hb]
  exact_mod_cast h₃.symm

/-- **Polynomials with the same logarithmic derivative are proportional.** -/
theorem exists_C_mul_eq_of_derivative_mul_eq (hq : q ≠ 0)
    (e : derivative p * q = p * derivative q) : ∃ a b : R, a ≠ 0 ∧ C a * p = C b * q := by
  by_cases hp : p = 0
  · exact ⟨1, 0, one_ne_zero, by rw [hp, mul_zero, C_0, zero_mul]⟩
  refine ⟨q.leadingCoeff, p.leadingCoeff, leadingCoeff_ne_zero.2 hq, ?_⟩
  have hd := natDegree_eq_of_derivative_mul_eq hp hq e
  by_contra hne
  have hr : C q.leadingCoeff * p - C p.leadingCoeff * q ≠ 0 := sub_ne_zero.2 hne
  have hr' := natDegree_eq_of_derivative_mul_eq hr hq (by
    simp only [derivative_sub, derivative_mul, derivative_C]
    linear_combination C q.leadingCoeff * e)
  refine hr (leadingCoeff_eq_zero.1 ?_)
  rw [leadingCoeff, hr', coeff_sub, coeff_C_mul, coeff_C_mul, ← hd, coeff_natDegree, hd,
    coeff_natDegree, mul_comm, sub_self]

/-- Values of a power and of its multiple change alike along the line. -/
theorem taylor_mul_pow_eq (hh : h ≠ 0) (e : m * v * derivative h = derivative v * h) (r : R) :
    taylor r v * h ^ m = v * taylor r h ^ m := by
  obtain ⟨a, b, ha, hab⟩ := exists_C_mul_eq_of_derivative_mul_eq (p := v) (pow_ne_zero m hh) (by
    rcases m with _ | m
    · rw [Nat.cast_zero, zero_mul, zero_mul, eq_comm, mul_eq_zero, or_iff_left hh] at e
      simp [e]
    · have hc : (C ((m : R) + 1) : R[X]) = ((m + 1 : ℕ) : R[X]) := by simp
      rw [derivative_pow_succ, hc]
      linear_combination (-h ^ m) * e)
  have hab' := congrArg (taylor r) hab
  rw [taylor_mul, taylor_mul, taylor_C, taylor_C, taylor_pow] at hab'
  refine mul_left_cancel₀ (C_ne_zero.2 ha) ?_
  linear_combination h ^ m * hab' - taylor r h ^ m * hab

/-- **An ideal with a logarithmic connection has a horizontal vector along the line.** -/
theorem exists_derivative_eq {N : Ideal R[X]} (hN : N ≠ ⊥) (hm : m ≠ 0) (hv : v ≠ 0)
    (h : ∀ x ∈ N, ∃ y ∈ N, m * v * y = m * v * derivative x - derivative v * x) :
    ∃ x ∈ N, x ≠ 0 ∧ m * v * derivative x = derivative v * x := by
  classical
  have hex : ∃ n, ∃ x ∈ N, x ≠ 0 ∧ x.natDegree = n :=
    let ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    ⟨_, x, hx, hx', rfl⟩
  obtain ⟨x, hx, hx', hn⟩ := Nat.find_spec hex
  obtain ⟨y, hy, e⟩ := h x hx
  refine ⟨x, hx, hx', ?_⟩
  by_contra hne
  have hy' : y ≠ 0 := by
    rintro rfl
    exact hne (sub_eq_zero.1 (by rw [← e, mul_zero]))
  have hmv : ((m : R[X]) * v).degree = v.degree := by
    rw [← C_eq_natCast, degree_C_mul (Nat.cast_ne_zero.2 hm)]
  have h₀ {z w : R[X]} (hz : z ≠ 0) (hw : w ≠ 0) : (derivative z).degree + w.degree <
      z.degree + w.degree := WithBot.add_lt_add_right (degree_ne_bot.2 hw) (degree_derivative_lt hz)
  have h₁ : (m * v * derivative x).degree < v.degree + x.degree := by
    rw [degree_mul, hmv, add_comm, add_comm v.degree]
    exact h₀ hx' hv
  have h₂ : (derivative v * x).degree < v.degree + x.degree := by
    rw [degree_mul]
    exact h₀ hv hx'
  have h₃ : v.degree + x.degree ≤ (m * v * y).degree := by
    rw [degree_mul, hmv, degree_eq_natDegree hx', degree_eq_natDegree hy', hn]
    exact add_le_add_right (Nat.cast_le.2 (Nat.find_min' hex ⟨y, hy, hy', rfl⟩)) _
  exact absurd (h₃.trans (e ▸ degree_sub_le _ _)) (not_le.2 (max_lt h₁ h₂))

end Line

end MainEquivalence

end
