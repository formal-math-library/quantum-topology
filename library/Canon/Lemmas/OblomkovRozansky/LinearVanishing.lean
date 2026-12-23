/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.TriangularSequence
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomials vanishing where some variables and a linear polynomial vanish

Over an infinite field, a polynomial that vanishes where the variables of a set `K` and a
polynomial `g`, linear in some further variables, do, and a polynomial `D` does not, is brought by
a power of `D` into the ideal of `K` and `g`, when the coefficients of the linear variables cut
out a part of `D = 0`. This is the Nullstellensatz for the loci of Oblomkov and Rozansky, without
radicals.

## Main results

* `OblomkovRozansky.mem_span_of_vanishing`: no further equation.
* `OblomkovRozansky.exists_pow_mul_mem_of_vanishing_family`: one linear equation.
-/

noncomputable section

open MvPolynomial

namespace OblomkovRozansky

variable {σ : Type*}

section CommRing

variable {B : Type*} [CommRing B]

/-- The value of a polynomial free of a variable does not depend on it. -/
theorem eval_update_of_mem_freeOf [DecidableEq σ] {p : MvPolynomial σ B} {j : σ}
    (hp : p ∈ freeOf B j) (x : σ → B) (t : B) :
    eval (Function.update x j t) p = eval x p := by
  induction hp using Algebra.adjoin_induction with
  | mem q hq =>
    obtain ⟨i, hi, rfl⟩ := hq
    rw [eval_X, eval_X, Function.update_of_ne hi]
  | algebraMap b => simp
  | add p q _ _ hp hq => rw [map_add, map_add, hp, hq]
  | mul p q _ _ hp hq => rw [map_mul, map_mul, hp, hq]

/-- The substitution of zero for the variables in `K`. -/
def killVars (K : Set σ) : MvPolynomial σ B →ₐ[B] MvPolynomial σ B :=
  aeval (Kᶜ.indicator X)

theorem eval_killVars (K : Set σ) (x : σ → B) (p : MvPolynomial σ B) :
    eval x (killVars K p) = eval (Kᶜ.indicator x) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [killVars]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X, killVars, aeval_X]
    by_cases hv : v ∈ K <;> simp [hv]

theorem killVars_X_of_notMem {K : Set σ} {v : σ} (hv : v ∉ K) :
    killVars K (X v : MvPolynomial σ B) = X v := by
  rw [killVars, aeval_X, Set.indicator_of_mem (show v ∈ Kᶜ from hv)]

theorem eval_killVars_of_eq_zero {K : Set σ} {x : σ → B} (hx : ∀ v ∈ K, x v = 0)
    (p : MvPolynomial σ B) : eval x (killVars K p) = eval x p := by
  rw [eval_killVars]
  refine congrArg (fun y => eval y p) (funext fun v => ?_)
  by_cases h : v ∈ K <;> simp [h, hx]

/-- A polynomial agrees with its substitution modulo the variables. -/
theorem sub_killVars_mem (K : Set σ) (p : MvPolynomial σ B) :
    p - killVars K p ∈ Ideal.span (X '' K) := by
  induction p using MvPolynomial.induction_on with
  | C b => simp [killVars]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p v hp =>
    by_cases hv : v ∈ K
    · rw [map_mul, show killVars K (X v : MvPolynomial σ B) = 0 by
        rw [killVars, aeval_X, Set.indicator_of_notMem (not_not.2 hv)], mul_zero, sub_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, hv, rfl⟩)
    · rw [map_mul, killVars_X_of_notMem hv, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp

/-- Division by a polynomial linear in the variable `j`, up to powers of its coefficient. -/
theorem exists_pow_mul_sub_mem_freeOf {j : σ} {c r g : MvPolynomial σ B} (hc : c ∈ freeOf B j)
    (hr : r ∈ freeOf B j) (hg : g = c * X j + r) (h : MvPolynomial σ B) :
    ∃ (m : ℕ) (h₁ : MvPolynomial σ B), h₁ ∈ freeOf B j ∧ c ^ m * h - h₁ ∈ Ideal.span {g} := by
  induction h using MvPolynomial.induction_on with
  | C b => exact ⟨0, C b, C_mem_freeOf b j, by simp⟩
  | add p q hp hq =>
    obtain ⟨m, p₁, hp₁, hp⟩ := hp
    obtain ⟨m', q₁, hq₁, hq⟩ := hq
    refine ⟨m + m', c ^ m' * p₁ + c ^ m * q₁,
      add_mem (mul_mem (pow_mem hc _) hp₁) (mul_mem (pow_mem hc _) hq₁), ?_⟩
    rw [show c ^ (m + m') * (p + q) - (c ^ m' * p₁ + c ^ m * q₁) =
      c ^ m' * (c ^ m * p - p₁) + c ^ m * (c ^ m' * q - q₁) by ring]
    exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hq)
  | mul_X p v hp =>
    obtain ⟨m, p₁, hp₁, hp⟩ := hp
    by_cases hv : v = j
    · subst hv
      refine ⟨m + 1, -(r * p₁), neg_mem (mul_mem hr hp₁), ?_⟩
      rw [show c ^ (m + 1) * (p * X v) - -(r * p₁) =
        c * X v * (c ^ m * p - p₁) + p₁ * g by rw [hg]; ring]
      exact add_mem (Ideal.mul_mem_left _ _ hp)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    · refine ⟨m, p₁ * X v, mul_mem hp₁ (X_mem_freeOf hv), ?_⟩
      rw [show c ^ m * (p * X v) - p₁ * X v = X v * (c ^ m * p - p₁) by ring]
      exact Ideal.mul_mem_left _ _ hp

end CommRing

variable {B : Type*} [Field B] [Infinite B] {K : Set σ} {D p : MvPolynomial σ B}

/-- A polynomial vanishing where the variables in `K` do and `D` does not lies in the ideal of
`K`. -/
theorem mem_span_of_vanishing (hD : killVars K D ≠ 0)
    (hp : ∀ x : σ → B, (∀ v ∈ K, x v = 0) → eval x D ≠ 0 → eval x p = 0) :
    p ∈ Ideal.span (X '' K) := by
  suffices h : killVars K p = 0 by simpa [h] using sub_killVars_mem K p
  refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_ : killVars K p * killVars K D = 0))
    |>.resolve_right hD
  rw [map_mul, eval_killVars, eval_killVars, map_zero]
  by_cases h : eval (Kᶜ.indicator x) D = 0
  · rw [h, mul_zero]
  · rw [hp _ (fun v hv => Set.indicator_of_notMem (not_not.2 hv) _) h, zero_mul]

/-- A polynomial vanishing where the variables in `K` and `g` do and `D` does not is brought into
their ideal by a power of the coefficient of a variable in which `g` is linear. -/
theorem exists_pow_mul_mem_of_vanishing {j : σ} {c r g : MvPolynomial σ B} (hc : c ∈ freeOf B j)
    (hr : r ∈ freeOf B j) (hg : g = c * X j + r) (hDj : D ∈ freeOf B j) (hj : j ∉ K)
    (hcK : killVars K c = c) (hc0 : c ≠ 0) (hD : killVars K D ≠ 0)
    (hp : ∀ x : σ → B, (∀ v ∈ K, x v = 0) → eval x D ≠ 0 → eval x g = 0 → eval x p = 0) :
    ∃ m, c ^ m * p ∈ Ideal.span (X '' K ∪ {g}) := by
  classical
  obtain ⟨m, p₁, hp₁, hmem⟩ := exists_pow_mul_sub_mem_freeOf hc hr hg p
  have h0 : killVars K p₁ = 0 := by
    refine (mul_eq_zero.1 (MvPolynomial.funext fun x => ?_ :
      killVars K p₁ * (c * killVars K D) = 0)).resolve_right (mul_ne_zero hc0 hD)
    rw [← hcK, map_mul, map_mul, eval_killVars, eval_killVars, eval_killVars, map_zero]
    set y := Kᶜ.indicator x with hy
    by_cases hcy : eval y c = 0
    · rw [hcy, zero_mul, mul_zero]
    by_cases hDy : eval y D = 0
    · rw [hDy, mul_zero, mul_zero]
    let y' := Function.update y j (-(eval y r) / eval y c)
    have hy' : ∀ v ∈ K, y' v = 0 := fun v hv => by
      simp [y', Function.update_of_ne (fun e : v = j => hj (e ▸ hv)), hy, hv]
    have hgy : eval y' g = 0 := by
      rw [hg, map_add, map_mul, eval_X, eval_update_of_mem_freeOf hc,
        eval_update_of_mem_freeOf hr, show y' j = -(eval y r) / eval y c from
          Function.update_self .., mul_div_cancel₀ _ hcy, neg_add_cancel]
    have hpy : eval y' p = 0 := hp y' hy' (by rwa [eval_update_of_mem_freeOf hDj]) hgy
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hmem
    have := congrArg (eval y') hq
    rw [map_mul, hgy, mul_zero, map_sub, map_mul, hpy, mul_zero, zero_sub,
      eval_update_of_mem_freeOf hp₁, eq_comm, neg_eq_zero] at this
    rw [this, zero_mul]
  refine ⟨m, ?_⟩
  rw [show c ^ m * p = (c ^ m * p - p₁) + (p₁ - killVars K p₁) by rw [h0]; ring]
  exact add_mem (Ideal.span_mono Set.subset_union_right hmem)
    (Ideal.span_mono Set.subset_union_left (sub_killVars_mem K p₁))

/-- A polynomial vanishing where the variables in `K` and `g` do and `D` does not is brought into
their ideal by a power of `D`, if `g` is linear in several variables whose coefficients, with
`K`, have `D` in their radical. -/
theorem exists_pow_mul_mem_of_vanishing_family {κ : Type*} (v : κ → σ)
    (c : κ → MvPolynomial σ B) {g : MvPolynomial σ B} (hc : ∀ k, c k ∈ freeOf B (v k))
    (hr : ∀ k, g - c k * X (v k) ∈ freeOf B (v k)) (hDv : ∀ k, D ∈ freeOf B (v k))
    (hv : ∀ k, v k ∉ K) (hcK : ∀ k, killVars K (c k) = c k) (hc0 : ∀ k, c k ≠ 0)
    (hD : killVars K D ≠ 0) (hrad : D ∈ (Ideal.span (X '' K) ⊔ Ideal.span (Set.range c)).radical)
    (hp : ∀ x : σ → B, (∀ w ∈ K, x w = 0) → eval x D ≠ 0 → eval x g = 0 → eval x p = 0) :
    ∃ m, D ^ m * p ∈ Ideal.span (X '' K ∪ {g}) := by
  let J : Ideal (MvPolynomial σ B) :=
    Submodule.comap (LinearMap.mulRight (MvPolynomial σ B) p) (Ideal.span (X '' K ∪ {g}))
  suffices hle : Ideal.span (X '' K) ⊔ Ideal.span (Set.range c) ≤ J.radical by
    have h' := Ideal.radical_mono hle hrad
    rwa [Ideal.radical_idem] at h'
  refine sup_le (le_trans (fun a ha => ?_) Ideal.le_radical) (Ideal.span_le.2 ?_)
  · exact Ideal.mul_mem_right p _ (Ideal.span_mono Set.subset_union_left ha)
  rintro _ ⟨k, rfl⟩
  exact exists_pow_mul_mem_of_vanishing (hc k) (hr k) (add_sub_cancel _ _).symm (hDv k) (hv k)
    (hcK k) (hc0 k) hD hp

end OblomkovRozansky
