/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.FiniteProjection

/-!
# Functions of polynomial growth on complex algebraic sets

A function of polynomial growth on an irreducible complex algebraic set that is holomorphic off a
hypersurface is a quotient of polynomials.  It is interpolated in the fibres of a finite projection
to an affine space, and the coefficients are functions of polynomial growth of several variables.

## Main definitions

* `FurtherNotions.WeightFiltration.IsFiniteOver.fibreSum`: the interpolation sum.

## Main results

* `FurtherNotions.WeightFiltration.exists_eval_mul_eq_of_growth`: **functions of polynomial growth are
  rational.**
-/

open MvPolynomial Topology Filter Set FurtherTheory

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {σ : Type*} [Fintype σ] {P : Ideal (MvPolynomial σ ℂ)} {d : ℕ}
  {Y : Fin d → MvPolynomial σ ℂ}

namespace IsFiniteOver

open Classical in
/-- The sum of the values of a function at the points over `y`, weighted for the interpolation of
these values by those of `H`. -/
def fibreSum (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ) (ψ : Zeros P → ℂ) (c : ℂ)
    (y : Fin d → ℂ) : ℂ :=
  ∑ x ∈ h.fibre y, ψ x * ∏ z ∈ h.fibre y, if z = x then 1 else c - eval z.1 H

open Classical in
/-- At the values of `H` the sum has one term. -/
theorem fibreSum_eval (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ) (ψ : Zeros P → ℂ)
    (x₀ : Zeros P) : h.fibreSum H ψ (eval x₀.1 H) (projection P Y x₀) =
      ψ x₀ * ∏ z ∈ h.fibre (projection P Y x₀),
        if z = x₀ then 1 else eval x₀.1 H - eval z.1 H := by
  have hx₀ := (h.mem_fibre (x := x₀)).2 rfl
  refine Finset.sum_eq_single x₀ (fun x _ hne => ?_) fun hn => (hn hx₀).elim
  rw [Finset.prod_eq_zero hx₀, mul_zero]
  rw [if_neg hne.symm, sub_self]

/-- The sum is a polynomial in the argument of the weights. -/
theorem exists_fibreSum_eq_eval (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ)
    (ψ : Zeros P → ℂ) {N : ℕ} (hN : ∀ y, (h.fibre y).card ≤ N) (y : Fin d → ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ N ∧ ∀ c, h.fibreSum H ψ c y = q.eval c := by
  classical
  refine ⟨∑ x ∈ h.fibre y, Polynomial.C (ψ x) * ∏ z ∈ h.fibre y,
    if z = x then 1 else Polynomial.X - Polynomial.C (eval z.1 H),
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_, fun c => ?_⟩
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun z _ => ?_).trans (by simpa using hN y)))
    split_ifs
    · simp
    · exact (Polynomial.natDegree_X_sub_C _).le
  · rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    refine congrArg _ (Finset.prod_congr rfl fun z _ => ?_)
    split_ifs <;> simp

/-- The sum is holomorphic where there are holomorphic sections of the projection. -/
theorem differentiableAt_fibreSum (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ) {ψ : Zeros P → ℂ}
    {y₀ : Fin d → ℂ} {s : Zeros P → (Fin d → ℂ) → Zeros P} (hs₀ : ∀ x ∈ h.fibre y₀, s x y₀ = x)
    (hsc : ∀ x ∈ h.fibre y₀, DifferentiableAt ℂ (fun y => (s x y).1) y₀)
    (hsp : ∀ x ∈ h.fibre y₀, ∀ᶠ y in 𝓝 y₀, projection P Y (s x y) = y)
    (hsx : ∀ x ∈ h.fibre y₀, ∀ᶠ z in 𝓝 x, s x (projection P Y z) = z)
    (hψ : ∀ x ∈ h.fibre y₀, DifferentiableAt ℂ (fun y => ψ (s x y)) y₀) (c : ℂ) :
    DifferentiableAt ℂ (h.fibreSum H ψ c) y₀ := by
  classical
  have hd (x : Zeros P) (z) (hz : z ∈ h.fibre y₀) :
      DifferentiableAt ℂ (fun y => if z = x then 1 else c - eval (s z y).1 H) y₀ := by
    split_ifs
    · exact differentiableAt_const _
    · exact ((AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) H _ trivial).differentiableAt.comp y₀
        (hsc z hz)).const_sub c
  refine DifferentiableAt.congr_of_eventuallyEq (f := fun y => ∑ x ∈ h.fibre y₀,
    ψ (s x y) * ∏ z ∈ h.fibre y₀, if z = x then 1 else c - eval (s z y).1 H)
    (DifferentiableAt.fun_sum fun x hx => (hψ x hx).fun_mul
      (HasFDerivAt.finsetProd fun z hz => (hd x z hz).hasFDerivAt).differentiableAt) ?_
  filter_upwards [h.eventually_fibre_eq hs₀ (fun x hx =>
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hsc x hx).continuousAt) hsp hsx] with y hy
  have h1 : h.fibre y = (h.fibre y₀).image fun x => s x y :=
    Finset.ext fun z => (hy.1 z).trans Finset.mem_image.symm
  rw [fibreSum, h1, Finset.sum_image hy.2]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.prod_image hy.2]
  exact congrArg _ (Finset.prod_congr rfl fun z hz => if_congr (hy.2.eq_iff hz hx) rfl rfl)

/-- The sum grows no faster than a polynomial. -/
theorem exists_norm_fibreSum_le (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ) {ψ : Zeros P → ℂ}
    {C : ℝ} {k : ℕ} (hψ : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x.1‖) ^ k) (c : ℂ) : ∃ (A : ℝ) (K : ℕ), 0 ≤ A ∧
      ∀ y, ‖h.fibreSum H ψ c y‖ ≤ A * (1 + ‖y‖) ^ K := by
  classical
  obtain ⟨N, hN⟩ := h.exists_card_fibre_le
  obtain ⟨B, L, hB, hBL⟩ := h.exists_norm_eval_le H
  obtain ⟨D, l, hD, hDl⟩ := h.exists_norm_le
  have hψ' (x : Zeros P) :
      ‖ψ x‖ ≤ |C| * (1 + D) ^ k * (1 + ‖projection P Y x‖) ^ (l * k) := by
    refine (hψ x).trans ?_
    have h1 : (1 : ℝ) ≤ 1 + ‖projection P Y x‖ := by simp
    rw [pow_mul, mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
      (abs_nonneg C)
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ h1) (hDl x)
  refine ⟨N * (|C| * (1 + D) ^ k * (1 + ‖c‖ + B) ^ N), l * k + L * N, by positivity, fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by simp
  have h2 (x : Zeros P) (hx : x ∈ h.fibre y) :
      ‖ψ x * ∏ z ∈ h.fibre y, if z = x then 1 else c - eval z.1 H‖ ≤
        |C| * (1 + D) ^ k * (1 + ‖y‖) ^ (l * k) * ((1 + ‖c‖ + B) * (1 + ‖y‖) ^ L) ^ N := by
    have h3 : (1 : ℝ) ≤ (1 + ‖c‖ + B) * (1 + ‖y‖) ^ L := by
      refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ h1)
      linarith [norm_nonneg c]
    rw [norm_mul, norm_prod]
    refine mul_le_mul (by simpa [h.mem_fibre.1 hx] using hψ' x) ?_ (by positivity) (by positivity)
    refine (Finset.prod_le_prod (g := fun _ => (1 + ‖c‖ + B) * (1 + ‖y‖) ^ L)
      (fun _ _ => norm_nonneg _) fun z hz => ?_).trans
        ((Finset.prod_const _).trans_le (pow_le_pow_right₀ h3 (hN y)))
    split_ifs
    · simpa using h3
    · refine (norm_sub_le _ _).trans ?_
      have h4 := hBL z
      rw [h.mem_fibre.1 hz] at h4
      have h5 : 1 + ‖c‖ ≤ (1 + ‖c‖) * (1 + ‖y‖) ^ L :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)
      rw [add_mul]
      linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h2).trans ?_)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN y)) (by positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul, pow_add]
  ring

/-- Up to a factor the sum is a polynomial, where it is holomorphic off a hypersurface. -/
theorem exists_eval_eq_mul_fibreSum (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ)
    {e : MvPolynomial (Fin d) ℂ} (he : e ≠ 0) {ψ : Zeros P → ℂ} {C : ℝ} {k : ℕ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x.1‖) ^ k) {c : ℂ}
    (hd : ∀ y, eval y e ≠ 0 → DifferentiableAt ℂ (h.fibreSum H ψ c) y) :
    ∃ g : MvPolynomial (Fin d) ℂ, ∀ y, eval y g = eval y e * h.fibreSum H ψ c y := by
  obtain ⟨A, K, hA, hAK⟩ := h.exists_norm_fibreSum_le H hψ c
  obtain ⟨B, L, hB, hBL⟩ := FurtherNotions.WeightFiltration.exists_norm_eval_le e
  have hle (y : Fin d → ℂ) :
      ‖eval y e * h.fibreSum H ψ c y‖ ≤ ‖eval y e‖ * (A * (1 + ‖y‖) ^ K) :=
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hAK y) (norm_nonneg _))
  have hde (y : Fin d → ℂ) (hy : eval y e ≠ 0) :
      DifferentiableAt ℂ (fun y => eval y e * h.fibreSum H ψ c y) y :=
    ((contDiff_eval e).differentiable one_ne_zero y).mul (hd y hy)
  obtain ⟨g, hg⟩ := Faithful.exists_mvPolynomial_of_growth
    (f := fun y => eval y e * h.fibreSum H ψ c y) (k := L + K) (C := B * A)
    (continuous_iff_continuousAt.2 fun y => by
      by_cases hy : eval y e = 0
      · have := squeeze_zero_norm hle (((MvPolynomial.continuous_eval e).norm.mul
          (continuous_const.mul ((continuous_const.add continuous_norm).pow K))).tendsto' y 0
            (by simp [hy]))
        rwa [ContinuousAt, hy, zero_mul]
      · exact (hde y hy).continuousAt) he hde fun y => (hle y).trans (by
      refine (mul_le_mul_of_nonneg_right (hBL y) (by positivity)).trans_eq ?_
      ring)
  exact ⟨g, fun y => (hg y).symm⟩

open Classical in
/-- Up to the differences of the values of `H` in the fibres, the function is a polynomial. -/
theorem exists_eval_eq_mul_prod_sub (h : IsFiniteOver P Y) (H : MvPolynomial σ ℂ)
    {e : MvPolynomial (Fin d) ℂ} (he : e ≠ 0) {ψ : Zeros P → ℂ} {C : ℝ} {k : ℕ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C * (1 + ‖x.1‖) ^ k)
    (hd : ∀ c y, eval y e ≠ 0 → DifferentiableAt ℂ (h.fibreSum H ψ c) y) :
    ∃ p : MvPolynomial σ ℂ, ∀ x : Zeros P, eval x.1 p = eval (projection P Y x) e * (ψ x *
      ∏ z ∈ h.fibre (projection P Y x), if z = x then 1 else eval x.1 H - eval z.1 H) := by
  obtain ⟨N, hN⟩ := h.exists_card_fibre_le
  choose g hg using fun j : ℕ => h.exists_eval_eq_mul_fibreSum H he hψ (hd j)
  refine ⟨∑ j ∈ Finset.range (N + 1), Polynomial.aeval H
    (Lagrange.basis (Finset.range (N + 1)) (fun j : ℕ => (j : ℂ)) j) * bind₁ Y (g j), fun x => ?_⟩
  obtain ⟨q, hq, hq'⟩ := h.exists_fibreSum_eq_eval H ψ hN (projection P Y x)
  rw [← fibreSum_eval, hq', Faithful.eval_eq_sum_basis hq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : eval x.1 (bind₁ Y (g j)) = eval (projection P Y x) (g j) := eval₂Hom_bind₁ _ _ _ _
  have h2 (q : Polynomial ℂ) : eval x.1 (Polynomial.aeval H q) = q.eval (eval x.1 H) :=
    (Polynomial.aeval_algHom_apply (aeval x.1) H q).symm
  rw [map_mul, h1, h2, hg, hq', mul_left_comm]

end IsFiniteOver

/-- **Functions of polynomial growth are rational.** A function of polynomial growth on an
irreducible complex algebraic set that is holomorphic off a hypersurface is a quotient of
polynomials. -/
theorem exists_eval_mul_eq_of_growth [P.IsPrime] {f : MvPolynomial σ ℂ} (hf : f ∉ P)
    {φ : Zeros P → ℂ} {C : ℝ} {k : ℕ} (hφ : ∀ x, ‖φ x‖ ≤ C * (1 + ‖x.1‖) ^ k)
    (hd : ∀ {d : ℕ} (s : (Fin d → ℂ) → Zeros P) (y : Fin d → ℂ),
      DifferentiableAt ℂ (fun z => (s z).1) y → eval (s y).1 f ≠ 0 →
        DifferentiableAt ℂ (fun z => φ (s z)) y) :
    ∃ p q : MvPolynomial σ ℂ, q ∉ P ∧ ∀ x : Zeros P, φ x * eval x.1 q = eval x.1 p := by
  classical
  obtain ⟨d, Y, H, e, c, h, he, hc⟩ := exists_isFiniteOver_primitive P
  obtain ⟨n, hn, hn0, hnroot, -⟩ := h f
  have : Nonempty (Zeros P) := by
    by_contra hne
    refine hf ?_
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P, mem_vanishingIdeal_iff]
    exact fun x hx => (hne ⟨⟨x, hx⟩⟩).elim
  obtain ⟨m, δ, hm, hδ, hroot, hsimple⟩ := h.exists_simple H
  have he' : e * δ * n.coeff 0 ≠ 0 := mul_ne_zero (mul_ne_zero he hδ) (hn0 hf)
  have hef (x : Zeros P) (hx : eval (projection P Y x) (n.coeff 0) ≠ 0) : eval x.1 f ≠ 0 := by
    intro h0
    have := hnroot x
    rw [h0, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map] at this
    exact hx this
  have key {ψ : Zeros P → ℂ} (hψ : ∀ (s : (Fin d → ℂ) → Zeros P) (y : Fin d → ℂ),
      DifferentiableAt ℂ (fun z => (s z).1) y → eval (s y).1 f ≠ 0 →
        DifferentiableAt ℂ (fun z => ψ (s z)) y) (c' : ℂ) (y : Fin d → ℂ)
      (hy : eval y (e * δ * n.coeff 0) ≠ 0) : DifferentiableAt ℂ (h.fibreSum H ψ c') y := by
    rw [map_mul, map_mul] at hy
    have hs (x : Zeros P) : ∃ s : (Fin d → ℂ) → Zeros P, x ∈ h.fibre y → s y = x ∧
        DifferentiableAt ℂ (fun y => (s y).1) y ∧ (∀ᶠ y in 𝓝 y, projection P Y (s y) = y) ∧
        ∀ᶠ z in 𝓝 x, s (projection P Y z) = z := by
      by_cases hx : x ∈ h.fibre y
      · obtain rfl := h.mem_fibre.1 hx
        obtain ⟨s, hs⟩ := h.exists_section hc hroot (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
          (hsimple x (right_ne_zero_of_mul (left_ne_zero_of_mul hy)))
        exact ⟨s, fun _ => hs⟩
      · exact ⟨fun _ => x, fun h => (hx h).elim⟩
    choose s hs using hs
    refine h.differentiableAt_fibreSum H (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1)
      (fun x hx => (hs x hx).2.2.1) (fun x hx => (hs x hx).2.2.2) (fun x hx =>
        hψ _ _ (hs x hx).2.1 ?_) c'
    rw [(hs x hx).1]
    exact hef x (by rw [h.mem_fibre.1 hx]; exact right_ne_zero_of_mul hy)
  obtain ⟨p, hp⟩ := h.exists_eval_eq_mul_prod_sub H he' hφ (key hd)
  obtain ⟨q, hq⟩ := h.exists_eval_eq_mul_prod_sub H he' (ψ := fun _ => 1) (C := 1) (k := 0)
    (fun _ => by simp) (key fun _ _ _ _ => differentiableAt_const _)
  refine ⟨p, q, fun hqP => ?_, fun x => by rw [hp, hq]; ring⟩
  obtain ⟨x, hx⟩ := (Faithful.dense_eval_ne_zero he').preimage h.isOpenMap |>.nonempty
  replace hx : eval (projection P Y x) (e * δ * n.coeff 0) ≠ 0 := hx
  refine mul_ne_zero hx ?_ ((hq x).symm.trans (x.2 q hqP))
  rw [one_mul]
  refine Finset.prod_ne_zero_iff.2 fun z hz => ?_
  split_ifs with hzx
  · exact one_ne_zero
  · refine sub_ne_zero.2 fun hH => hzx (Subtype.ext (funext fun j => ?_))
    rw [map_mul, map_mul] at hx
    refine mul_left_cancel₀ (left_ne_zero_of_mul (left_ne_zero_of_mul hx)) ?_
    have h1 := hc z j
    rw [h.mem_fibre.1 hz, ← hH] at h1
    exact h1.trans (hc x j).symm

end FurtherNotions.WeightFiltration
