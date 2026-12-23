/-
The scalar kernels: regularised products of a Möbius function as quotients of Gamma values.
-/
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Scalar kernels

For `ξ t = (t + b) / (t - b)` the regularised products are `Γ (1 + η (t - b)) / Γ (1 + η (t + b))`
and the monodromy is `(q z - 1) / (z - q)` with `z = exp (2πit)`, `q = exp (2πib)`.  Multiplying
the inverse of the first by the factor that occurs in the exchange relations gives an entire
function.
-/

noncomputable section

open Filter Topology Finset Complex
open scoped Real

namespace QuantumGroup.GTL

/-- `exp (2πiu)`. -/
def cycExp (u : ℂ) : ℂ :=
  Complex.exp (2 * π * I * u)

/-- The exponential of a sum. -/
theorem cycExp_add (u v : ℂ) : cycExp (u + v) = cycExp u * cycExp v := by
  simp [cycExp, mul_add, Complex.exp_add]

/-- `exp (2πiu)` is not zero. -/
theorem cycExp_ne_zero (u : ℂ) : cycExp u ≠ 0 :=
  Complex.exp_ne_zero _

/-- `exp (2πi (-u))` is the inverse. -/
theorem cycExp_neg (u : ℂ) : cycExp (-u) = (cycExp u)⁻¹ := by
  simp [cycExp, Complex.exp_neg]

/-- `exp (2πiu) = 1` only at the integers. -/
theorem cycExp_eq_one_iff {u : ℂ} : cycExp u = 1 ↔ ∃ n : ℤ, u = n := by
  rw [cycExp, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [h]; ring)

/-- `exp (2πiu)` is analytic. -/
theorem analyticAt_cycExp (u : ℂ) : AnalyticAt ℂ cycExp u :=
  Differentiable.analyticAt (by unfold cycExp; fun_prop) u

/-- The Gamma function is analytic off its poles. -/
theorem analyticAt_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : AnalyticAt ℂ Complex.Gamma s := by
  have h := (Complex.differentiable_one_div_Gamma.analyticAt s).inv
    (inv_ne_zero (Complex.Gamma_ne_zero hs))
  simpa [Pi.inv_def] using h

/-- The reflection formula for the reciprocals. -/
theorem inv_Gamma_one_add_mul_one_sub (x : ℂ) :
    x * ((Gamma (1 + x))⁻¹ * (Gamma (1 - x))⁻¹) = Complex.sin (π * x) / π := by
  rw [← mul_assoc, add_comm (1 : ℂ) x, ← Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    ← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]

/-- A rational product regularised by harmonic numbers tends to a quotient of Gamma values. -/
theorem tendsto_gamma_ratio (α β : ℂ) (hβ : ∀ n : ℕ, (n : ℂ) + 1 + β ≠ 0) :
    Tendsto (fun N : ℕ => Complex.exp ((α - β) *
        ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) *
      ∏ n ∈ range N, (((n : ℂ) + 1 + α) / ((n : ℂ) + 1 + β))) atTop
      (𝓝 (Gamma (1 + β) * (Gamma (1 + α))⁻¹)) := by
  by_cases hα : ∃ n : ℕ, (n : ℂ) + 1 + α = 0
  · obtain ⟨n, hn⟩ := hα
    rw [(Complex.Gamma_eq_zero_iff (1 + α)).2 ⟨n, by linear_combination hn⟩, inv_zero, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with N hN
    rw [Finset.prod_eq_zero (mem_range.2 hN) (by rw [hn, zero_div]), mul_zero]
  push Not at hα
  have hden : ∀ c : ℂ, (∀ n : ℕ, (n : ℂ) + 1 + c ≠ 0) → ∀ N : ℕ,
      ∏ j ∈ range N, (1 + c + j) ≠ 0 := fun c hc N =>
    prod_ne_zero_iff.2 fun j _ => fun h => hc j (by rw [← h]; ring)
  have hlim : Tendsto (fun N : ℕ => ((harmonic N : ℂ) - Complex.log N) -
      Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    have := ((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log).sub_const
      (Real.eulerMascheroniConstant : ℂ)
    rw [sub_self] at this
    refine this.congr fun N => ?_
    simp [Complex.natCast_log]
  have hrest : Tendsto (fun N : ℕ => Complex.exp ((β - α) *
      (((harmonic N : ℂ) - Complex.log N) - Real.eulerMascheroniConstant)) *
      (((N : ℂ) + 1 + β) / ((N : ℂ) + 1 + α))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ => Complex.exp ((β - α) *
        (((harmonic N : ℂ) - Complex.log N) - Real.eulerMascheroniConstant))) atTop (𝓝 1) := by
      simpa using (hlim.const_mul (β - α)).cexp
    have h2 : Tendsto (fun N : ℕ => ((N : ℂ) + 1 + β) / ((N : ℂ) + 1 + α)) atTop (𝓝 1) := by
      have h3 := tendsto_natCast_div_add_atTop (1 + α)
      have h4 : Tendsto (fun N : ℕ => ((N : ℂ) + (1 + β))⁻¹ ) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp
          ((tendsto_add_const_cobounded _).comp tendsto_natCast_atTop_cobounded)
      have h5 := tendsto_natCast_div_add_atTop (1 + β)
      have := h3.div h5 one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
      simp only [Pi.div_apply]
      have := hα N
      have := hβ N
      rw [← add_assoc, ← add_assoc]
      field_simp
    simpa using h1.mul h2
  have hmain := ((Complex.GammaSeq_tendsto_Gamma (1 + β)).mul
    ((Complex.GammaSeq_tendsto_Gamma (1 + α)).inv₀ (Complex.Gamma_ne_zero fun m h =>
      hα m (by linear_combination h)))).mul hrest
  rw [mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hp : (N : ℂ) ^ (1 + β) * ((N : ℂ) ^ (1 + α))⁻¹ *
      Complex.exp ((β - α) * (((harmonic N : ℂ) - Complex.log N) -
        Real.eulerMascheroniConstant)) =
      Complex.exp ((α - β) * ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) := by
    rw [cpow_def_of_ne_zero hN', cpow_def_of_ne_zero hN', ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    ring
  rw [prod_div_distrib, ← hp, Complex.GammaSeq, Complex.GammaSeq, prod_range_succ,
    prod_range_succ]
  have e : ∀ c : ℂ, ∏ n ∈ range N, ((n : ℂ) + 1 + c) = ∏ j ∈ range N, (1 + c + j) := fun c =>
    prod_congr rfl fun j _ => by ring
  rw [e α, e β, add_right_comm (N : ℂ) 1 α, add_right_comm (N : ℂ) 1 β]
  have := hden α hα N
  have := hden β hβ N
  have := hα N
  have := hβ N
  have : (N : ℂ) ^ (1 + α) ≠ 0 := fun h => hN' ((cpow_eq_zero_iff _ _).1 h).1
  have : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  have : (N : ℂ) + α + 1 ≠ 0 := by rwa [add_right_comm]
  have : (N : ℂ) + β + 1 ≠ 0 := by rwa [add_right_comm]
  have : 1 + β + (N : ℂ) ≠ 0 := fun h => hβ N (by linear_combination h)
  have : 1 + α + (N : ℂ) ≠ 0 := fun h => hα N (by linear_combination h)
  field_simp
  ring

/-- The Möbius function `(t + b) / (t - b)`. -/
def mobius (b t : ℂ) : ℂ :=
  (t + b) / (t - b)

/-- The Möbius function is regular, with residue `2b` at infinity. -/
theorem isRegular_mobius (b : ℂ) : IsRegular (mobius b) (2 * b) {b} := by
  refine ⟨fun u hu => ?_, fun s => (1 + b * s) / (1 - b * s), ?_, by simp, ?_, ‖b‖, fun u hu => ?_⟩
  · exact (analyticAt_id.add analyticAt_const).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.2 (by simpa using hu))
  · exact AnalyticAt.div (by fun_prop) (by fun_prop) (by simp)
  · have h1 : HasDerivAt (fun s : ℂ => 1 + b * s) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).const_add 1
    have h2 : HasDerivAt (fun s : ℂ => 1 - b * s) (-b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul b).const_sub 1
    convert h1.fun_div h2 (by simp) using 1
    simp
    ring
  · have hu0 : u ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hu
      exact not_lt.2 (norm_nonneg b) hu
    simp only [mobius]
    field_simp

/-- The regularised products of the Möbius function. -/
theorem regProd_mobius {η : ℂ} (hη : η = 1 ∨ η = -1) (b : ℂ) {t : ℂ} (ht : t ∈ regSet η {b}) :
    regProd η (mobius b) (2 * b) t =
      Gamma (1 + η * (t - b)) * (Gamma (1 + η * (t + b)))⁻¹ := by
  refine tendsto_nhds_unique ((isRegular_mobius b).tendsto_regProd hη ht) ?_
  refine (tendsto_gamma_ratio (η * (t + b)) (η * (t - b)) fun n h => ht n ?_).congr fun N => ?_
  · rw [Finset.mem_singleton]
    rcases hη with rfl | rfl
    · linear_combination h
    · linear_combination (-1 : ℂ) * h
  · rw [regPartial_of_sign hη, ← Complex.exp_eq_exp_ℂ, smul_eq_mul]
    congr 1
    · congr 1
      ring
    · refine prod_congr rfl fun n _ => ?_
      rcases hη with rfl | rfl
      · rw [mobius]
        ring_nf
      · rw [mobius, ← neg_div_neg_eq (t + -1 * ((n : ℂ) + 1) + b)]
        ring_nf

/-- The monodromy of the Möbius function. -/
theorem monodromy_mobius (b : ℂ) {t : ℂ} (ht : t ∈ perSet {b}) :
    monodromy (mobius b) t = (cycExp b * cycExp t - 1) / (cycExp t - cycExp b) := by
  have h1 := perSet_subset_regSet (.inl rfl : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1) _ ht
  have h2 := perSet_subset_regSet (.inr rfl : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1) _ ht
  rw [(isRegular_mobius b).monodromy_eq h1 h2, regProd_mobius (.inl rfl) b h1,
    regProd_mobius (.inr rfl) b h2, mobius]
  have hne : ∀ n : ℤ, t - b ≠ n := fun n h => ht b (mem_singleton_self b) n (by linear_combination h)
  have hsin : Complex.sin (π * (t - b)) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k h
    exact hne k (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      (by linear_combination h))
  have hm := inv_Gamma_one_add_mul_one_sub (t - b)
  have hp := inv_Gamma_one_add_mul_one_sub (t + b)
  have hden : cycExp t - cycExp b ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have : cycExp (t - b) = 1 := by
      rw [sub_eq_add_neg, cycExp_add, cycExp_neg, h, mul_inv_cancel₀ (cycExp_ne_zero b)]
    obtain ⟨n, hn⟩ := cycExp_eq_one_iff.1 this
    exact hne n hn
  have key : Complex.sin (π * (t + b)) / Complex.sin (π * (t - b)) =
      (cycExp b * cycExp t - 1) / (cycExp t - cycExp b) := by
    rw [div_eq_div_iff hsin hden]
    simp only [Complex.sin, cycExp]
    have e1 : Complex.exp (2 * π * I * b) =
        Complex.exp (π * b * I) * Complex.exp (π * b * I) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (2 * π * I * t) =
        Complex.exp (π * t * I) * Complex.exp (π * t * I) := by
      rw [← Complex.exp_add]; ring_nf
    rw [e1, e2, show -((π : ℂ) * (t + b)) * I = -(π * t * I) + -(π * b * I) by ring,
      show (π : ℂ) * (t + b) * I = π * t * I + π * b * I by ring,
      show -((π : ℂ) * (t - b)) * I = -(π * t * I) + π * b * I by ring,
      show (π : ℂ) * (t - b) * I = π * t * I + -(π * b * I) by ring]
    simp only [Complex.exp_add, Complex.exp_neg]
    field_simp
    ring
  rw [← key, eq_div_iff hsin]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [div_eq_iff hpi |>.1 hm.symm, div_eq_iff hpi |>.1 hp.symm]
  have htb : t - b ≠ 0 := by simpa using hne 0
  have g1 : Gamma (1 + (t - b)) ≠ 0 := Gamma_ne_zero fun m h =>
    hne (-(m : ℤ) - 1) (by push_cast; linear_combination h)
  have g2 : Gamma (1 - (t - b)) ≠ 0 := Gamma_ne_zero fun m h =>
    hne ((m : ℤ) + 1) (by push_cast; linear_combination (-1 : ℂ) * h)
  simp only [one_mul, neg_mul, ← sub_eq_add_neg]
  field_simp

/-- The entire function left in the exchange relations. -/
def exchangeKernel (c a x : ℂ) : ℂ :=
  2 * π * I * Complex.exp (π * I * c) * ((Gamma (1 - x - a))⁻¹ * (Gamma (1 + x - a))⁻¹)

/-- The kernel is even. -/
theorem exchangeKernel_neg (c a x : ℂ) : exchangeKernel c a (-x) = exchangeKernel c a x := by
  simp only [exchangeKernel, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (Gamma (1 + x - a))⁻¹]

/-- The kernel is entire. -/
theorem analyticAt_exchangeKernel (c a x : ℂ) : AnalyticAt ℂ (exchangeKernel c a) x := by
  refine analyticAt_const.mul (AnalyticAt.mul ?_ ?_)
  · exact (differentiable_one_div_Gamma.analyticAt _).comp_of_eq
      (f := fun x => 1 - x - a) (by fun_prop) rfl
  · exact (differentiable_one_div_Gamma.analyticAt _).comp_of_eq
      (f := fun x => 1 + x - a) (by fun_prop) rfl

/-- The poles of the Gamma factor of an exchange relation are cancelled: with `e = exp (2πi·)` and
`x = u - w`, `(e u - e (w + εa)) Γ(1 + εt + a) / Γ(1 + εt - a) = (x - εa) e^{πi(u+w)} κ(x)` for
`t = w - u`, where `κ` is entire. -/
theorem exchangeKernel_spec {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (a u w : ℂ)
    (h : ∀ m : ℕ, 1 + (ε * (w - u) + a) ≠ -m) :
    (cycExp u - cycExp (w + ε * a)) *
        (Gamma (1 + (ε * (w - u) + a)) * (Gamma (1 + (ε * (w - u) - a)))⁻¹) =
      ((u - w) - ε * a) * Complex.exp (π * I * (u + w)) * exchangeKernel (ε * a) a (u - w) := by
  have hΓ := Gamma_ne_zero h
  have key : ∀ y : ℂ, Gamma (1 + y) ≠ 0 → (cycExp y - 1) * Gamma (1 + y) =
      2 * π * I * Complex.exp (π * I * y) * (y * (Gamma (1 - y))⁻¹) := by
    intro y hy
    have hs : cycExp y - 1 = 2 * I * Complex.exp (π * I * y) * Complex.sin (π * y) := by
      rw [cycExp, Complex.sin, show 2 * (π : ℂ) * I * y = π * I * y + π * I * y by ring,
        show -((π : ℂ) * y) * I = -(π * I * y) by ring,
        show (π : ℂ) * y * I = π * I * y by ring, Complex.exp_add, Complex.exp_neg]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    have hr := (div_eq_iff (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)).1
      (inv_Gamma_one_add_mul_one_sub y).symm
    rw [hs, hr]
    field_simp
  rcases hε with rfl | rfl
  · have e : cycExp u - cycExp (w + 1 * a) =
        -cycExp u * (cycExp (1 * (w - u) + a) - 1) := by
      rw [neg_mul, mul_sub, mul_one, ← cycExp_add,
        show u + (1 * (w - u) + a) = w + 1 * a by ring]
      ring
    rw [e, mul_assoc, ← mul_assoc (cycExp (1 * (w - u) + a) - 1), key _ hΓ, exchangeKernel,
      cycExp, show 2 * (π : ℂ) * I * u = π * I * (u + w) + π * I * (1 * a) -
        π * I * (1 * (w - u) + a) by ring, Complex.exp_sub, Complex.exp_add]
    rw [show 1 + (1 * (w - u) - a) = 1 - (u - w) - a by ring,
      show 1 - (1 * (w - u) + a) = 1 + (u - w) - a by ring]
    field_simp
    ring
  · have e : cycExp u - cycExp (w + -1 * a) =
        cycExp (w + -1 * a) * (cycExp (-1 * (w - u) + a) - 1) := by
      rw [mul_sub, mul_one, ← cycExp_add,
        show w + -1 * a + (-1 * (w - u) + a) = u by ring]
    rw [e, mul_assoc, ← mul_assoc (cycExp (-1 * (w - u) + a) - 1), key _ hΓ, exchangeKernel,
      cycExp, show 2 * (π : ℂ) * I * (w + -1 * a) = π * I * (u + w) + π * I * (-1 * a) -
        π * I * (-1 * (w - u) + a) by ring, Complex.exp_sub, Complex.exp_add]
    rw [show 1 + (-1 * (w - u) - a) = 1 + (u - w) - a by ring,
      show 1 - (-1 * (w - u) + a) = 1 - (u - w) - a by ring]
    field_simp
    ring

end QuantumGroup.GTL
