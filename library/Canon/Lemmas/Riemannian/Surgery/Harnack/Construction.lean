/-
The space-time connection of a Ricci flow, and the evolution of Hamilton's Harnack expressions.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.SpaceTime
import Canon.Lemmas.Riemannian.Tensor.Evolution

/-!
# Hamilton's Harnack expressions evolve as a curvature tensor

For Levi-Civita data evolving by the flow of Ricci and an invertible time `t`, the expressions
`Rm`, `t P` and `t² M` of Hamilton's Harnack inequality, with
`P_jkl = ∇_l R_jk - ∇_k R_jl` and `M_ij = ∂_t R_ij + R_ia R_aj - ½ ∇_i ∇_j R + R_ij / 2t`,
are the blocks of one four-tensor `LeviCivita.harnackTensor` on space-time, the index `none` being
the time. It is `t` times the curvature of the connection `LeviCivita.spaceTime`, so it satisfies

  `(D_t - Δ) S = reaction (S, S)`,

where `D_t` is the derivative in time in the gauge `LeviCivita.timeGauge`.

* `LeviCivita.spaceTime`: the space-time connection.
* `LeviCivita.timeHarnack_eq`: the evolution equation.
-/

namespace TensorCalc

open Finset Function

namespace LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ σ : A)

/-- The derivative `∇_a Ric_jk`. -/
def ricDeriv (a j k : ι) : A :=
  C.d a (C.ric j k) - ∑ l, (C.Γ a j l * C.ric l k + C.Γ a k l * C.ric j l)

/-- The scalar curvature. -/
def scalar : A := ∑ a, ∑ b, C.G a b * C.ric a b

/-- The Ricci tensor with one index up. -/
def ricUp (i l : ι) : A := ∑ a, C.G a l * C.ric i a

/-- The gradient of the scalar curvature. -/
def gradScalar (l : ι) : A := ∑ a, C.G a l * C.d a C.scalar

/-- Hamilton's expression `t P_jkl`. -/
def harnackP (j k l : ι) : A := τ * (C.ricDeriv l j k - C.ricDeriv k j l)

/-- Hamilton's expression `t² M_ij`. -/
noncomputable def harnackM (i j : ι) : A :=
  τ ^ 2 * (D (C.ric i j) + ∑ a, C.ricUp i a * C.ric a j -
    (algebraMap ℝ A (1 / 2 : ℝ)) * (C.d i (C.d j C.scalar) - ∑ l, C.Γ i j l * C.d l C.scalar)) + (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.ric i j

/-- The four-tensor on space-time made of `Rm`, `t P` and `t² M`. -/
noncomputable def harnackTensor : Option ι → Option ι → Option ι → Option ι → A
  | some i, some j, some k, some l => C.rmLow i j k l
  | none, some j, some k, some l => C.harnackP τ j k l
  | some i, none, some k, some l => -C.harnackP τ i k l
  | some i, some j, none, some l => C.harnackP τ l i j
  | some i, some j, some k, none => -C.harnackP τ k i j
  | none, some j, some k, none => C.harnackM D τ j k
  | none, some j, none, some l => -C.harnackM D τ j l
  | some i, none, none, some l => C.harnackM D τ i l
  | some i, none, some k, none => -C.harnackM D τ i k
  | none, none, _, _ => 0
  | _, _, none, none => 0

/-- The gauge of the derivative in time. -/
noncomputable def timeGauge : Option ι → Option ι → A
  | some i, some l => -C.ricUp i l
  | none, some l => -((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.gradScalar l)
  | _, none => 0

/-- The symbols of space-time. -/
noncomputable def spaceTimeΓ : Option ι → Option ι → Option ι → A
  | some i, some j, some l => C.Γ i j l
  | none, some i, some l => τ * -C.ricUp i l - if i = l then (algebraMap ℝ A (1 / 2 : ℝ)) else 0
  | some i, none, some l => τ * -C.ricUp i l - if i = l then (algebraMap ℝ A (1 / 2 : ℝ)) else 0
  | none, none, some l => τ * -((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.gradScalar l)
  | none, none, none => -(algebraMap ℝ A (1 / 2 : ℝ))
  | some _, _, none => 0
  | none, some _, none => 0

/-- The inverse metric, zero in the direction of time. -/
def spaceG : Option ι → Option ι → A
  | some a, some b => C.G a b
  | _, _ => 0

/-- The derivations of space-time. -/
def spaceTimeD : Option ι → Derivation ℝ A A
  | some i => C.d i
  | none => τ • D

variable {C D τ σ}

omit [Fintype ι] [DecidableEq ι] in
/-- Two halves make one. -/
theorem two_halves : ((algebraMap ℝ A (1 / 2 : ℝ)) : A) + (algebraMap ℝ A (1 / 2 : ℝ)) = 1 := by
  rw [← map_add]
  norm_num

theorem ricDeriv_symm (a j k : ι) : C.ricDeriv a j k = C.ricDeriv a k j := by
  simp only [ricDeriv, C.ric_symm j k, C.ric_symm _ k, C.ric_symm j _]
  exact congrArg _ (sum_congr rfl fun l _ => add_comm _ _)

/-- The derivative of the Ricci tensor with an index up. -/
theorem deriv_ricUp (i j l : ι) :
    C.d i (C.ricUp j l) + ∑ m, C.Γ i m l * C.ricUp j m - ∑ m, C.Γ i j m * C.ricUp m l =
      ∑ a, C.G a l * C.ricDeriv i j a := by
  have e1 : C.d i (C.ricUp j l) = ∑ a, C.G a l * C.d i (C.ric j a) -
      (∑ a, (∑ m, C.Γ i m a * C.G m l) * C.ric j a) -
      ∑ a, (∑ m, C.Γ i m l * C.G a m) * C.ric j a := by
    rw [ricUp, map_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    have h := C.parallel_G i a l
    rw [sum_add_distrib] at h
    simp only [Derivation.leibniz, smul_eq_mul]
    linear_combination (C.ric j a) * h
  have e2 : ∑ m, C.Γ i m l * C.ricUp j m = ∑ a, (∑ m, C.Γ i m l * C.G a m) * C.ric j a := by
    simp only [ricUp, mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  have e3 : ∑ m, C.Γ i j m * C.ricUp m l = ∑ a, C.G a l * ∑ m, C.Γ i j m * C.ric m a := by
    simp only [ricUp, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => by ring
  have e4 : ∑ a, (∑ m, C.Γ i m a * C.G m l) * C.ric j a =
      ∑ a, C.G a l * ∑ m, C.Γ i a m * C.ric j m := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => by ring
  rw [e1, e2, e3, e4]
  simp only [ricDeriv, sum_add_distrib, mul_sub, mul_add, sum_sub_distrib]
  ring

/-- The trace of the derivative of the Ricci tensor. -/
theorem sum_G_ricDeriv (j : ι) :
    ∑ a, ∑ b, C.G a b * C.ricDeriv j a b = C.d j C.scalar := by
  have hs : C.scalar = ∑ a, C.ricUp a a := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [C.G_symm a b]
  have h : ∀ a, C.d j (C.ricUp a a) + ∑ m, C.Γ j m a * C.ricUp a m -
      ∑ m, C.Γ j a m * C.ricUp m a = ∑ b, C.G a b * C.ricDeriv j a b := fun a => by
    rw [deriv_ricUp]
    exact sum_congr rfl fun b _ => by rw [C.G_symm b a]
  simp only [← h, sum_add_distrib, sum_sub_distrib, hs, map_sum]
  rw [sum_comm (f := fun a m => C.Γ j m a * C.ricUp a m), add_sub_cancel_right]

/-- The divergence of the Ricci tensor is half the differential of the scalar curvature. -/
theorem sum_G_ricDeriv_div (j : ι) :
    ∑ a, ∑ b, C.G a b * C.ricDeriv a b j = (algebraMap ℝ A (1 / 2 : ℝ)) * C.d j C.scalar := by
  have hr : ∀ a p q, C.ricDeriv a p q = ∑ u, ∑ v, C.G u v * C.nablaRm a u p q v := fun a p q => by
    rw [← C.nabla_ricTensor a p q, nabla, cov_cons, Fintype.sum_bool, ricDeriv, sum_add_distrib]
    simp only [ricTensor, cond_true, cond_false, update_self, ne_eq, Bool.false_eq_true,
      Bool.true_eq_false, not_false_eq_true, update_of_ne]
    ring
  let X : A := ∑ a, ∑ b, C.G a b * C.ricDeriv a b j
  have h1 : ∑ p, ∑ q, C.G p q * ∑ a, ∑ b, C.G a b * C.nablaRm a p b q j = -X := by
    simp only [X, hr, mul_sum, ← sum_neg_distrib]
    calc _ = ∑ a, ∑ b, ∑ p, ∑ q, C.G p q * (C.G a b * C.nablaRm a p b q j) := by
          calc _ = ∑ p, ∑ a, ∑ q, ∑ b, C.G p q * (C.G a b * C.nablaRm a p b q j) :=
                sum_congr rfl fun p _ => sum_comm
            _ = ∑ a, ∑ p, ∑ q, ∑ b, C.G p q * (C.G a b * C.nablaRm a p b q j) := sum_comm
            _ = ∑ a, ∑ p, ∑ b, ∑ q, C.G p q * (C.G a b * C.nablaRm a p b q j) :=
                sum_congr rfl fun a _ => sum_congr rfl fun p _ => sum_comm
            _ = _ := sum_congr rfl fun a _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => by rw [C.nablaRm_antisymm_right a p b q j]; ring
  have h2 : ∀ p q, ∑ a, ∑ b, C.G a b * C.nablaRm a p b q j =
      C.ricDeriv q j p - C.ricDeriv j q p := fun p q => by
    rw [C.sum_G_nablaRm, C.nabla_ricTensor, C.nabla_ricTensor, hr, hr]
  simp only [h2, mul_sub, sum_sub_distrib] at h1
  have h3 : ∑ p, ∑ q, C.G p q * C.ricDeriv q j p = X := by
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by
      rw [C.G_symm p q, C.ricDeriv_symm q j p]
  have h4 : ∑ p, ∑ q, C.G p q * C.ricDeriv j q p = C.d j C.scalar := by
    rw [← sum_G_ricDeriv]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [C.ricDeriv_symm j q p]
  rw [h3, h4] at h1
  change X = _
  linear_combination ((algebraMap ℝ A (1 / 2 : ℝ)) : A) * h1 - X * two_halves (A := A)

theorem harnackP_antisymm (j k l : ι) : C.harnackP τ j k l = -C.harnackP τ j l k := by
  rw [harnackP, harnackP]
  ring

theorem harnackP_cyclic (j k l : ι) :
    C.harnackP τ j k l + C.harnackP τ k l j + C.harnackP τ l j k = 0 := by
  simp only [harnackP, C.ricDeriv_symm l j k, C.ricDeriv_symm k l j, C.ricDeriv_symm j k l]
  ring

theorem harnackM_symm (i j : ι) : C.harnackM D τ i j = C.harnackM D τ j i := by
  have e : ∑ a, C.ricUp i a * C.ric a j = ∑ a, C.ricUp j a * C.ric a i := by
    simp only [ricUp, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [C.G_symm a b, C.ric_symm b j, C.ric_symm i a]
      ring
  simp only [harnackM, C.ric_symm i j, e, C.d_comm i j, C.Γ_symm i j]

theorem harnackTensor_antisymm (a b c d : Option ι) :
    C.harnackTensor D τ a b c d = -C.harnackTensor D τ b a c d := by
  rcases a with _ | i <;> rcases b with _ | j <;> rcases c with _ | k <;> rcases d with _ | l <;>
    simp only [harnackTensor, neg_zero, neg_neg]
  all_goals first
    | exact C.rmLow_antisymm _ _ _ _
    | exact C.harnackP_antisymm _ _ _
    | (simp only [harnackP]; ring)

theorem harnackTensor_antisymm_right (a b c d : Option ι) :
    C.harnackTensor D τ a b c d = -C.harnackTensor D τ a b d c := by
  rcases a with _ | i <;> rcases b with _ | j <;> rcases c with _ | k <;> rcases d with _ | l <;>
    simp only [harnackTensor, neg_zero, neg_neg]
  all_goals first
    | exact C.rmLow_antisymm_right _ _ _ _
    | exact C.harnackP_antisymm _ _ _
    | (simp only [harnackP]; ring)

theorem harnackTensor_pair (a b c d : Option ι) :
    C.harnackTensor D τ a b c d = C.harnackTensor D τ c d a b := by
  rcases a with _ | i <;> rcases b with _ | j <;> rcases c with _ | k <;> rcases d with _ | l <;>
    simp only [harnackTensor]
  all_goals first
    | exact C.rmLow_pair _ _ _ _
    | exact C.harnackM_symm _ _
    | exact congrArg Neg.neg (C.harnackM_symm _ _)

theorem harnackTensor_bianchi (a b c d : Option ι) :
    C.harnackTensor D τ a b c d + C.harnackTensor D τ b c a d + C.harnackTensor D τ c a b d =
      0 := by
  rcases a with _ | i <;> rcases b with _ | j <;> rcases c with _ | k <;> rcases d with _ | l <;>
    simp only [harnackTensor]
  all_goals first
    | exact C.rmLow_bianchi _ _ _ _
    | ring1
    | linear_combination C.harnackM_symm j k
    | linear_combination C.harnackM_symm i k
    | linear_combination C.harnackM_symm i j
    | linear_combination -C.harnackM_symm j k
    | linear_combination -C.harnackM_symm i k
    | linear_combination -C.harnackM_symm i j
    | linear_combination -C.harnackP_cyclic k i j
    | linear_combination C.harnackP_cyclic j k l - C.harnackP_antisymm k j l
    | linear_combination C.harnackP_cyclic i j l - C.harnackP_antisymm j i l
    | linear_combination C.harnackP_cyclic k i l - C.harnackP_antisymm i k l

variable (hτ : ∀ i, C.d i τ = 0) (hDτ : D τ = 1) (hσ : τ * σ = 1) (h : C.IsFlow D)
  (hscal : D C.scalar = C.lapFun C.scalar + 2 * ∑ a, ∑ b, C.ricUp a b * C.ricUp b a)

include h in
/-- The derivative in time of the inverse metric. -/
theorem derivation_G_flow (a b : ι) : D (C.G a b) = 2 * ∑ p, C.G a p * C.ricUp p b := by
  rw [C.derivation_G]
  simp only [h.metric, ricUp, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- The contraction of space-time with the scaled inverse metric. -/
theorem sum_option_spaceG (F : Option ι → Option ι → A) :
    ∑ a, ∑ b, C.spaceG a b * F a b = ∑ a, ∑ b, C.G a b * F (some a) (some b) := by
  simp [Fintype.sum_option, spaceG]

omit [Algebra ℝ A] in
include hσ in
theorem cancel_scaling (x y : A) : τ * x * (σ * y) = x * y := by
  linear_combination (x * y) * hσ

include hσ in
/-- The Ricci contraction of space-time in its values. -/
theorem ricContr_spaceTime (u v : Option ι) :
    ricContr (fun a b => τ * C.spaceG a b) (fun a b c d => σ * C.harnackTensor D τ a b c d) u v =
      ∑ a, ∑ b, C.G a b * C.harnackTensor D τ (some a) u v (some b) := by
  simp only [ricContr, cancel_scaling hσ]
  exact sum_option_spaceG fun a b => C.harnackTensor D τ a u v b

theorem sum_G_harnack_space (j k : ι) :
    ∑ a, ∑ b, C.G a b * C.harnackTensor D τ (some a) (some j) (some k) (some b) = C.ric j k := by
  simp only [harnackTensor, C.ric_eq_sum]

theorem sum_G_harnack_mixed (j : ι) :
    ∑ a, ∑ b, C.G a b * C.harnackTensor D τ (some a) (some j) none (some b) =
      (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar := by
  simp only [harnackTensor, harnackP, mul_sub, sum_sub_distrib, mul_left_comm _ τ, ← mul_sum]
  have e1 : ∑ a, ∑ b, C.G a b * C.ricDeriv j b a = C.d j C.scalar := by
    rw [← sum_G_ricDeriv]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [C.ricDeriv_symm j b a]
  rw [e1, sum_G_ricDeriv_div]
  linear_combination -(τ * C.d j C.scalar) * two_halves (A := A)

theorem sum_G_harnack_mixed' (j : ι) :
    ∑ a, ∑ b, C.G a b * C.harnackTensor D τ (some a) none (some j) (some b) =
      (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar := by
  rw [← sum_G_harnack_mixed, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [C.G_symm b a, harnackTensor_pair, harnackTensor_antisymm, harnackTensor_antisymm_right]
  ring

/-- Raising an index of the Ricci tensor. -/
theorem sum_G_ric (p b : ι) : ∑ a, C.G a p * C.ric a b = C.ricUp b p :=
  sum_congr rfl fun a _ => by rw [C.ric_symm a b]

include h hscal in
theorem sum_G_harnack_time :
    ∑ a, ∑ b, C.G a b * C.harnackTensor D τ (some a) none none (some b) =
      (algebraMap ℝ A (1 / 2 : ℝ)) * τ ^ 2 * D C.scalar + (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.scalar := by
  let N : A := ∑ a, ∑ b, C.ricUp a b * C.ricUp b a
  have e2 : ∑ a, ∑ b, C.G a b * ∑ p, C.ricUp a p * C.ric p b = N := by
    refine sum_congr rfl fun a _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_G_ric a p, mul_sum]
    exact sum_congr rfl fun b _ => by rw [C.G_symm b a, C.ric_symm b p]; ring
  have e1 : ∑ a, ∑ b, C.G a b * D (C.ric a b) = D C.scalar - 2 * N := by
    rw [eq_sub_iff_add_eq, scalar]
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib, derivation_G_flow h]
    refine congrArg _ ?_
    simp only [N, mul_sum]
    rw [sum_comm (f := fun a b => ∑ p, C.ric a b * (2 * (C.G a p * C.ricUp p b)))]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_G_ric p b]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have e3 : ∑ a, ∑ b, C.G a b * (C.d a (C.d b C.scalar) - ∑ l, C.Γ a b l * C.d l C.scalar) =
      C.lapFun C.scalar := rfl
  simp only [harnackTensor, harnackM, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    mul_left_comm (C.G _ _), ← mul_sum]
  simp only [mul_sub, sum_sub_distrib] at e3
  rw [e1, e2, ← scalar]
  linear_combination τ ^ 2 * (algebraMap ℝ A (1 / 2 : ℝ)) * hscal - τ ^ 2 * (algebraMap ℝ A (1 / 2 : ℝ)) * e3 - τ ^ 2 * (D C.scalar) * two_halves (A := A)
    + τ ^ 2 * N * two_halves (A := A)

include hτ in
theorem d_scaled (i : ι) (x : A) : C.d i (τ * x) = τ * C.d i x := by
  rw [Derivation.leibniz, hτ]
  simp

omit [Fintype ι] in
theorem d_half (E : Derivation ℝ A A) (p q : ι) :
    E (if p = q then ((algebraMap ℝ A (1 / 2 : ℝ)) : A) else 0) = 0 := by
  split <;> simp

include hDτ in
theorem D_scaled (x : A) : D (τ * x) = x + τ * D x := by
  rw [Derivation.leibniz, hDτ]
  simp only [smul_eq_mul]
  ring

/-- The curvature of space-time on three directions of space is that of the metric. -/
theorem curv_space (i j k l : ι) :
    curv (C.spaceTimeD D τ) (C.spaceTimeΓ τ) (some i) (some j) (some k) (some l) =
      C.R i j k l := by
  simp [curv, R, Fintype.sum_option, spaceTimeD, spaceTimeΓ]

/-- No component of the curvature of space-time points into the direction of time. -/
theorem curv_none (i j k : Option ι) :
    curv (C.spaceTimeD D τ) (C.spaceTimeΓ τ) i j k none = 0 := by
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;>
    simp [curv, Fintype.sum_option, spaceTimeD, spaceTimeΓ]

include hτ in
/-- The curvature of a plane of space on the vector of time. -/
theorem curv_space_time (i j l : ι) :
    curv (C.spaceTimeD D τ) (C.spaceTimeΓ τ) (some i) (some j) none (some l) =
      ∑ a, C.G a l * C.harnackP τ a i j := by
  have hs : ∑ m, C.Γ i j m * C.ricUp m l = ∑ m, C.Γ j i m * C.ricUp m l :=
    sum_congr rfl fun m _ => by rw [C.Γ_symm]
  have hR : ∑ a, C.G a l * C.harnackP τ a i j =
      τ * (∑ a, C.G a l * C.ricDeriv j i a) - τ * ∑ a, C.G a l * C.ricDeriv i j a := by
    simp only [harnackP, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by
      rw [C.ricDeriv_symm j a i, C.ricDeriv_symm i a j]
      ring
  rw [hR, ← deriv_ricUp, ← deriv_ricUp, hs]
  simp only [curv, Fintype.sum_option, spaceTimeD, spaceTimeΓ, map_sub, d_scaled hτ, map_neg,
    d_half, mul_zero, sub_zero, zero_add, mul_sub, sum_sub_distrib, mul_ite,
    sum_ite_eq, mem_univ, if_true, mul_neg, sum_neg_distrib, mul_left_comm _ τ, ← mul_sum]
  rw [C.Γ_symm j i l]
  ring

include hτ h in
/-- The curvature of a plane through the vector of time on a vector of space. -/
theorem curv_time_space (i k l : ι) :
    curv (C.spaceTimeD D τ) (C.spaceTimeΓ τ) none (some i) (some k) (some l) =
      ∑ a, C.G a l * C.harnackP τ i k a := by
  have hf : D (C.Γ i k l) =
      -∑ a, C.G a l * (C.ricDeriv i k a + C.ricDeriv k i a - C.ricDeriv a i k) := by
    rw [← C.sum_G_mul_lower (fun m => D (C.Γ i k m)) l, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [h.derivation_Γ, flowTensor, ← mul_neg]
    simp only [triple, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, C.nabla_ricTensor_eq,
      ricDeriv]
  have hR : ∑ a, C.G a l * C.harnackP τ i k a =
      τ * (∑ a, C.G a l * (C.ricDeriv a i k - C.ricDeriv k i a)) := by
    simp only [harnackP, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have hd := C.deriv_ricUp i k l
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hf hR
  simp only [curv, Fintype.sum_option, spaceTimeD, spaceTimeΓ, map_sub, d_scaled hτ, map_neg,
    Derivation.smul_apply, smul_eq_mul, d_half, mul_zero, zero_mul, sub_zero, zero_add,
    mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, sum_ite_eq, sum_ite_eq', mem_univ,
    if_true, mul_neg, neg_mul, sum_neg_distrib, mul_left_comm _ τ, ← mul_sum, mul_assoc]
  simp only [mul_comm (C.ricUp _ _) (C.Γ _ _ _)]
  rw [hR]
  linear_combination τ * hf + τ * hd

include hτ hDτ h in
/-- The curvature of a plane through the vector of time on that vector. -/
theorem curv_time (i l : ι) :
    curv (C.spaceTimeD D τ) (C.spaceTimeΓ τ) none (some i) none (some l) =
      -∑ a, C.G a l * C.harnackM D τ i a := by
  let Q : A := ∑ m, C.ricUp i m * C.ricUp m l
  have hD : D (C.ricUp i l) = 2 * Q + ∑ a, C.G a l * D (C.ric i a) := by
    rw [ricUp, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, sum_add_distrib, derivation_G_flow h]
    rw [add_comm]
    congr 1
    simp only [Q, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    show _ = 2 * ((∑ a, C.G a p * C.ric i a) * _)
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have hu : ∀ m, ∑ a, C.G a l * C.ric m a = C.ricUp m l := fun m => rfl
  have hQ : ∑ a, C.G a l * ∑ m, C.ricUp i m * C.ric m a = Q := by
    simp only [Q, ← hu, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => by ring
  have hH : C.d i (C.gradScalar l) + ∑ m, C.Γ i m l * C.gradScalar m =
      ∑ a, C.G a l * (C.d i (C.d a C.scalar) - ∑ m, C.Γ i a m * C.d m C.scalar) := by
    have e1 : C.d i (C.gradScalar l) = ∑ a, C.G a l * C.d i (C.d a C.scalar) -
        (∑ a, (∑ m, C.Γ i m a * C.G m l) * C.d a C.scalar) -
        ∑ a, (∑ m, C.Γ i m l * C.G a m) * C.d a C.scalar := by
      rw [gradScalar, map_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      have hp := C.parallel_G i a l
      rw [sum_add_distrib] at hp
      simp only [Derivation.leibniz, smul_eq_mul]
      linear_combination (C.d a C.scalar) * hp
    have e2 : ∑ m, C.Γ i m l * C.gradScalar m =
        ∑ a, (∑ m, C.Γ i m l * C.G a m) * C.d a C.scalar := by
      simp only [gradScalar, mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    have e3 : ∑ a, C.G a l * ∑ m, C.Γ i a m * C.d m C.scalar =
        ∑ a, (∑ m, C.Γ i m a * C.G m l) * C.d a C.scalar := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun m _ => by ring
    rw [e1, e2]
    simp only [mul_sub, sum_sub_distrib, e3]
    ring
  have hM : ∑ a, C.G a l * C.harnackM D τ i a =
      τ ^ 2 * (∑ a, C.G a l * D (C.ric i a) + Q -
        (algebraMap ℝ A (1 / 2 : ℝ)) * (C.d i (C.gradScalar l) + ∑ m, C.Γ i m l * C.gradScalar m)) +
      (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.ricUp i l := by
    rw [hH, ← hQ, ← hu i]
    simp only [harnackM, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by
      simp only [← mul_sum]
      ring
  have hh : C.d i (τ * -((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.gradScalar l)) =
      -(τ * ((algebraMap ℝ A (1 / 2 : ℝ)) * (τ * C.d i (C.gradScalar l)))) := by
    rw [d_scaled hτ, map_neg, mul_assoc, Derivation.leibniz, Derivation.map_algebraMap,
      d_scaled hτ]
    simp
  rw [hM]
  simp only [curv, Fintype.sum_option, spaceTimeD, spaceTimeΓ, hh]
  simp only [map_sub, map_neg, Derivation.smul_apply, smul_eq_mul, D_scaled hDτ, d_half, mul_zero,
    zero_mul, sub_zero, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul, sum_ite_eq,
    sum_ite_eq', mem_univ, if_true, mul_neg, neg_mul, sum_neg_distrib]
  have hQ' : ∑ m, τ * C.ricUp m l * (τ * C.ricUp i m) = τ ^ 2 * Q := by
    simp only [Q, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  have hG' : ∑ m, C.Γ i m l * (τ * ((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.gradScalar m)) =
      τ ^ 2 * (algebraMap ℝ A (1 / 2 : ℝ)) * ∑ m, C.Γ i m l * C.gradScalar m := by
    rw [mul_sum]
    exact sum_congr rfl fun m _ => by ring
  rw [hQ', hG', hD]
  split_ifs <;> linear_combination (τ * C.ricUp i l) * two_halves (A := A)

/-- The symbols of space-time at the vector of time, in the gauge of the time derivative. -/
theorem spaceTimeΓ_none (b m : Option ι) :
    C.spaceTimeΓ τ none b m = τ * C.timeGauge τ b m - if b = m then (algebraMap ℝ A (1 / 2 : ℝ)) else 0 := by
  rcases b with _ | i <;> rcases m with _ | l <;> simp [spaceTimeΓ, timeGauge]

include hσ in
theorem sum_scaled_spaceG (i j k : Option ι) (l : ι) :
    ∑ a, (τ * C.spaceG a (some l)) * (σ * C.harnackTensor D τ i j k a) =
      ∑ a, C.G a l * C.harnackTensor D τ i j k (some a) := by
  simp only [cancel_scaling hσ, Fintype.sum_option, spaceG, zero_mul, zero_add]

theorem spaceG_symm (a b : Option ι) : C.spaceG a b = C.spaceG b a := by
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [spaceG]
  exact C.G_symm a b

/-- The space-time connection of a Ricci flow with an invertible time. -/
noncomputable def spaceTime (h : C.IsFlow D) (hτ : ∀ i, C.d i τ = 0) (hDτ : D τ = 1)
    (hσ : τ * σ = 1)
    (hscal : D C.scalar = C.lapFun C.scalar + 2 * ∑ a, ∑ b, C.ricUp a b * C.ricUp b a) :
    SpaceTime (Option ι) A where
  d := C.spaceTimeD D τ
  Γ := C.spaceTimeΓ τ
  H := fun a b => τ * C.spaceG a b
  T := fun a b c d => σ * C.harnackTensor D τ a b c d
  o := none
  d_comm := by
    rintro (_ | i) (_ | j) f <;>
      simp only [spaceTimeD, Derivation.smul_apply, smul_eq_mul, d_scaled hτ, h.comm]
    exact C.d_comm i j f
  Γ_symm := by
    rintro (_ | i) (_ | j) (_ | l) <;> simp only [spaceTimeΓ]
    exact C.Γ_symm i j l
  H_symm a b := by rw [C.spaceG_symm]
  parallel_H := by
    rintro (_ | i) (_ | a) (_ | b) <;>
      simp only [Fintype.sum_option, spaceTimeD, spaceTimeΓ, spaceG, mul_zero, zero_mul, map_zero,
        add_zero, sum_const_zero, zero_add]
    · simp only [Derivation.smul_apply, smul_eq_mul, D_scaled hDτ, derivation_G_flow h]
      simp only [sum_add_distrib, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq',
        mem_univ, if_true, mul_neg, neg_mul, sum_neg_distrib]
      have e1 : ∑ l, τ * C.ricUp l a * (τ * C.G l b) = τ ^ 2 * ∑ p, C.G a p * C.ricUp p b := by
        simp only [ricUp, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun l _ => by
          rw [C.ric_symm l p, C.G_symm p a]
          ring
      have e2 : ∑ l, τ * C.ricUp l b * (τ * C.G a l) = τ ^ 2 * ∑ p, C.G a p * C.ricUp p b := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by ring
      rw [e1, e2]
      linear_combination -(τ * C.G a b) * two_halves (A := A)
    · rw [d_scaled hτ]
      have hp := C.parallel_G i a b
      simp only [sum_add_distrib] at hp ⊢
      simp only [mul_left_comm _ τ, ← mul_sum]
      linear_combination τ * hp
  curv_eq := by
    intro i j k l
    rcases l with _ | l
    · rw [curv_none, eq_comm]
      exact sum_eq_zero fun a _ => by rcases a with _ | a <;> simp [spaceG]
    rw [sum_scaled_spaceG hσ]
    rcases i with _ | i <;> rcases j with _ | j
    · have h2 : ∀ x : A, x = -x → x = 0 := fun x hx => by
        linear_combination ((algebraMap ℝ A (1 / 2 : ℝ)) : A) * hx - x * two_halves (A := A)
      rw [h2 _ (curv_antisymm _ _ _ _)]
      rcases k with _ | k <;> simp [harnackTensor]
    · rcases k with _ | k <;> simp only [harnackTensor]
      · rw [curv_time hτ hDτ h, ← sum_neg_distrib]
        exact sum_congr rfl fun a _ => by rw [mul_neg]
      · exact curv_time_space hτ h j k l
    · rcases k with _ | k <;> simp only [harnackTensor, mul_neg, sum_neg_distrib]
      · rw [curv_antisymm, curv_time hτ hDτ h, neg_neg]
      · rw [curv_antisymm, curv_time_space hτ h]
    · rcases k with _ | k <;> simp only [harnackTensor]
      · exact curv_space_time hτ i j l
      · rw [curv_space, C.R_eq_sum]
  antisymm i j k l := by rw [harnackTensor_antisymm, mul_neg]
  antisymm_right i j k l := by rw [harnackTensor_antisymm_right, mul_neg]
  pair i j k l := by rw [harnackTensor_pair]
  bianchi i j k l := by linear_combination σ * C.harnackTensor_bianchi (D := D) (τ := τ) i j k l
  Γ_time := by
    intro a m
    simp only [Fintype.sum_option, ricContr_spaceTime hσ]
    rcases m with _ | l
    · rcases a with _ | i <;> simp [spaceTimeΓ, spaceG]
    · rcases a with _ | i <;> simp only [spaceTimeΓ, spaceG, mul_zero, zero_mul, zero_add,
        sum_G_harnack_space, sum_G_harnack_mixed, sum_G_harnack_mixed', Option.some.injEq,
        reduceCtorEq, if_false, sub_zero, ricUp, gradScalar, mul_sum, mul_neg, ← sum_neg_distrib]
      · simp only [sum_const_zero, zero_add, ← sum_neg_distrib]
        exact sum_congr rfl fun p _ => by ring
      · exact congrArg₂ (· - ·) (sum_congr rfl fun p _ => by ring) rfl
  eq_zero := by
    intro f hf a ha
    rcases a with _ | a
    · exact absurd rfl ha
    have h0 : ∀ l, ∑ b, C.G b l * f (some b) = 0 := fun l => by
      have := hf (some l)
      simp only [Fintype.sum_option, spaceG, zero_mul, zero_add, mul_assoc,
        ← mul_sum] at this
      linear_combination σ * this - (∑ b, C.G b l * f (some b)) * hσ
    calc f (some a) = ∑ b, (if b = a then (1 : A) else 0) * f (some b) := by simp
      _ = ∑ l, C.g l a * ∑ b, C.G b l * f (some b) := by
        simp only [← C.G_mul_g, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun b _ => by ring
      _ = 0 := by simp [h0]
  closed := by
    intro i j
    simp only [Fintype.sum_option, ricContr_spaceTime hσ]
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    on_goal 2 => symm
    rotate_left 2
    · simp only [spaceTimeD, spaceTimeΓ, sum_G_harnack_space, sum_G_harnack_mixed,
        zero_mul, zero_add, sub_mul, sum_sub_distrib, ite_mul, sum_ite_eq,
        mem_univ, if_true]
      simp only [mul_assoc, Derivation.leibniz (C.d _) ((algebraMap ℝ A (1 / 2 : ℝ)) : A), Derivation.map_algebraMap,
        smul_eq_mul, mul_zero, add_zero, d_scaled hτ, C.d_comm i j, C.ric_symm i j]
      have e : ∑ p, τ * (-C.ricUp i p * C.ric j p) = ∑ p, τ * (-C.ricUp j p * C.ric i p) := by
        simp only [ricUp, neg_mul, sum_mul, mul_sum, mul_neg, sum_neg_distrib]
        rw [sum_comm]
        exact congrArg Neg.neg (sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
          rw [C.G_symm p q]
          ring)
      rw [e]
    all_goals
      simp only [spaceTimeD, spaceTimeΓ, sum_G_harnack_space, sum_G_harnack_mixed,
        sum_G_harnack_mixed', sum_G_harnack_time h hscal, zero_mul, zero_add, sub_mul,
        sum_sub_distrib, ite_mul, sum_ite_eq, mem_univ, if_true, Derivation.smul_apply,
        smul_eq_mul, map_add]
      have e : ∀ j, ∑ p, τ * -((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.gradScalar p) * C.ric j p =
          ∑ p, τ * -C.ricUp j p * ((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d p C.scalar) := by
        intro j
        simp only [gradScalar, ricUp, sum_mul, mul_sum, mul_neg, neg_mul, sum_neg_distrib]
        rw [sum_comm]
        exact congrArg Neg.neg (sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
          rw [C.G_symm p q]
          ring)
      have e1 : ∀ j, D ((algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar) = (algebraMap ℝ A (1 / 2 : ℝ)) * (C.d j C.scalar + τ * C.d j (D C.scalar)) :=
        fun j => by
          rw [mul_assoc, Derivation.leibniz, Derivation.map_algebraMap, D_scaled hDτ, h.comm]
          simp
      have e2 : ∀ j x, C.d j ((algebraMap ℝ A (1 / 2 : ℝ)) * τ ^ 2 * x) = (algebraMap ℝ A (1 / 2 : ℝ)) * τ ^ 2 * C.d j x := fun j x => by
        rw [mul_assoc, Derivation.leibniz, Derivation.map_algebraMap, sq, mul_assoc, d_scaled hτ,
          d_scaled hτ]
        simp only [smul_eq_mul]
        ring
      have e3 : ∀ j x, C.d j ((algebraMap ℝ A (1 / 2 : ℝ)) * τ * x) = (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j x := fun j x => by
        rw [mul_assoc, Derivation.leibniz, Derivation.map_algebraMap, d_scaled hτ]
        simp only [smul_eq_mul]
        ring
      rw [e, e1, e2, e3]
      ring

/-- The covariant derivative in time of the Harnack tensor. -/
noncomputable def timeHarnack (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ : A)
    (b c p q : Option ι) : A :=
  D (C.harnackTensor D τ b c p q)
    - ∑ m, C.timeGauge τ b m * C.harnackTensor D τ m c p q
    - ∑ m, C.timeGauge τ c m * C.harnackTensor D τ b m p q
    - ∑ m, C.timeGauge τ p m * C.harnackTensor D τ b c m q
    - ∑ m, C.timeGauge τ q m * C.harnackTensor D τ b c p m

/-- The Laplacian in space of the Harnack tensor, in the connection of space-time. -/
noncomputable def lapHarnack (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ : A)
    (b c p q : Option ι) : A :=
  ∑ a, ∑ a', C.G a a' * cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ)
    (cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ) (quadTensor (C.harnackTensor D τ)))
    (cons (some a) (cons (some a') (quad b c p q)))

/-- Derivatives in space commute with a factor that is constant in space. -/
theorem cov_cov_scaled {μ : A} (hμ : ∀ i, C.d i μ = 0) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : (κ → Option ι) → A) (a b : ι) (I : κ → Option ι) :
    cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ)
        (cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ) fun J => μ * T J)
        (cons (some a) (cons (some b) I)) =
      μ * cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ) (cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ) T)
        (cons (some a) (cons (some b) I)) := by
  have h1 : ∀ (m : ι) J, cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ) (fun J => μ * T J)
      (cons (some m) J) = μ * cov (C.spaceTimeD D τ) (C.spaceTimeΓ τ) T (cons (some m) J) := by
    intro m J
    simp only [cov_cons, spaceTimeD, Derivation.leibniz, hμ, smul_eq_mul, mul_zero, add_zero,
      mul_left_comm _ μ, ← mul_sum, mul_sub]
  rw [cov_cons (cov _ _ _), cov_cons (cov _ _ T)]
  simp only [Fintype.sum_option (α := κ), cons_none, cons_some, update_cons_none, update_cons_some]
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [h1, spaceTimeΓ, spaceTimeD, zero_mul, zero_add, Derivation.leibniz, hμ, smul_eq_mul,
    mul_zero, add_zero, mul_left_comm _ μ, ← mul_sum, mul_sub, mul_add]

include hτ hDτ hσ h hscal in
/-- **The evolution of Hamilton's Harnack expressions**: they solve the equation of the curvature
tensor on space-time. -/
theorem timeHarnack_eq (b c p q : Option ι) :
    C.timeHarnack D τ b c p q = C.lapHarnack D τ b c p q +
      reaction C.spaceG (C.harnackTensor D τ) (C.harnackTensor D τ) b c p q := by
  let P := C.spaceTime h hτ hDτ hσ hscal
  have hdσ : ∀ i, C.d i σ = 0 := fun i => by
    have e := congrArg (C.d i) hσ
    rw [d_scaled hτ, Derivation.map_one_eq_zero] at e
    linear_combination σ * e - C.d i σ * hσ
  have hDσ : σ + τ * D σ = 0 := by
    have e := congrArg D hσ
    rwa [D_scaled hDτ, Derivation.map_one_eq_zero] at e
  have e0 := P.nablaT_time b c p q
  have e1 : P.lapT b c p q = C.lapHarnack D τ b c p q := by
    show ∑ a, ∑ a', (τ * C.spaceG a a') * _ = _
    simp only [Fintype.sum_option, spaceG, mul_zero, zero_mul, sum_const_zero, zero_add, lapHarnack]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    rw [← cancel_scaling hσ (C.G a a') _, ← cov_cov_scaled hdσ]
    rfl
  have e2 : reaction P.H P.T P.T b c p q =
      reaction C.spaceG (C.harnackTensor D τ) (C.harnackTensor D τ) b c p q := by
    show reaction (fun a b => τ * C.spaceG a b) (fun a b c d => σ * C.harnackTensor D τ a b c d)
      (fun a b c d => σ * C.harnackTensor D τ a b c d) b c p q = _
    have key : ∀ x y z w : A, τ * x * (τ * y * (σ * z * (σ * w))) = x * (y * (z * w)) :=
      fun x y z w => by linear_combination (x * (y * (z * w))) * (τ * σ + 1) * hσ
    simp only [reaction, reactionSq, reactionSharp, reactionCross, mul_sum, key]
  have e3 : P.nablaT P.o b c p q = C.timeHarnack D τ b c p q + σ * C.harnackTensor D τ b c p q := by
    rw [P.nablaT_eq]
    show (C.spaceTimeD D τ none) (σ * _) - ∑ m, C.spaceTimeΓ τ none b m * (σ * _) -
      ∑ m, C.spaceTimeΓ τ none c m * (σ * _) - ∑ m, C.spaceTimeΓ τ none p m * (σ * _) -
      ∑ m, C.spaceTimeΓ τ none q m * (σ * _) = _
    have key : ∀ x y : A, τ * x * (σ * y) = x * y := fun x y => cancel_scaling hσ x y
    simp only [spaceTimeΓ_none, sub_mul, key, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, if_true, spaceTimeD, Derivation.smul_apply, Derivation.leibniz, smul_eq_mul,
      timeHarnack]
    linear_combination (D (C.harnackTensor D τ b c p q)) * hσ +
      C.harnackTensor D τ b c p q * hDσ +
      (2 * σ * C.harnackTensor D τ b c p q) * two_halves (A := A)
  rw [e3, e1, e2] at e0
  have e4 : P.T b c p q = σ * C.harnackTensor D τ b c p q := rfl
  rw [e4] at e0
  linear_combination e0

end LeviCivita

end TensorCalc
