/-
The evolution of the comparison operator on space-time.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.Construction
import Canon.Lemmas.Riemannian.Surgery.Harnack.Reaction

/-!
# The comparison operator of the Harnack inequality

On space-time the metric of space and the square of the time make a form `k`, and `wedge k k` is a
positive operator with which the Harnack tensor is compared.

* `TensorCalc.derivQuad`, `TensorCalc.derivPair`: the derivation of four-tensors and of
  two-tensors by a derivation and a matrix, with the Leibniz rules `derivQuad_wedge` and
  `derivation_quadPair`.
* `TensorCalc.LeviCivita.spaceTimeMetric`: the form `k`.
* `TensorCalc.LeviCivita.heat_wedge`: `(D_t - Δ) (k ∧ k)`.
-/

namespace TensorCalc

open Finset Function

section Derivations

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℝ A] (E : Derivation ℝ A A)
  (θ : κ → κ → A)

/-- The derivative of a two-tensor by a derivation, corrected by a matrix in each slot. -/
def derivPair (k : κ → κ → A) (b c : κ) : A :=
  E (k b c) - ∑ m, θ b m * k m c - ∑ m, θ c m * k b m

/-- The derivative of a four-tensor by a derivation, corrected by a matrix in each slot. -/
def derivQuad (T : κ → κ → κ → κ → A) (b c p q : κ) : A :=
  E (T b c p q) - ∑ m, θ b m * T m c p q - ∑ m, θ c m * T b m p q -
    ∑ m, θ p m * T b c m q - ∑ m, θ q m * T b c p m

/-- The derivative of a matrix with both indices up. -/
def derivMat (U : κ → κ → A) (b c : κ) : A :=
  E (U b c) + ∑ m, θ m b * U m c + ∑ m, θ m c * U b m

/-- The pairing of a four-tensor with two matrices. -/
def quadPair (T : κ → κ → κ → κ → A) (U U' : κ → κ → A) : A :=
  ∑ b, ∑ c, ∑ p, ∑ q, T b c p q * U b c * U' q p

/-- The Leibniz rule of `wedge`. -/
theorem derivQuad_wedge (k k' : κ → κ → A) (b c p q : κ) :
    derivQuad E θ (wedge k k') b c p q =
      wedge (derivPair E θ k) k' b c p q + wedge k (derivPair E θ k') b c p q := by
  simp only [derivQuad, derivPair, wedge, map_sub, Derivation.leibniz, smul_eq_mul, mul_sub,
    sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc, mul_left_comm (θ _ _)]
  ring

theorem derivQuad_add (T T' : κ → κ → κ → κ → A) (b c p q : κ) :
    derivQuad E θ (fun b c p q => T b c p q + T' b c p q) b c p q =
      derivQuad E θ T b c p q + derivQuad E θ T' b c p q := by
  simp only [derivQuad, map_add, mul_add, sum_add_distrib]
  ring

theorem derivQuad_mul (μ : A) (T : κ → κ → κ → κ → A) (b c p q : κ) :
    derivQuad E θ (fun b c p q => μ * T b c p q) b c p q =
      μ * derivQuad E θ T b c p q + E μ * T b c p q := by
  simp only [derivQuad, Derivation.leibniz, smul_eq_mul, mul_left_comm _ μ, ← mul_sum]
  ring

/-- The Leibniz rule of the pairing. -/
theorem derivation_quadPair (T : κ → κ → κ → κ → A) (U U' : κ → κ → A) :
    E (quadPair T U U') = quadPair (derivQuad E θ T) U U' + quadPair T (derivMat E θ U) U' +
      quadPair T U (derivMat E θ U') := by
  have s1 : ∀ F : κ → κ → κ → κ → κ → A, ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b c p q m =
      ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F m c p q b := fun F => by
    refine Eq.trans ?_ ((sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
      sum_comm).trans <| (sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_comm).trans <|
      (sum_congr rfl fun b _ => sum_comm).trans sum_comm).symm
    exact sum_congr rfl fun b _ => ((sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
      sum_comm).trans <| (sum_congr rfl fun c _ => sum_comm).trans sum_comm)
  have s2 : ∀ F : κ → κ → κ → κ → κ → A, ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b c p q m =
      ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b m p q c := fun F => sum_congr rfl fun b _ => by
    refine Eq.trans ?_ ((sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
      sum_comm).trans <| (sum_congr rfl fun c _ => sum_comm).trans sum_comm).symm
    exact sum_congr rfl fun c _ =>
      (sum_congr rfl fun p _ => sum_comm).trans sum_comm
  have s3 : ∀ F : κ → κ → κ → κ → κ → A, ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b c p q m =
      ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b c m q p := fun F => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => by
    refine Eq.trans ?_ ((sum_congr rfl fun p _ => sum_comm).trans sum_comm).symm
    exact sum_congr rfl fun p _ => sum_comm
  have s4 : ∀ F : κ → κ → κ → κ → κ → A, ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b c p q m =
      ∑ b, ∑ c, ∑ p, ∑ q, ∑ m, F b c p m q := fun F => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun p _ => sum_comm
  simp only [quadPair, derivQuad, derivMat, map_sum, Derivation.leibniz, smul_eq_mul, sub_mul,
    add_mul, mul_add, sum_add_distrib, sum_sub_distrib, sum_mul, mul_sum]
  rw [s1 fun b c p q m => θ b m * T m c p q * U b c * U' q p,
    s2 fun b c p q m => θ c m * T b m p q * U b c * U' q p,
    s3 fun b c p q m => θ p m * T b c m q * U b c * U' q p,
    s4 fun b c p q m => θ q m * T b c p m * U b c * U' q p]
  simp only [mul_comm, mul_left_comm]
  ring

end Derivations

section Covariant

variable {κ A : Type*} [Fintype κ] [CommRing A] [Algebra ℝ A]
  (d : κ → Derivation ℝ A A) (Γ : κ → κ → κ → A)

/-- The covariant derivative of a four-tensor. -/
theorem cov_quadTensor (T : κ → κ → κ → κ → A) (a i j k l : κ) :
    cov d Γ (quadTensor T) (cons a (quad i j k l)) = derivQuad (d a) (Γ a) T i j k l := by
  rw [cov_cons, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_bool]
  simp only [(SpaceTime.update_quad i j k l _).1, (SpaceTime.update_quad i j k l _).2.1,
    (SpaceTime.update_quad i j k l _).2.2.1, (SpaceTime.update_quad i j k l _).2.2.2,
    quadTensor_quad]
  simp only [quad, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, Fin.isValue, if_true,
    one_ne_zero, if_false, derivQuad]
  ring

/-- The second covariant derivative of a four-tensor. -/
theorem cov_cov_quadTensor (T : κ → κ → κ → κ → A) (a b i j k l : κ) :
    cov d Γ (cov d Γ (quadTensor T)) (cons a (cons b (quad i j k l))) =
      derivQuad (d a) (Γ a) (fun i j k l => derivQuad (d b) (Γ b) T i j k l) i j k l -
        ∑ m, Γ a b m * derivQuad (d m) (Γ m) T i j k l := by
  rw [cov_cons, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_bool]
  simp only [update_cons_none, update_cons_some, cons_none, cons_some,
    (SpaceTime.update_quad i j k l _).1, (SpaceTime.update_quad i j k l _).2.1,
    (SpaceTime.update_quad i j k l _).2.2.1, (SpaceTime.update_quad i j k l _).2.2.2,
    cov_quadTensor]
  simp only [quad, Sum.elim_inl, Sum.elim_inr, cond_true, cond_false, Fin.isValue, if_true,
    one_ne_zero, if_false, derivQuad]
  ring

end Covariant

namespace LeviCivita

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℝ A]
  (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ : A)

/-- The metric of space and the square of the time, as a form on space-time. -/
def spaceTimeMetric : Option ι → Option ι → A
  | some i, some j => C.g i j
  | none, none => 1
  | _, _ => 0

/-- The derivative of the vector of time in a direction of space, lowered and with its sign
changed. -/
noncomputable def timeShear (a j : ι) : A := τ * C.ric a j + (algebraMap ℝ A (1 / 2 : ℝ)) * C.g a j

/-- The symmetrisation of a covector of space with the vector of time. -/
def symTime (ν : ι → A) : Option ι → Option ι → A
  | none, some j => ν j
  | some j, none => ν j
  | _, _ => 0

/-- The form that is one on the vector of time and zero on space. -/
def timeForm : Option ι → Option ι → A
  | none, none => 1
  | _, _ => 0

/-- The square of the norm of `timeShear`. -/
noncomputable def shearSq : A :=
  ∑ a, ∑ a', C.G a a' * ∑ p, ∑ l, C.G p l * (C.timeShear τ a p * C.timeShear τ a' l)

variable {C D τ}

theorem sum_ricUp_g (i j : ι) : ∑ l, C.ricUp i l * C.g l j = C.ric i j := by
  simp only [ricUp, sum_mul]
  rw [sum_comm]
  calc _ = ∑ a, C.ric i a * ∑ l, C.G a l * C.g l j := by
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun l _ => by ring
    _ = C.ric i j := by simp [C.G_mul_g]

theorem derivPair_spaceTimeMetric (a : ι) (b c : Option ι) :
    derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a)) C.spaceTimeMetric b c =
      symTime (C.timeShear τ a) b c := by
  rcases b with _ | i <;> rcases c with _ | j <;>
    simp only [derivPair, spaceTimeMetric, symTime, spaceTimeD, spaceTimeΓ, Fintype.sum_option,
      mul_zero, zero_mul, mul_one, sum_const_zero, zero_add, add_zero, sub_zero,
      Derivation.map_one_eq_zero, map_zero, sub_mul, neg_mul, mul_neg, sum_sub_distrib,
      sum_neg_distrib, ite_mul, sum_ite_eq, mem_univ, if_true, mul_assoc, ← mul_sum]
  · rw [sum_ricUp_g, timeShear]
    ring
  · rw [sum_congr rfl fun l _ => congrArg (C.ricUp a l * ·) (C.g_symm i l), sum_ricUp_g,
      timeShear, C.g_symm i a]
    ring
  · rw [C.compat, sum_add_distrib]
    ring

variable (hτ : ∀ i, C.d i τ = 0) (h : C.IsFlow D)

include h in
theorem derivPair_timeGauge (b c : Option ι) :
    derivPair D (C.timeGauge τ) C.spaceTimeMetric b c =
      symTime (fun j => (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar) b c := by
  have e : ∀ j, ∑ l, C.gradScalar l * C.g l j = C.d j C.scalar := fun j => by
    simp only [gradScalar, sum_mul]
    rw [sum_comm]
    calc _ = ∑ a, C.d a C.scalar * ∑ l, C.G a l * C.g l j := by
          simp only [mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun l _ => by ring
      _ = C.d j C.scalar := by simp [C.G_mul_g]
  rcases b with _ | i <;> rcases c with _ | j <;>
    simp only [derivPair, spaceTimeMetric, symTime, timeGauge, Fintype.sum_option,
      mul_zero, zero_mul, sum_const_zero, zero_add, add_zero, sub_zero,
      Derivation.map_one_eq_zero, map_zero, neg_mul, sum_neg_distrib, mul_assoc, ← mul_sum]
  · rw [e]
    ring
  · rw [sum_congr rfl fun l _ => congrArg (C.gradScalar l * ·) (C.g_symm i l), e]
    ring
  · rw [h.metric, sum_congr rfl fun l _ => congrArg (C.ricUp j l * ·) (C.g_symm i l),
      sum_ricUp_g, sum_ricUp_g, C.ric_symm j i]
    ring

/-- The trace of the second covariant derivative of a two-tensor in space. -/
noncomputable def lapPair (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ : A)
    (k : Option ι → Option ι → A) (b c : Option ι) : A :=
  ∑ a, ∑ a', C.G a a' * (derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a))
    (derivPair (C.spaceTimeD D τ (some a')) (C.spaceTimeΓ τ (some a')) k) b c -
    ∑ m, C.spaceTimeΓ τ (some a) (some a') m *
      derivPair (C.spaceTimeD D τ m) (C.spaceTimeΓ τ m) k b c)

include hτ in
theorem lapPair_spaceTimeMetric (b c : Option ι) :
    C.lapPair D τ C.spaceTimeMetric b c =
      symTime (fun j => (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar) b c + 2 * C.shearSq τ * timeForm b c := by
  have e0 : ∀ a a' b c, derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a))
      (derivPair (C.spaceTimeD D τ (some a')) (C.spaceTimeΓ τ (some a')) C.spaceTimeMetric) b c =
      derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a))
        (symTime (C.timeShear τ a')) b c := fun a a' b c => by
    rw [show derivPair (C.spaceTimeD D τ (some a')) (C.spaceTimeΓ τ (some a')) C.spaceTimeMetric =
      symTime (C.timeShear τ a') from funext fun b => funext fun c => derivPair_spaceTimeMetric a' b c]
  have eΓ : ∀ a a' b c, ∑ m, C.spaceTimeΓ τ (some a) (some a') m *
      derivPair (C.spaceTimeD D τ m) (C.spaceTimeΓ τ m) C.spaceTimeMetric b c =
      ∑ m, C.Γ a a' m * symTime (C.timeShear τ m) b c := fun a a' b c => by
    simp only [Fintype.sum_option, spaceTimeΓ, zero_mul, zero_add, derivPair_spaceTimeMetric]
  have et : ∀ a a' j, C.d a (C.timeShear τ a' j) - ∑ l, C.Γ a j l * C.timeShear τ a' l -
      ∑ m, C.Γ a a' m * C.timeShear τ m j = τ * C.ricDeriv a a' j := fun a a' j => by
    have hg : C.d a (C.g a' j) = ∑ l, C.Γ a a' l * C.g l j + ∑ l, C.Γ a j l * C.g a' l := by
      rw [C.compat, sum_add_distrib]
    simp only [timeShear, map_add, d_scaled hτ, Derivation.leibniz, Derivation.map_algebraMap,
      smul_eq_mul, mul_zero, add_zero, mul_add, sum_add_distrib, mul_left_comm _ τ,
      mul_left_comm _ ((algebraMap ℝ A (1 / 2 : ℝ)) : A), ← mul_sum, ricDeriv]
    linear_combination (algebraMap ℝ A (1 / 2 : ℝ)) * hg
  simp only [lapPair, e0, eΓ]
  rcases b with _ | i <;> rcases c with _ | j <;>
    simp only [derivPair, symTime, timeForm, spaceTimeD, spaceTimeΓ, Fintype.sum_option, mul_zero,
      zero_mul, sum_const_zero, zero_add, add_zero, sub_zero, map_zero, mul_one]
  · simp only [shearSq, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    have e1 : ∀ l, τ * -C.ricUp a l - (if a = l then (algebraMap ℝ A (1 / 2 : ℝ)) else 0) =
        -∑ p, C.G p l * C.timeShear τ a p := fun l => by
      simp only [timeShear, mul_add, sum_add_distrib, mul_left_comm (C.G _ l), ← mul_sum, ricUp]
      rw [sum_congr rfl fun p _ => mul_comm (C.G p l) (C.g a p), C.g_mul_G]
      split <;> ring
    simp only [e1, neg_mul, sum_mul]
    simp only [sum_neg_distrib, sub_neg_eq_add, zero_add, mul_add, mul_sum, two_mul,
      sum_add_distrib]
    rw [sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      exact sum_congr rfl fun p _ => sum_congr rfl fun l _ => by ring
  · simp only [et, mul_left_comm _ τ, ← mul_sum, C.sum_G_ricDeriv_div]
    ring
  · simp only [et, mul_left_comm _ τ, ← mul_sum, C.sum_G_ricDeriv_div]
    ring

/-- The Laplacian in space of a four-tensor, in the connection of space-time. -/
noncomputable def lapQuad (C : LeviCivita ι A) (D : Derivation ℝ A A) (τ : A)
    (T : Option ι → Option ι → Option ι → Option ι → A) (b c p q : Option ι) : A :=
  ∑ a, ∑ a', C.G a a' * (derivQuad (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a))
    (fun b c p q => derivQuad (C.spaceTimeD D τ (some a')) (C.spaceTimeΓ τ (some a')) T b c p q)
      b c p q -
    ∑ m, C.spaceTimeΓ τ (some a) (some a') m *
      derivQuad (C.spaceTimeD D τ m) (C.spaceTimeΓ τ m) T b c p q)

theorem lapHarnack_eq_lapQuad (b c p q : Option ι) :
    C.lapHarnack D τ b c p q = C.lapQuad D τ (C.harnackTensor D τ) b c p q := by
  simp only [lapHarnack, lapQuad, cov_cov_quadTensor]

theorem timeHarnack_eq_derivQuad (b c p q : Option ι) :
    C.timeHarnack D τ b c p q =
      derivQuad D (C.timeGauge τ) (C.harnackTensor D τ) b c p q := rfl

theorem lapQuad_wedge (k : Option ι → Option ι → A) (b c p q : Option ι) :
    C.lapQuad D τ (wedge k k) b c p q =
      wedge (C.lapPair D τ k) k b c p q + wedge k (C.lapPair D τ k) b c p q +
        2 * ∑ a, ∑ a', C.G a a' *
          wedge (derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a)) k)
            (derivPair (C.spaceTimeD D τ (some a')) (C.spaceTimeΓ τ (some a')) k) b c p q := by
  let K : ι → Option ι → Option ι → A := fun a =>
    derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a)) k
  let K₂ : ι → ι → Option ι → Option ι → A := fun a a' =>
    derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a)) (K a')
  have hswap : ∑ a, ∑ a', C.G a a' * wedge (K a') (K a) b c p q =
      ∑ a, ∑ a', C.G a a' * wedge (K a) (K a') b c p q := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by rw [C.G_symm]
  calc C.lapQuad D τ (wedge k k) b c p q
      = ∑ a, ∑ a', (C.G a a' * (wedge (K₂ a a') k b c p q + wedge k (K₂ a a') b c p q) -
          C.G a a' * ∑ m, C.spaceTimeΓ τ (some a) (some a') m *
            (wedge (derivPair (C.spaceTimeD D τ m) (C.spaceTimeΓ τ m) k) k b c p q +
              wedge k (derivPair (C.spaceTimeD D τ m) (C.spaceTimeΓ τ m) k) b c p q) +
          (C.G a a' * wedge (K a') (K a) b c p q + C.G a a' * wedge (K a) (K a') b c p q)) := by
        simp only [lapQuad, derivQuad_add, derivQuad_wedge, K, K₂]
        exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
    _ = _ := by
        rw [two_mul]
        simp only [sum_add_distrib]
        rw [hswap]
        congr 1
        simp only [lapPair, wedge, K₂, K]
        simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
        simp only [mul_sub, sub_mul, mul_sum, sum_mul, mul_add, sum_sub_distrib, sum_add_distrib,
          mul_assoc]
        simp only [mul_comm]
        ring_nf

include hτ h in
/-- **The heat operator on the comparison operator.** -/
theorem heat_wedge (b c p q : Option ι) :
    derivQuad D (C.timeGauge τ) (wedge C.spaceTimeMetric C.spaceTimeMetric) b c p q -
        C.lapQuad D τ (wedge C.spaceTimeMetric C.spaceTimeMetric) b c p q =
      -(2 * C.shearSq τ) * (wedge timeForm C.spaceTimeMetric b c p q +
          wedge C.spaceTimeMetric timeForm b c p q) -
        2 * ∑ a, ∑ a', C.G a a' *
          wedge (symTime (C.timeShear τ a)) (symTime (C.timeShear τ a')) b c p q := by
  have e : (derivPair D (C.timeGauge τ) C.spaceTimeMetric) =
      symTime fun j => (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar :=
    funext fun b => funext fun c => derivPair_timeGauge h b c
  have e' : C.lapPair D τ C.spaceTimeMetric = fun b c =>
      symTime (fun j => (algebraMap ℝ A (1 / 2 : ℝ)) * τ * C.d j C.scalar) b c + 2 * C.shearSq τ * timeForm b c :=
    funext fun b => funext fun c => lapPair_spaceTimeMetric hτ b c
  have e'' : ∀ a, derivPair (C.spaceTimeD D τ (some a)) (C.spaceTimeΓ τ (some a))
      C.spaceTimeMetric = symTime (C.timeShear τ a) :=
    fun a => funext fun b => funext fun c => derivPair_spaceTimeMetric a b c
  rw [derivQuad_wedge, lapQuad_wedge, e, e']
  simp only [e'', wedge]
  ring

end LeviCivita

end TensorCalc
