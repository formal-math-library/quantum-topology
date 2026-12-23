import Canon.Models.QuantumSl2H.Completed
import Canon.Models.QuantumSl2H.Scalar

noncomputable section

open PowerSeries TensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace HopfAux

open Completed

attribute [local instance] Completed.psAlgebra

section Eval

variable {B : Type*} [Ring B] [Algebra ℚ B] {R : Type*} [Ring R] [Algebra ℚ R]

attribute [local instance] Completed.isAdicComplete

/-- `Σ hⁿ rₙ ↦ Σ hⁿ g(rₙ)`, the h-adic extension of a ring map `g : R → B⟦h⟧`. -/
def evR (g : R →+* B⟦X⟧) : R⟦X⟧ →+* B⟦X⟧ where
  toFun := liftFun g
  map_one' := liftFun_one g
  map_mul' := liftFun_mul g
  map_zero' := by
    have := liftFun_add g 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  map_add' := liftFun_add g

theorem evR_apply (g : R →+* B⟦X⟧) (P : R⟦X⟧) : evR g P = liftFun g P := rfl

theorem evR_C (g : R →+* B⟦X⟧) (r : R) : evR g (C r) = g r :=
  liftFun_eq g fun n => by
    rcases n with _ | n
    · exact mem_pow_zero _
    · have : part g.toAddMonoidHom (n + 1) (C r) = g r := by
        rw [part, Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [coeff_C, hk]
        · simp
      rw [this, sub_self]
      exact zero_mem _

/-- Intertwining passes to the h-adic sums. -/
theorem evR_mul_comm (g g' : R →+* B⟦X⟧) (a : B⟦X⟧) (h : ∀ r, g r * a = a * g' r)
    (P : R⟦X⟧) : evR g P * a = a * evR g' P :=
  eq_of_sub_mem fun n => by
    have hp : part g.toAddMonoidHom n P * a = a * part g'.toAddMonoidHom n P := by
      simp only [part, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      exact Finset.sum_congr rfl fun k _ => by simp [h]
    have e : evR g P * a - a * evR g' P =
        (liftFun g P - part g.toAddMonoidHom n P) * a -
          a * (liftFun g' P - part g'.toAddMonoidHom n P) := by
      rw [sub_mul, mul_sub, hp, evR_apply, evR_apply]; abel
    rw [e]
    exact sub_mem (mul_mem_left (liftFun_sub_mem g P n) a)
      (mul_mem_right a (liftFun_sub_mem g' P n))

theorem evR_map {R' : Type*} [Ring R'] [Algebra ℚ R'] (φ : R' →+* R) (g : R →+* B⟦X⟧)
    (P : R'⟦X⟧) : evR g (PowerSeries.map φ P) = evR (g.comp φ) P := by
  rw [evR_apply, evR_apply]
  refine liftFun_eq (g.comp φ) fun n => ?_
  have : part (g.comp φ).toAddMonoidHom n P = part g.toAddMonoidHom n (PowerSeries.map φ P) := by
    simp [part, coeff_map]
  rw [this]
  exact liftFun_sub_mem g (PowerSeries.map φ P) n

theorem evR_C_comp (φ : R →+* B) (P : R⟦X⟧) :
    evR ((C (R := B)).comp φ) P = PowerSeries.map φ P := by
  rw [evR_apply]
  refine liftFun_eq _ fun n => ?_
  rw [mem_pow_smul_top_iff]
  intro k hk
  have : part ((C (R := B)).comp φ).toAddMonoidHom n P =
      ∑ i ∈ Finset.range n, (X ^ i : ℚ⟦X⟧) • C (coeff i (PowerSeries.map φ P)) := by
    simp only [part, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, RingHom.comp_apply,
      coeff_map]
  rw [this, map_sub, coeff_sum_X_pow_smul_C _ hk, sub_self]

/-- `substP` is the h-adic sum of `aeval`. -/
theorem evR_aeval (y : B⟦X⟧) (P : (Polynomial ℚ)⟦X⟧) :
    evR (Polynomial.aeval y).toRingHom P = substP P y := by
  rw [evR_apply]
  refine liftFun_eq _ fun n => ?_
  induction n generalizing P with
  | zero => exact mem_pow_zero _
  | succ n ih =>
    have hs : part (Polynomial.aeval y).toRingHom.toAddMonoidHom (n + 1) P =
        Polynomial.aeval y (coeff 0 P) + (X : ℚ⟦X⟧) •
          part (Polynomial.aeval y).toRingHom.toAddMonoidHom n (divX P) := by
      rw [part, Finset.sum_range_succ', part, Finset.smul_sum]
      simp only [pow_zero, one_smul, smul_smul, ← pow_succ', divX, coeff_mk]
      abel
    rw [hs, Scalar.substP_eq, show (X : B⟦X⟧) * substP (divX P) y =
      (X : ℚ⟦X⟧) • substP (divX P) y by rw [← pow_one (X : ℚ⟦X⟧), X_pow_smul, pow_one]]
    have e : Polynomial.aeval y (coeff 0 P) + (X : ℚ⟦X⟧) • substP (divX P) y -
        (Polynomial.aeval y (coeff 0 P) + (X : ℚ⟦X⟧) •
          part (Polynomial.aeval y).toRingHom.toAddMonoidHom n (divX P)) =
        (X : ℚ⟦X⟧) • (substP (divX P) y -
          part (Polynomial.aeval y).toRingHom.toAddMonoidHom n (divX P)) := by
      rw [smul_sub]; abel
    rw [e]
    obtain ⟨z, hz⟩ := mem_pow_smul_top.1 (ih (divX P))
    rw [hz, smul_smul, ← pow_succ']
    exact pow_smul_mem le_rfl _

end Eval

section Poly

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem aeval_mul_of_semiconj {a a' e : A} (h : a * e = e * a') (p : Polynomial ℚ) :
    Polynomial.aeval a p * e = e * Polynomial.aeval a' p := by
  induction p using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => simp [add_mul, mul_add, hp, hq]
  | monomial n c _ =>
    have hn : a ^ (n + 1) * e = e * a' ^ (n + 1) :=
      (SemiconjBy.pow_right (a := e) (x := a') (y := a) h.symm (n + 1)).symm
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_assoc, hn]
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes]

theorem commute_aeval {a e : A} (h : Commute a e) (p : Polynomial ℚ) :
    Commute (Polynomial.aeval a p) e :=
  aeval_mul_of_semiconj h.eq p

/-- `R2 = ℚ[x] ⊗ ℚ[m]`, the ring of the two variables of `Φ(x, m)`. -/
abbrev R2 : Type := Polynomial ℚ ⊗[ℚ] Polynomial ℚ

/-- The first variable `x` of `R2`. -/
abbrev x2 : R2 := Polynomial.X ⊗ₜ 1

/-- The second variable `m` of `R2`. -/
abbrev m2 : R2 := 1 ⊗ₜ Polynomial.X

/-- Evaluation `R2 → A` at a commuting pair `(a, m)`. -/
def ev2 (a m : A) (h : Commute a m) : R2 →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift (Polynomial.aeval a) (Polynomial.aeval m) fun p q =>
    commute_aeval (commute_aeval h.symm q).symm p

theorem ev2_x2 (a m : A) (h : Commute a m) : ev2 a m h x2 = a := by
  simp [ev2]

theorem ev2_m2 (a m : A) (h : Commute a m) : ev2 a m h m2 = m := by
  simp [ev2]

theorem R2_algHom_ext {f g : R2 →ₐ[ℚ] A} (hx : f x2 = g x2) (hm : f m2 = g m2) : f = g :=
  Algebra.TensorProduct.ext (Polynomial.algHom_ext (by exact hx))
    (Polynomial.algHom_ext (by exact hm))

theorem ev2_mul_of_semiconj {a m a' e : A} (h : Commute a m) (h' : Commute a' m)
    (ha : a * e = e * a') (hm : m * e = e * m) (r : R2) :
    ev2 a m h r * e = e * ev2 a' m h' r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp only [ev2, Algebra.TensorProduct.lift_tmul, mul_assoc,
      aeval_mul_of_semiconj hm q]
    rw [← mul_assoc, aeval_mul_of_semiconj ha p, mul_assoc]
  | add r s hr hs => simp [add_mul, mul_add, hr, hs]

end Poly

end HopfAux

end UhSl2
