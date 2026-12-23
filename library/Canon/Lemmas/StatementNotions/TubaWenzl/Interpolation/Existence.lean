/-
Interpolation data for generic parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Instances.Vector
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericParameters
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation data for generic parameters

The functions of the point that occur as coefficients are the rational functions of one number
attached to the points, without poles there: of `r` when `q` is not a root of unity, of the loop
value when `q = ±1`. This number takes infinitely many values on the braiding data of the
orthogonal groups, or of the symplectic groups when `q = ±1` and `r = -1`, so a rational function
that vanishes there vanishes everywhere.

* `StatementNotions.rationalFunctions t`: the functions `p (t j) / s (t j)`.
* `StatementNotions.Interpolation.exists_par_none`: generic parameters are those at `none` of some
  interpolation data.
-/

namespace StatementNotions

open KazhdanWenzl TubaWenzl Polynomial

variable {J : Type}

/-- The functions `j ↦ p (t j) / s (t j)` for polynomials `p` and `s` such that `s` vanishes at no
`t j`. -/
def rationalFunctions (t : J → ℂ) : Subalgebra ℂ (J → ℂ) where
  carrier := {f | ∃ p s : ℂ[X], ∀ j, s.eval (t j) ≠ 0 ∧ f j * s.eval (t j) = p.eval (t j)}
  mul_mem' := by
    rintro f g ⟨p, s, h⟩ ⟨p', s', h'⟩
    refine ⟨p * p', s * s', fun j => ⟨?_, ?_⟩⟩
    · rw [eval_mul]
      exact mul_ne_zero (h j).1 (h' j).1
    · rw [eval_mul, eval_mul, ← (h j).2, ← (h' j).2, Pi.mul_apply]
      ring
  add_mem' := by
    rintro f g ⟨p, s, h⟩ ⟨p', s', h'⟩
    refine ⟨p * s' + p' * s, s * s', fun j => ⟨?_, ?_⟩⟩
    · rw [eval_mul]
      exact mul_ne_zero (h j).1 (h' j).1
    · rw [eval_mul, eval_add, eval_mul, eval_mul, ← (h j).2, ← (h' j).2, Pi.add_apply]
      ring
  algebraMap_mem' c := ⟨C c, 1, fun j => by simp⟩

namespace rationalFunctions

variable {t : J → ℂ}

/-- The number attached to the points is a rational function of itself. -/
theorem self_mem : t ∈ rationalFunctions t :=
  ⟨X, 1, fun j => by simp⟩

/-- The inverse of a rational function without zeros at the points is a rational function. -/
theorem inv_mem {f : J → ℂ} (hf : f ∈ rationalFunctions t) (h0 : ∀ j, f j ≠ 0) :
    (fun j => (f j)⁻¹) ∈ rationalFunctions t := by
  obtain ⟨p, s, h⟩ := hf
  refine ⟨s, p, fun j => ⟨?_, ?_⟩⟩
  · rw [← (h j).2]
    exact mul_ne_zero (h0 j) (h j).1
  · rw [← (h j).2, inv_mul_cancel_left₀ (h0 j)]

/-- A rational function that vanishes at infinitely many places vanishes. -/
theorem eq_zero {f : J → ℂ} (hf : f ∈ rationalFunctions t) {I : Type} [Infinite I] (i : I → J)
    (hi : Function.Injective (t ∘ i)) (h0 : ∀ a, f (i a) = 0) (j : J) : f j = 0 := by
  obtain ⟨p, s, h⟩ := hf
  have hp : p = 0 := by
    refine eq_zero_of_infinite_isRoot p ((Set.infinite_range_of_injective hi).mono ?_)
    rintro _ ⟨a, rfl⟩
    exact ((h (i a)).2.symm.trans (by rw [h0, zero_mul]) : p.eval (t (i a)) = 0)
  exact (mul_eq_zero.1 ((h j).2.trans (by rw [hp, eval_zero]))).resolve_right (h j).1

end rationalFunctions

namespace Interpolation

/-- Parameters and a sequence of braiding data with the same `q - q⁻¹` are interpolation data, if
`r` and the loop value are rational functions of a number that is different for different data. -/
theorem exists_of_rational (P : Param ℂ) (par : ℕ → Param ℂ) (n : ℕ → ℕ)
    (datum : ∀ i, BraidDatum (par i) (Fin (n i))) (heta : ∀ i, (par i).eta = P.eta)
    (t : Option ℕ → ℂ) (ht : Function.Injective fun i => t (some i))
    (hr : (fun j : Option ℕ => ((j.elim P par).r : ℂ)) ∈ rationalFunctions t)
    (hd : (fun j : Option ℕ => (j.elim P par).d) ∈ rationalFunctions t) :
    ∃ D : Interpolation, D.par none = P :=
  ⟨{  I := ℕ
      par := fun j => j.elim P par
      ι := fun i => Fin (n i)
      fintype := fun _ => inferInstance
      decidableEq := fun _ => inferInstance
      datum := datum
      functions := rationalFunctions t
      r_mem := hr
      r_inv_mem := rationalFunctions.inv_mem hr fun j => (j.elim P par).r.ne_zero
      d_mem := hd
      eta_mem := by
        convert (rationalFunctions t).algebraMap_mem P.eta using 1
        funext j
        cases j with
        | none => rfl
        | some i => exact heta i
      eq_zero := fun f hf h => rationalFunctions.eq_zero hf some ht h none }, rfl⟩

/-- **Generic parameters are limits of parameters with braiding data**: they are the parameters at
`none` of some interpolation data. -/
theorem exists_par_none {P : Param ℂ} (h : IsGeneric P) :
    ∃ D : Interpolation, D.par none = P := by
  by_cases hη : P.eta = 0
  · have hr : P.r = 1 ∨ P.r = -1 := by
      have e := P.skein
      rw [← Param.eta, hη, zero_mul, sub_eq_zero] at e
      have e' : (P.r : ℂ) * P.r = 1 := by
        nth_rw 2 [e]
        exact mul_inv_cancel₀ P.r.ne_zero
      exact (mul_self_eq_one_iff.1 e').imp (fun e => Units.ext e) fun e =>
        Units.ext (by rw [e, Units.val_neg, Units.val_one])
    rcases hr with hr | hr
    · have h0 : ∀ i, 1 + qInt (1 : ℂˣ) (i + 3 - 1) ≠ 0 := fun i =>
        one_add_qInt_ne_zero (by omega) (Or.inl rfl)
      refine exists_of_rational P (fun i => .orth (i + 3) 1 (h0 i)) _
        (fun i => .orth (by omega) 1 (h0 i)) (fun i => ?_)
        (fun j => (j.elim P fun i => Param.orth (i + 3) 1 (h0 i)).d) ?_ ?_
        rationalFunctions.self_mem
      · rw [hη]
        simp [Param.eta, Param.orth]
      · intro i j hij
        simpa [Param.orth, qInt_one_unit] using hij
      · convert (rationalFunctions _).one_mem using 1
        funext j
        cases j <;> simp [Param.orth, hr]
    · have h0 : ∀ i, 1 - qInt (1 : ℂˣ) (2 * (i + 1) + 1) ≠ 0 := fun i =>
        one_sub_qInt_ne_zero (by omega) (Or.inl rfl)
      refine exists_of_rational P (fun i => .symp (i + 1) 1 (h0 i)) _
        (fun i => .symp (i + 1) 1 (h0 i)) (fun i => ?_)
        (fun j => (j.elim P fun i => Param.symp (i + 1) 1 (h0 i)).d) ?_ ?_
        rationalFunctions.self_mem
      · rw [hη]
        simp [Param.eta, Param.symp]
      · intro i j hij
        simpa [Param.symp, qInt_one_unit] using hij
      · convert (rationalFunctions _).neg_mem (rationalFunctions _).one_mem using 1
        funext j
        cases j <;> simp [Param.symp, hr]
  · have hq := ((isGeneric_iff_of_eta_ne_zero hη).1 h).1
    have h0 : ∀ i, 1 + qInt P.q (i + 3 - 1) ≠ 0 := fun i =>
      one_add_qInt_ne_zero (by omega) (Or.inr (Or.inr hq))
    have hr := rationalFunctions.self_mem
      (t := fun j : Option ℕ => ((j.elim P fun i => Param.orth (i + 3) P.q (h0 i)).r : ℂ))
    refine exists_of_rational P (fun i => .orth (i + 3) P.q (h0 i)) _
      (fun i => .orth (by omega) P.q (h0 i)) (fun _ => rfl) _ ?_ hr ?_
    · intro i j hij
      have e := injective_pow_iff_not_isOfFinOrder.2 (fun e => hq (Units.isOfFinOrder_val.2 e))
        (Units.ext hij : P.q ^ (i + 3 - 1) = P.q ^ (j + 3 - 1))
      omega
    · convert add_mem (one_mem _) (Subalgebra.smul_mem _ (sub_mem hr
        (rationalFunctions.inv_mem hr fun j => Units.ne_zero _)) P.eta⁻¹) using 1
      have h1 : ∀ Q : Param ℂ, Q.eta = P.eta → Q.d = 1 + P.eta⁻¹ * (Q.r - (Q.r : ℂ)⁻¹) :=
        fun Q hQ => by
          rw [Q.skein, ← Param.eta, hQ, inv_mul_cancel_left₀ hη, add_sub_cancel]
      funext j
      cases j with
      | none => exact h1 P rfl
      | some i => exact h1 (Param.orth (i + 3) P.q (h0 i)) rfl

end Interpolation

end StatementNotions
