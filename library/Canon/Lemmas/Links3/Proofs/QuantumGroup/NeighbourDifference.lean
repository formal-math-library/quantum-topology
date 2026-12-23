import Canon.Lemmas.QuantumGroup.Positivity.Word.Antisymmetrise
import Canon.RingTheory.NilHecke.Polynomial

/-!
# Divided differences of functions at neighbouring positions

The positivity proof uses divided differences `QuantumGroup.PositivityRoute.Cascade.step v a b` of
functions `G` of `n + 1` entries, each entry `k` standing for the value `v k`. At neighbouring
positions and different values this is the official divided difference `MvPolynomial.demazure` of a
polynomial with the values of `G`, with the opposite sign; for equal values it is zero.

## Main results

* `step_eval`: the functions given by polynomials.
* `exists_step_eq`: every function, at a given point, through a polynomial with its two values.
-/

open Equiv MvPolynomial QuantumGroup.PositivityRoute.Cascade

namespace Published3.Links.NeighbourDifference

variable {n : ℕ} {κ K : Type*} [Field K] (v : κ → K) (i : Fin n) {z : Fin (n + 1) → κ}

/-- If a polynomial `P` has the values of the function `G` at `z` and at `z` with the neighbouring
entries `i` and `i + 1` exchanged, and these entries have different values, then the divided
difference of `G` at `z` is minus the value of the **Demazure operator** on `P`. -/
theorem step_eq_neg_eval (hz : v (z i.castSucc) ≠ v (z i.succ)) {G : (Fin (n + 1) → κ) → K}
    {P : MvPolynomial (Fin (n + 1)) K} (h : eval (v ∘ z) P = G z)
    (h' : eval (v ∘ z ∘ swap i.castSucc i.succ) P = G (z ∘ swap i.castSucc i.succ)) :
    step v i.castSucc i.succ G z = -eval (v ∘ z) (demazure K i P) := by
  have e := congrArg (eval (v ∘ z)) (mul_demazure_eq_sub_rename K i P)
  rw [map_mul, map_sub, map_sub, eval_X, eval_X, eval_rename, Perm.coxeterGen_eq_swap,
    Function.comp_assoc, h, h'] at e
  rw [step, ← e, div_eq_iff (sub_ne_zero.2 hz)]
  simp only [Function.comp_apply]
  ring

/-- **On polynomial functions** the divided difference at the neighbouring entries `i` and `i + 1`
is minus the Demazure operator, at every point where these entries have different values. -/
theorem step_eval (hz : v (z i.castSucc) ≠ v (z i.succ)) (P : MvPolynomial (Fin (n + 1)) K) :
    step v i.castSucc i.succ (fun y => eval (v ∘ y) P) z = -eval (v ∘ z) (demazure K i P) :=
  step_eq_neg_eval v i hz rfl rfl

/-- **For every function** `G` and every point where the entries `i` and `i + 1` have different
values, some polynomial has the two values of `G` that its divided difference there compares, and
the divided difference is minus the value of the Demazure operator on this polynomial. -/
theorem exists_step_eq (hz : v (z i.castSucc) ≠ v (z i.succ)) (G : (Fin (n + 1) → κ) → K) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, eval (v ∘ z) P = G z ∧
      eval (v ∘ z ∘ swap i.castSucc i.succ) P = G (z ∘ swap i.castSucc i.succ) ∧
      step v i.castSucc i.succ G z = -eval (v ∘ z) (demazure K i P) := by
  let c : K := (G z - G (z ∘ swap i.castSucc i.succ)) / (v (z i.castSucc) - v (z i.succ))
  have h : eval (v ∘ z) (C (G z) + C c * (X i.castSucc - C (v (z i.castSucc)))) = G z := by simp
  have h' : eval (v ∘ z ∘ swap i.castSucc i.succ)
      (C (G z) + C c * (X i.castSucc - C (v (z i.castSucc)))) =
        G (z ∘ swap i.castSucc i.succ) := by
    have e : c * (v (z i.castSucc) - v (z i.succ)) = G z - G (z ∘ swap i.castSucc i.succ) :=
      div_mul_cancel₀ _ (sub_ne_zero.2 hz)
    simp
    linear_combination -e
  exact ⟨_, h, h', step_eq_neg_eval v i hz h h'⟩

end Published3.Links.NeighbourDifference
