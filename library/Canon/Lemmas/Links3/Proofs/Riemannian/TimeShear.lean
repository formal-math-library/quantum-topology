import Canon.Lemmas.Links3.Proofs.Riemannian.SpaceTimeSymbols

/-!
# The derivative of the field of time in the directions of space

The proof of the Harnack inequality for a Ricci flow `g` compares the curvature of space-time with
an operator whose evolution contains the two-tensor `t Ric + g / 2`. This tensor is the derivative
of the field of time in the directions of space for the official space-time connection, lowered by
the metric `g(t)` and with the opposite sign. The connection is the one for `μ = 1 / 2` and the
metrics `e^{-s} g(e^s)`, with the time `s = log t`.

## Main results

* `Published3.Links.TimeShear.timeShear_eq`: a metric and a time.
* `Published3.Links.TimeShear.evalAt_timeShear`: a Ricci flow.
-/

open Riemannian.Coord TensorCalc
open Published3.Riemannian (spacePart spaceTimeConnection)

namespace Published3.Links.TimeShear

open LeviCivitaData SpaceTimeSymbols

variable {n : ℕ}

/-- **The derivative of the field of time.** For the data of a metric `m` and a time `t` the
two-tensor `t Ric + m / 2` of the proofs has the components `-m(∇_i ∂_0, ∂_j)`, where `∇` is the
official space-time connection for `μ = 1 / 2` and a family with the metric `m / t`. -/
theorem timeShear_eq {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
    {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {φ : U → A →ₐ[ℝ] ℝ}
    {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {z : Space (n + 1)}
    (h : IsRealised C m U φ) (hz : spacePart z ∈ U) {τ : A} {t : ℝ} (ht : 0 < t)
    (hτ : φ ⟨spacePart z, hz⟩ τ = t) (hg : g (z 0) = fun y => t⁻¹ • m y) (i j : Fin n) :
    φ ⟨spacePart z, hz⟩ (C.timeShear τ i j) = -m (spacePart z)
      (spacePart (spaceTimeConnection (1 / 2) g z (vec i.succ) (vec 0))) (vec j) := by
  have h1 : C.timeShear τ i j = -∑ l, C.spaceTimeΓ τ (some i) none (some l) * C.g l j := by
    simp only [LeviCivita.spaceTimeΓ, LeviCivita.timeShear, sub_mul, neg_mul, mul_assoc, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      LeviCivita.sum_ricUp_g]
    simp [add_comm]
  rw [bilin_eq_sum, h1, map_neg, map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, h.metric, spaceTimeΓ_eq h hz ht hτ hg]
  rfl

/-- The tensor `t Ric + g / 2` of a Ricci flow, in the coordinates `(log t, x)`. -/
theorem evalAt_timeShear (α : FlowData n) (z : SymbolLaplacian.flowDomain α) (i j : Fin n) :
    evalAt (SymbolLaplacian.flowPoint α z) (α.leviCivita.timeShear α.time i j) =
      -α.G (Real.exp (z.1 0)) (spacePart z) (spacePart (spaceTimeConnection (1 / 2)
        (fun s y => Real.exp (-s) • α.G (Real.exp s) y) z (vec i.succ) (vec 0))) (vec j) :=
  timeShear_eq (isRealised_flow α (interior_subset z.2.1)) z.2.2 (Real.exp_pos _) rfl
    (funext fun y => by rw [Real.exp_neg]; rfl) i j

end Published3.Links.TimeShear
