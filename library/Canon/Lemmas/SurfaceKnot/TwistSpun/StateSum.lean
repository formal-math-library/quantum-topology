/-
The state sum of a model of the twist-spun trefoil.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.TriplePoints
import Canon.Algebra.Quandle.DihedralCocycle
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The state sum of a model

With the `3`-cocycle of the dihedral quandle of order three the three constant colourings have the
weight `1`, and each of the six others has the weight `t²` for the model with the sign `1` and `t`
for the one with the sign `-1`.

## Main results

* `SurfaceKnot.TwistSpun.IsModel.stateSum_eq`.
-/

noncomputable section

open Multiplicative
open scoped Quandles

namespace SurfaceKnot.TwistSpun

/-- The weight at a triple point of the colouring of a pair. -/
def pairWeight (pos : Bool) (p : ZMod 3 × ZMod 3) (x : Bool × Fin 4) : Multiplicative (ZMod 3) :=
  Quandle.dihedralThreeCocycle
      (ofNumber (p.1 + p.2 * planeSide pos x.1 (tripleTurns x.1 x.2) (tripleOrder x.1 x.2 0)))
      (ofNumber (p.1 + p.2 * planeSide pos x.1 (tripleTurns x.1 x.2) (tripleOrder x.1 x.2 1)))
      (ofNumber (p.1 + p.2 * planeSide pos x.1 (tripleTurns x.1 x.2) (tripleOrder x.1 x.2 2))) ^
    (if pos = decide (Even (x.2 : ℕ)) then (-1 : ℤ) else 1)

theorem prod_pairWeight : ∀ pos p, ∏ x, pairWeight pos p x =
    if p.2 = 0 then 1 else if pos then ofAdd (1 : ZMod 3) ^ 2 else ofAdd (1 : ZMod 3) := by
  decide +kernel

namespace IsModel

variable {L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {ε : ℝ}

theorem weight_eq (h : IsModel L ε) {pos : Bool} (hε : ε = if pos then 1 else -1)
    (p : ZMod 3 × ZMod 3) (x : Bool × Fin 4) :
    (h.colouringEquiv.symm p).weight Quandle.dihedralThreeCocycle (h.tripleAt x) =
      pairWeight pos p x := by
  obtain ⟨l, m⟩ := x
  have key : ∀ a, (h.colouringEquiv.symm p).colour (triplePointAt l m a) =
      ofNumber (p.1 + p.2 * planeSide pos l (tripleTurns l m) (tripleOrder l m a)) :=
    fun a => toNumber_injective (h.toNumber_colour_tripleAt hε p l m a)
  rw [Colouring.weight, h.sign_tripleAt hε l m]
  simp only [tripleAt, key, pairWeight]

/-- **The state sum of a model.** -/
theorem stateSum_eq (h : IsModel L ε) {pos : Bool} (hε : ε = if pos then 1 else -1) :
    L.stateSum Quandle.dihedralThreeCocycle = MonoidAlgebra.single 1 3 +
      MonoidAlgebra.single (if pos then ofAdd (1 : ZMod 3) ^ 2 else ofAdd (1 : ZMod 3)) 6 := by
  rw [stateSum, ← finsum_comp_equiv h.colouringEquiv.symm, finsum_eq_sum_of_fintype]
  have hp : ∀ p, ∏ᶠ τ, (h.colouringEquiv.symm p).weight Quandle.dihedralThreeCocycle τ =
      if p.2 = 0 then 1 else if pos then ofAdd (1 : ZMod 3) ^ 2 else ofAdd (1 : ZMod 3) :=
    fun p => by
      rw [← finprod_eq_of_bijective h.tripleAt h.bijective_tripleAt
        (f := pairWeight pos p) fun x => (h.weight_eq hε p x).symm, finprod_eq_prod_of_fintype,
        prod_pairWeight]
  generalize (if pos then ofAdd (1 : ZMod 3) ^ 2 else ofAdd (1 : ZMod 3)) = v at hp ⊢
  simp only [hp, apply_ite (fun v => MonoidAlgebra.single v (1 : ℤ)), Finset.sum_ite,
    Finset.sum_const]
  have h3 : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => p.2 = 0).card = 3 := by decide
  have h6 : (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => ¬ p.2 = 0).card = 6 := by decide
  rw [h3, h6, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single]
  norm_num

end IsModel

end SurfaceKnot.TwistSpun
