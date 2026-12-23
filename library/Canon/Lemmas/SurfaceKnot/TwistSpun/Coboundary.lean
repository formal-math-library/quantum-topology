/-
The state sum of the model only depends on the cohomology class of the function.
-/
import Canon.Lemmas.SurfaceKnot.TwistSpun.StateSum

/-!
# Coboundaries on the model

For a function `ψ` of two colours that is one on the diagonal, the weights of `δψ` at the eight
triple points of a coloured model multiply to one: each pair of different colours occurs with
total exponent zero.

## Main results

* `SurfaceKnot.TwistSpun.IsModel.stateSum_mul_coboundary`: multiplying the function by a
  coboundary leaves the state sum of a model unchanged.
-/

noncomputable section

open scoped Quandles

namespace SurfaceKnot.TwistSpun

variable {G : Type*} [CommGroup G]

/-- The colour of the `a`-th point over the triple point `x` in the colouring of the pair `p`. -/
def tripleColour (pos : Bool) (p : ZMod 3 × ZMod 3) (x : Bool × Fin 4) (a : Fin 3) : ZMod 3 :=
  p.1 + p.2 * planeSide pos x.1 (tripleTurns x.1 x.2) (tripleOrder x.1 x.2 a)

/-- The sign of the triple point `x`. -/
def tripleSign (pos : Bool) (x : Bool × Fin 4) : ℤ :=
  if pos = decide (Even (x.2 : ℕ)) then -1 else 1

/-- The exponent of the pair `u` in the coboundary at the colours `a`, `b`, `c`. -/
def pairExp (a b c : ZMod 3) (u : ZMod 3 × ZMod 3) : ℤ :=
  (if (a, c) = u then 1 else 0) + (if (-c - a, -c - b) = u then 1 else 0) -
    ((if (a, b) = u then 1 else 0) + (if (-b - a, c) = u then 1 else 0))

/-- Each pair of different colours has total exponent zero. -/
theorem sum_pairExp : ∀ pos p u, u.1 ≠ u.2 → ∑ x, tripleSign pos x *
    pairExp (tripleColour pos p x 0) (tripleColour pos p x 1) (tripleColour pos p x 2) u = 0 := by
  unfold tripleColour
  decide +kernel

/-- A coboundary as a product over the pairs. -/
theorem prod_zpow_pairExp (f : ZMod 3 × ZMod 3 → G) (a b c : ZMod 3) :
    f (a, c) * f (-c - a, -c - b) * (f (a, b) * f (-b - a, c))⁻¹ =
      ∏ u, f u ^ pairExp a b c u := by
  have h : ∀ v : ZMod 3 × ZMod 3, ∏ u, f u ^ (if v = u then (1 : ℤ) else 0) = f v := fun v => by
    simp [apply_ite (fun n : ℤ => f _ ^ n)]
  simp only [pairExp, zpow_sub, zpow_add, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h]

namespace IsModel

variable {L : SurfaceKnot (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} {ε : ℝ}

/-- **Cohomologous functions give the model one state sum.** -/
theorem stateSum_mul_coboundary (h : IsModel L ε)
    (θ : Quandle.Dihedral 3 → Quandle.Dihedral 3 → Quandle.Dihedral 3 → G)
    (ψ : Quandle.Dihedral 3 → Quandle.Dihedral 3 → G) (hψ : ∀ x, ψ x x = 1) :
    L.stateSum (fun p q r => θ p q r * (ψ p r * ψ (r ◃ p) (r ◃ q) * (ψ p q * ψ (q ◃ p) r)⁻¹)) =
      L.stateSum θ := by
  obtain ⟨pos, hε⟩ : ∃ pos : Bool, ε = if pos then 1 else -1 := by
    rcases h.sign with he | he
    · exact ⟨true, he⟩
    · exact ⟨false, by simpa using he⟩
  refine finsum_congr fun C => congrArg (fun g => MonoidAlgebra.single g (1 : ℤ)) ?_
  obtain ⟨p, rfl⟩ := h.colouringEquiv.symm.surjective C
  simp only [← finprod_eq_of_bijective h.tripleAt h.bijective_tripleAt (fun _ => rfl),
    finprod_eq_prod_of_fintype, Colouring.weight]
  refine (Finset.prod_congr rfl fun x _ => mul_zpow _ _ _).trans ?_
  rw [Finset.prod_mul_distrib]
  refine mul_eq_left.2 ?_
  set f : ZMod 3 × ZMod 3 → G := fun u => ψ (ofNumber u.1) (ofNumber u.2)
  have hc : ∀ x a, (h.colouringEquiv.symm p).colour (triplePointAt x.1 x.2 a) =
      ofNumber (tripleColour pos p x a) :=
    fun x a => toNumber_injective (h.toNumber_colour_tripleAt hε p x.1 x.2 a)
  have hop : ∀ a b : ZMod 3, ofNumber b ◃ ofNumber a = ofNumber (-b - a) :=
    fun a b => toNumber_injective (toNumber_act _ _)
  calc _ = ∏ x : Bool × Fin 4, ∏ u, f u ^ (tripleSign pos x *
        pairExp (tripleColour pos p x 0) (tripleColour pos p x 1) (tripleColour pos p x 2) u) := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [h.sign_tripleAt hε x.1 x.2]
        simp only [tripleAt, hc, hop, mul_comm (tripleSign pos x), zpow_mul,
          Finset.prod_zpow]
        rw [← prod_zpow_pairExp]
        rfl
    _ = ∏ u, f u ^ (∑ x, tripleSign pos x *
        pairExp (tripleColour pos p x 0) (tripleColour pos p x 1) (tripleColour pos p x 2) u) := by
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun u _ => ?_
        exact ((congrArg (zpowersHom G (f u)) (ofAdd_sum Finset.univ _)).trans
            (map_prod _ _ _)).symm
    _ = 1 := Finset.prod_eq_one fun u _ => by
        by_cases hu : u.1 = u.2
        · rw [show f u = 1 by simp [f, hu, hψ], one_zpow]
        · rw [sum_pairExp pos p u hu, zpow_zero]

end IsModel

end SurfaceKnot.TwistSpun

end
