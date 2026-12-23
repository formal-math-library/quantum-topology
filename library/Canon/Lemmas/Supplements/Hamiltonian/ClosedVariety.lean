/-
Symplectic varieties as morphisms from the unit to itself.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.Hamiltonian.Level
import Canon.Lemmas.Hamiltonian.TrivialScaling
import Canon.Lemmas.Hamiltonian.Underlying

/-!
# Symplectic varieties without groups

## Main definitions

* `Supplements.closedVariety`: a symplectic variety with a scaling as a morphism of the unit.
* `Supplements.closedPoint`: the point.
* `Supplements.closedPlane a b`: the plane, its coordinates scaled with weights `a` and `b`.

## Main results

* `Supplements.not_exists_conj_planeScaling`: the weights tell scalings of the plane apart.
-/

noncomputable section

open GarsideBaxter.MooreTachikawa HamiltonianWitness FurtherTheorems.MooreTachikawa MvPolynomial
open LaurentPolynomial (T)

namespace Supplements

/-- The scalings of the plane with weights `(1, 1)` and `(2, 0)` are not conjugate: the point `-1`
fixes all functions for the second. -/
theorem not_exists_conj_planeScaling :
    ¬ ∃ e : PoissonPlane.Plane ℂ ≃ₐ[ℂ] PoissonPlane.Plane ℂ, ∀ t p,
      e ((planeScaling 1 1 rfl).act t p) = (planeScaling 2 0 rfl).act t (e p) := by
  rintro ⟨e, he⟩
  let t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ := point (-1)
  have ht : ∀ n : ℤ, t (T n) = (-1) ^ n := fun n ↦ (point_character _ n).trans (by simp)
  have h := he t (X 0)
  have h2 : weightAct (planeWeight 2 0) t = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun u ↦ by fin_cases u <;> simp [weightAct_X, ht]
  rw [planeScaling_act, planeScaling_act, h2, AlgHom.id_apply, weightAct_X] at h
  exact X_ne_zero (R := ℂ) (0 : Fin 2) (neg_eq_self.1 (e.injective (by simpa [ht] using h)))

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- A symplectic variety with a scaling as a morphism from the unit to itself. -/
def closedVariety (hP : P.IsHolomorphicSymplecticVariety) (s : Scaling P) :
    HamiltonianAlgebra (Sum.elim noGroup noGroup) True :=
  { closed P with
    isSymplectic := fun _ ↦ hP
    scaling := fun _ ↦ s
    scale_act := fun _ i ↦ i.elim Empty.elim Empty.elim
    scale_comoment := fun _ i ↦ i.elim Empty.elim Empty.elim }

/-- Without the scaling it is the Poisson algebra. -/
theorem underlying_closedVariety (hP : P.IsHolomorphicSymplecticVariety)
    (s : Scaling P) : (closedVariety hP s).underlying = closed P :=
  rfl

/-- The point has one leaf. -/
theorem isHolonomic_zeroBracket : IsHolonomic (PoissonPlane.zeroBracket ℂ ℂ) :=
  isHolonomic_of_bracket_eq (ι := Empty) (x := Empty.elim) (h := Empty.elim)
    (Subsingleton.elim _ _) fun i ↦ i.elim

/-- The point. -/
def closedPoint : HamiltonianAlgebra (Sum.elim noGroup noGroup) True :=
  closedVariety isHolonomic_zeroBracket.isHolomorphicSymplecticVariety (trivialScaling ℂ)

/-- The symplectic plane, its coordinates scaled with weights `a` and `b`. -/
def closedPlane (a b : ℤ) (h : a + b = 2) : HamiltonianAlgebra (Sum.elim noGroup noGroup) True :=
  closedVariety isHolomorphicSymplecticVariety_plane (planeScaling a b h)

end Supplements

end
