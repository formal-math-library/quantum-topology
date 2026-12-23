import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Evaluation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The universal value as a polynomial in the legs of one colour

The legs sent to `none` become polynomial variables, those of other colours stay coefficients.
When no colour is lost the functional of open diagrams still inverts the value.

## Main definitions

* `Canon.FiniteType.UniversalWeight.evalPoly`: the polynomial value of an open diagram.
* `Canon.FiniteType.UniversalWeight.legFunctional`: its left inverse in each degree.
-/

noncomputable section

namespace Canon.FiniteType.UniversalWeight

open JacobiDiagram

variable (R : Type*) [CommRing R] {X : Skeleton} {C C' β : Type*} [Fintype β]

/-- The value of a leg: a variable if its colour is `none`, else a coefficient. -/
def legPoly (c : Option C') (a : β) : MvPolynomial β (Coeff R C' β) :=
  c.elim (MvPolynomial.X a) fun c => MvPolynomial.C (legVar c a)

/-- The product of the structure constants at the vertices, as one coefficient. -/
def vertexTerm (D : JacobiDiagram X C) (ℓ : D.Ends → β) : Coeff R C' β :=
  ∏ w, (constants R C' β).f (ℓ (vertexEnd w 0)) (ℓ (vertexEnd w 1)) (ℓ (vertexEnd w 2))

/-- The value of one labelling. -/
def polyTerm (e : C → Option C') (D : JacobiDiagram X C) (ℓ : D.Ends → β) :
    MvPolynomial β (Coeff R C' β) :=
  MvPolynomial.C (vertexTerm R D ℓ) * ∏ j, legPoly R (e (D.colour j)) (ℓ (legEnd j))

variable (β) in
open scoped Classical in
/-- The sum of the values of the labellings that are constant on edges. -/
def evalPoly (e : C → Option C') (D : JacobiDiagram X C) : MvPolynomial β (Coeff R C' β) :=
  ∑ ℓ : Labelling D β, polyTerm R e D ℓ.1

variable {R}

/-- A leg is homogeneous of degree one or zero. -/
theorem isHomogeneous_legPoly (c : Option C') (a : β) :
    (legPoly R c a).IsHomogeneous (if c.isNone then 1 else 0) := by
  cases c with
  | none => exact MvPolynomial.isHomogeneous_X _ a
  | some c => exact MvPolynomial.isHomogeneous_C _ _

/-- The value is homogeneous, its degree the number of legs that became variables. -/
theorem isHomogeneous_evalPoly (e : C → Option C') (D : JacobiDiagram X C) :
    (evalPoly R β e D).IsHomogeneous
      (Finset.univ.filter fun j => (e (D.colour j)).isNone).card := by
  classical
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ℓ _ => ?_
  have h := (MvPolynomial.isHomogeneous_C β (vertexTerm R (C' := C') D ℓ.1)).mul
    (MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun j => legPoly R (e (D.colour j)) (ℓ.1 (legEnd j)))
      (fun j => if (e (D.colour j)).isNone then 1 else 0)
      fun j _ => isHomogeneous_legPoly (e (D.colour j)) (ℓ.1 (legEnd j)))
  rwa [zero_add, ← Finset.card_filter] at h

/-- The value has no more variables in a product than the diagram has legs. -/
theorem totalDegree_evalPoly_le (e : C → Option C') (D : JacobiDiagram X C) :
    (evalPoly R β e D).totalDegree ≤ D.numLegs :=
  (isHomogeneous_evalPoly e D).totalDegree_le.trans
    ((Finset.card_filter_le _ _).trans (Finset.card_fin _).le)

variable (R β) in
/-- The variables taken as legs of the colour that `e` sends to `none`. -/
def joinLegs (e : C ≃ Option C') : MvPolynomial β (Coeff R C' β) →+* Coeff R C β :=
  MvPolynomial.eval₂Hom
    (liftCoeff (R := R) (constants R C β) fun c => legVar (e.symm (some c))).toRingHom
    fun a => legVar (e.symm none) a

/-- Joining gives a leg back. -/
theorem joinLegs_legPoly (e : C ≃ Option C') (c : C) (a : β) :
    joinLegs R β e (legPoly R (e c) a) = legVar c a := by
  obtain ⟨o, rfl⟩ := e.symm.surjective c
  rcases o with _ | o <;>
    simp [joinLegs, legPoly]

/-- Joining gives the value of open diagrams back. -/
theorem joinLegs_evalPoly (e : C ≃ Option C') (D : JacobiDiagram X C) :
    joinLegs R β e (evalPoly R β e D) = evalOpen R β D := by
  classical
  simp only [evalPoly, evalOpen, map_sum, polyTerm, labelTerm, map_mul, map_prod,
    joinLegs_legPoly]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (· * _) ?_
  simp [joinLegs, vertexTerm, map_prod]

variable (R β) [Algebra ℚ R]

/-- Joining the legs and taking the functional of open diagrams. -/
def legFunctional (e : C ≃ Option C') (d : ℕ) :
    MvPolynomial β (Coeff R C' β) →ₗ[R] StarredSpace R (Skeleton.circles 0) C :=
  openFunctional R β d ∘ₗ
    ({ joinLegs R β e with
        commutes' := fun r => by
          simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
            MonoidHom.coe_coe]
          rw [IsScalarTower.algebraMap_apply R (Coeff R C' β) (MvPolynomial β (Coeff R C' β)),
            MvPolynomial.algebraMap_eq, joinLegs, MvPolynomial.eval₂Hom_C]
          exact AlgHom.commutes _ r } :
      MvPolynomial β (Coeff R C' β) →ₐ[R] Coeff R C β).toLinearMap

variable {R β} {d : ℕ}

open scoped Classical in
/-- It inverts the polynomial value of open diagrams in its degree and kills the others. -/
theorem legFunctional_evalPoly (hN : 3 * d < Fintype.card β) (e : C ≃ Option C')
    (D : JacobiDiagram (Skeleton.circles 0) C) :
    legFunctional R β e d (evalPoly R β e D) =
      if D.degree = d then JacobiSpace.cls R D else 0 := by
  simp only [legFunctional, LinearMap.comp_apply]
  rw [← openFunctional_evalOpen hN D, ← joinLegs_evalPoly e D]
  rfl

end Canon.FiniteType.UniversalWeight
