import Canon.Lemmas.SatakeTheory.Package.DerivedGeometry.SmoothCrystals.Operators

/-!
# Transport of a D-module between infinitesimally close points

Let `R` be a `k`-algebra with finite projective principal parts, `A` and `B` algebras over `R` and
`φ : B → A` a `k`-algebra map which need not respect the maps from `R`, its composite with the one
to `B` being a differential operator of finite order with respect to the one to `A`; this holds
when the two composites differ by an ideal with a vanishing power. A module `M` over the
differential operators of `R` then gives a `φ`-semilinear map `B ⊗ M → A ⊗ M`. These maps are
natural in `M`, compose strictly and are the transition maps of the crystal of `M`.
-/

noncomputable section

open TensorProduct

namespace SatakePackage.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

variable (k R) in
/-- The differential operator of an element of the operators of finite order. -/
def toDifferentialOperator : operators k R R →+ differentialOperators k R where
  toFun P := ⟨P.1, (mem_operators k R R).1 P.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of the differential operator of `P`. -/
@[simp]
theorem toDifferentialOperator_apply (P : operators k R R) (r : R) :
    (toDifferentialOperator k R P : Module.End k R) r = P.1 r :=
  rfl

variable (k R) in
/-- Composition on the right with a differential operator. -/
def composeRight (Q : differentialOperators k R) : operators k R R →ₗ[R] operators k R R where
  toFun P := ⟨(P.1 : Module.End k R) * Q.1, (mem_operators k R R).2
    (mul_mem ((mem_operators k R R).1 P.2 : (P.1 : Module.End k R) ∈ differentialOperators k R)
      Q.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SatakePackage.DerivedGeometry.SmoothCrystals
