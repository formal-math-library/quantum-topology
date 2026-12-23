/-
Families of torsors that are versal at a point.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Naturality

/-!
# Versal families

A family of torsors on a curve is versal at a point of its parameters when the parameters are
there smooth over the stack of torsors: every derivation along the map to the fibre at the point
comes from the Atiyah algebra of the family, uniquely modulo the ideal of the point.

* `SatakeTheory.CoarseFunctor.IsVersal`
-/

universe u

open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R : Type u} [CommRing R] [Algebra k R] {U : TwoChartTorsor H C R} {F : TwoChartTorsor H C k}
  {z : R →ₐ[k] k}

/-- The derivations along the map to the fibre at a point are the Atiyah algebra of the family
modulo the ideal of the point. -/
structure IsVersal (h : TwoChartTorsor.Hom z U F) : Prop where
  surjective : Function.Surjective (FamilyDerivation.ofSource h)
  mem_of_eq_zero (x : Atiyah U) (hx : FamilyDerivation.ofSource h x = 0) :
    x ∈ RingHom.ker z • (⊤ : Submodule R (Atiyah U))

end SatakeTheory.CoarseFunctor
