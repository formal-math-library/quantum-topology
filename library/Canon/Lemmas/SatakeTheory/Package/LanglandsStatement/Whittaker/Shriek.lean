import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Transpose
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# The shriek image of a holonomic module along a map of smooth affine schemes

Let `A → B` be a map of smooth algebras with coordinates over a field of characteristic zero, let
`G` be an exact functor from complexes of D-modules over `A` to those over `B` that preserves
sums and takes the free module to the transfer module, as inverse image does, and let `M` be a
holonomic module over `B`. Then `Hom(M, G -)` is corepresented by a compact object, built from
the free module: the shriek image of `M`. No properness and no finiteness of the map is needed.
-/

noncomputable section

open CategoryTheory Category Limits MulOpposite

universe u

namespace SatakePackage.DerivedGeometry

open _root_.DerivedGeometry

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [CommRing B] [Algebra k B] [Algebra.Smooth k B] [Algebra A B] [IsScalarTower k A B]

variable {n d : ℕ} (c : CoordinateSystem k A (Fin n))

namespace CoordinateSystem

include c in
/-- The operators of a smooth algebra with coordinates are noetherian on both sides. -/
theorem isNoetherianRing_differentialOperators :
    IsNoetherianRing (differentialOperators k A) ∧
      IsNoetherianRing (differentialOperators k A)ᵐᵒᵖ := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ⟨isNoetherianRing_iff.2
      (c.differentialFrame.isNoetherian_of_finite (differentialOperators k A)),
    isNoetherianRing_iff.2
      (c.differentialFrame.transpose.isNoetherian_of_finite (differentialOperators k A)ᵐᵒᵖ)⟩

end CoordinateSystem

end SatakePackage.DerivedGeometry

end
