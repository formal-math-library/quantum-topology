import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterTransition
import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate

/-!
# Two charts of a curve at a point

Near a point of a curve there is a coordinate that vanishes only there. With a chart that does not
contain the point it gives two charts, and torsors of a torus may be changed at the point by powers
of the coordinate.

## Main definitions

* `SatakeTheory.PointedCover`: two charts at a point.
* `SatakeTheory.PointedCover.power`: the powers of the coordinate at the characters of a torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands.CurveBridge LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Two charts of a curve at a point `x`, which lies in the second one only, where a coordinate
vanishes only at `x`. -/
structure PointedCover (x : testScheme (.of k k) ⟶ X) extends TwoChartCover X.hom where
  notMem : ∀ p, x.left p ∉ U₀
  /-- The coordinate. -/
  coordinate : Γ(X.left, U₁)
  isCoordinate : IsCoordinate X.hom coordinate
  notMem_basicOpen_iff : ∀ y ∈ U₁, y ∉ X.left.basicOpen coordinate ↔ y ∈ Set.range x.left

namespace PointedCover

variable {x : testScheme (.of k k) ⟶ X} (D : PointedCover x)

/-- The functions on the first chart. -/
abbrev R₀ : CommAlgCat.{u} k := chartAlg X.hom D.U₀

/-- The functions on the second chart. -/
abbrev R₁ : CommAlgCat.{u} k := chartAlg X.hom D.U₁

/-- The functions on the overlap. -/
abbrev R : CommAlgCat.{u} k := chartAlg X.hom (D.U₀ ⊓ D.U₁)

/-- The restriction from the first chart. -/
abbrev a₀ : D.R₀ ⟶ D.R := chartAlgRes X.hom inf_le_left

/-- The restriction from the second chart. -/
abbrev a₁ : D.R₁ ⟶ D.R := chartAlgRes X.hom inf_le_right

/-- The point lies in the second chart. -/
theorem le_preimage : ⊤ ≤ x.left ⁻¹ᵁ D.U₁ := fun p _ ↦
  (D.sup_eq_top.ge (Set.mem_univ (x.left p))).resolve_left (D.notMem p)

/-- The coordinate is invertible on the overlap. -/
theorem isUnit_coordinate : IsUnit (D.a₁ D.coordinate) := by
  have h : D.U₀ ⊓ D.U₁ ≤ X.left.basicOpen D.coordinate := fun y hy ↦ by
    by_contra h
    obtain ⟨p, rfl⟩ := (D.notMem_basicOpen_iff y hy.2).1 h
    exact D.notMem p hy.1
  refine (congrArg IsUnit ?_).mpr ((X.left.toRingedSpace.isUnit_res_basicOpen D.coordinate).map
    (X.left.presheaf.map (homOfLE h).op).hom)
  exact (ConcreteCategory.congr_hom (X.left.presheaf.map_comp _ _) D.coordinate :)

/-- The powers of the coordinate at the characters of a torus. -/
def power {Λ : Type u} [AddCommGroup Λ] (l : Λ →+ ℤ) : Multiplicative Λ →* D.R :=
  (Units.coeHom D.R).comp ((zpowersHom _ D.isUnit_coordinate.unit).comp
    (AddMonoidHom.toMultiplicative l))

end PointedCover

end SatakeTheory
