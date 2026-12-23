import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.GraphComposition.FactorPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.MinorFrames

/-!
# The determinant class of a sum of windows

Let a morphism to a lattice ambient be, in one factor, the sum of two others placed by a matrix
`G` with a right inverse: on points, the rows of `[M₁ 0; 0 M₂] G`.  Its minors change by the
product of the two changes of basis, so the determinant line pulled back pairs frames of the two
pulled lines to frames, and its class is the sum of their classes.  At coprime roots this makes
the class of the determinant line a derivation for the fusion of two lattices.

## Main results
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands DerivedGeometry
  LanglandsStatement

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {j : Fin ρ.count} {a c b : ℕ} {X : Over (Spec (CommRingCat.of k))} {s : X ⟶ ρ.latticeAmbient a k}

attribute [local instance] sectionsAlgebra MatrixRealisation.isOpenImmersion_factorInjection

/-- The point of a matrix has its kernel as equations. -/
theorem IsMatrixOn.isPointOf {U : X.left.Opens} {hU : IsAffineOpen U}
    {d : Fin (Fintype.card (ρ.Slots j a) + 1)} {M : Matrix (Fin d) (ρ.Slots j a) Γ(X.left, U)}
    (hM : IsMatrixOn s hU d M) :
    IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ s.left ≫ ρ.factorProjection j a)
      (LinearMap.ker M.mulVecLin) := by
  obtain ⟨J, h, hq⟩ := hM
  exact ⟨d, ⟨_, Grassmannian.point_toBase M _ one_pos _⟩, pointsEquiv_chartPoint M J h _, hq⟩

/-- A matrix with an invertible minor whose kernel is the equations of a point gives that point. -/
theorem isMatrixOn_of_isPointOf {U : X.left.Opens} {hU : IsAffineOpen U}
    {d : Fin (Fintype.card (ρ.Slots j a) + 1)} {M : Matrix (Fin d) (ρ.Slots j a) Γ(X.left, U)}
    {J : Fin d → ρ.Slots j a} (hJ : IsUnit (M.submatrix id J).det)
    (hM : IsPointOf (A := Γ(X.left, U)) (hU.fromSpec ≫ s.left ≫ ρ.factorProjection j a)
      (LinearMap.ker M.mulVecLin)) : IsMatrixOn s hU d M :=
  ⟨J, hJ, hM.unique
    ⟨d, ⟨_, Grassmannian.point_toBase M _ one_pos _⟩, pointsEquiv_chartPoint M J hJ _, rfl⟩⟩

end SatakePackage.LanglandsSatake

end
