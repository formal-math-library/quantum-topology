import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomInstance

/-!
# The lifts of the bottom windows

On the bottom windows the lifts to the graphs are the inverse images of the modules along the
lattice of a graph.

## Main definitions

* `SatakeTheory.bottomLift`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

/-- The restriction of an isomorphism of functors to a smaller full subcategory. -/
def restrictIso {C D : Type*} [Category* C] [Category* D] {P Q : ObjectProperty C} (h : P ≤ Q)
    {F G : C ⥤ D} (θ : Q.ι ⋙ F ≅ Q.ι ⋙ G) : P.ι ⋙ F ≅ P.ι ⋙ G :=
  Functor.isoWhiskerLeft (ObjectProperty.ιOfLE h) θ

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

/-- The modules of the window `(0, c)` are supported in the loops of the level. -/
theorem windowModules_le_supportedModules (c : ℕ) : windowModules ρ P 0 c ≤ supportedModules ρ c :=
  fun _ h => h.2.1.isZeroOn_compl

/-- On the bottom windows the lifts to the graphs are the inverse images of the modules. -/
def bottomLift (c : ℕ) :
    moduleWindowLift ρ P 0 c ≅ (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c) :=
  restrictIso (windowModules_le_supportedModules P ρ c) (bottomTheta ρ c).symm

end SatakePackage.SatakeTheory

end
