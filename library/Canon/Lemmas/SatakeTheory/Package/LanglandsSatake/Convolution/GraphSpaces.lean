import Canon.Lemmas.LanglandsSatake.Convolution.SmoothSpaces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CodimensionPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeSurjective

/-!
# The graphs as smooth spaces and the kinds of classes on them

The graph ambients with their compositions are smooth spaces with smooth multiplications,
associative. Along them the classes of the windows of the Satake category are the families graded
by codimension into the external products of the lifts: they contain zero, are stable under maps
of the windows on both sides, and are even.

## Main definitions

* `LanglandsSatake.graphSpace`, `LanglandsSatake.graphMult`, `LanglandsSatake.windowKinds`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The graph ambient of a window as a smooth space. -/
abbrev graphSpace (a b : ℕ) : SmoothSpace k :=
  ⟨graphAmbient ρ a b, smooth_graphAmbient ρ a b⟩

/-- The composition of graphs as a map of smooth spaces. -/
abbrev graphMult (a b c : ℕ) :
    (graphSpace ρ b c).prod (graphSpace ρ a b) ⟶ graphSpace ρ a c :=
  ⟨graphComp ρ a b c, smooth_graphComp ρ a b c⟩

variable [CharZero k] [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)

omit [CharZero k] [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Extensions of modules on pairs of composable graphs. -/
theorem hasExt_graphPairs (a b c : ℕ) : HasExt.{u} (SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b))) :=
  SheafOfModules.hasExt _

attribute [local instance 10000] hasExt_graphPairs

/-- The classes of three windows: the families graded by codimension along the composition. -/
def windowKinds {a b c : ℕ} (Z : (windowModules ρ P a c).FullSubcategory)
    (Y : (windowModules ρ P b c).FullSubcategory) (Y' : (windowModules ρ P a b).FullSubcategory) :
    AddSubgroup (∀ n, Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((moduleWindowLift ρ P a c).obj Z))
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y')) n) :=
  codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
    ((moduleWindowLift ρ P a c).obj Z)
    (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
      ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y'))

variable {ρ P} {a b c : ℕ}

/-- Membership in the kinds, unfolded. -/
theorem mem_windowKinds_iff {Z : (windowModules ρ P a c).FullSubcategory}
    {Y : (windowModules ρ P b c).FullSubcategory} {Y' : (windowModules ρ P a b).FullSubcategory}
    {x} : x ∈ windowKinds ρ P Z Y Y' ↔ x ∈ codimensionClasses (graphComp ρ a b c)
      (jetsDimension k H (2 * b)) ((moduleWindowLift ρ P a c).obj Z)
        (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj
          ((moduleWindowLift ρ P b c).obj Y)).obj ((moduleWindowLift ρ P a b).obj Y')) := Iff.rfl

/-- The kinds are even. -/
theorem isEven_of_mem_windowKinds {Z : (windowModules ρ P a c).FullSubcategory}
    {Y : (windowModules ρ P b c).FullSubcategory} {Y' : (windowModules ρ P a b).FullSubcategory}
    {x} (hx : x ∈ windowKinds ρ P Z Y Y') : IsEven x :=
  have := smooth_graphAmbient ρ a c
  isEven_of_mem_codimensionClasses_graphComp ρ a b c b (mem_windowKinds_iff.1 hx)

end SatakePackage.LanglandsSatake

end
