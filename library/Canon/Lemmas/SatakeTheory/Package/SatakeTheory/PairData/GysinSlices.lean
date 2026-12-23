import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapFamilies
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.SliceReading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.UnitClasses

/-!
# Gysin maps at the origin from the functions of the system

The Gysin map of the slice of a level at the origin stays bijective on holonomic modules when the
functions of the window of level zero are read as those of the point of the system.

## Main results

* `SatakeTheory.bijective_gysinClass_sliceUnitClass`
* `SatakeTheory.bijective_gysinClass_bottomUnit`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake

open scoped Polynomial

open Polynomial (X C)

namespace SatakePackage.SatakeTheory

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts

section Slice

variable {k : Type u} [Field k] [CharZero k] {Z T : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth T.hom] (p : Z ⟶ T) (s : Γ(Z.left, ⊤)) [(sliceImage p s).Additive]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  {O : SheafOfModules.{u} (differentialOperatorSheaf T)} (f : structureModule T ≅ O)

/-- The Gysin map of a slice stays bijective when its functions are read in another module. -/
theorem bijective_gysinClass_sliceUnitClass {M : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {m : ℕ} (h : Function.Bijective (gysinClass (sliceImage p s) (sliceClass p s)
      (N := M) (m := m) rfl)) :
    Function.Bijective (gysinClass (sliceImage p s) (sliceUnitClass p s f)
      (N := M) (m := m) rfl) :=
  bijective_gysinClass_of_precomp (sliceImage p s) (sliceUnitClass p s f) (sliceClass p s) (𝟙 _)
    f.hom (Ext.mk₀_id_comp _).symm rfl h

end Slice

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (b : ℕ)
  [(sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]

/-- **The Gysin maps at the origin** out of the functions of the point of the system. -/
theorem bijective_gysinClass_bottomUnit
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (hM : IsHolonomicDModule M) (m : ℕ) : Function.Bijective (gysinClass
      (sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))
      (sliceUnitClass (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) (bottomUnitIso ρ b))
      (N := M) (m := m) rfl) :=
  bijective_gysinClass_sliceUnitClass (prod.fst ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) (bottomUnitIso ρ b)
    (bijective_gysinClass_originSlice ρ b hM m)

end SatakePackage.SatakeTheory

end
