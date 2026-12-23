/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SliceFibre
import Canon.Lemmas.SatakeTheory.PairData.Fibres

/-!
# Classes of slices with the functions read in another module

The class of a slice starts from the functions.  On the windows of level zero these are compared
with the functions of the point of the system of smooth spaces.

## Main definitions

* `SatakeTheory.sliceUnitClass`: the class of a slice with the functions read in another module.
* `SatakeTheory.bottomUnitIso`: the functions of a window of level zero as those of the point.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_graphAmbient

section Unit

variable {k : Type u} [Field k] [CharZero k] {Z T : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth T.hom] (p : Z ⟶ T) (s : Γ(Z.left, ⊤))
  {O : SheafOfModules.{u} (differentialOperatorSheaf T)} (f : structureModule T ≅ O)

/-- The class of a slice out of the functions, into the slice of a module isomorphic to them. -/
def sliceUnitClass : Ext (structureModule Z) ((sliceImage p s).obj O) 1 :=
  (sliceClass p s).comp (Ext.mk₀ ((sliceImage p s).map f.hom)) (add_zero 1)

/-- It is the class of the slice followed by the isomorphism. -/
theorem sliceUnitClass_eq : sliceUnitClass p s f =
    (sliceClass p s).comp (Ext.mk₀ ((sliceImage p s).map f.hom)) (add_zero 1) :=
  rfl

end Unit

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The functions of a window of level zero as those of the point of the system. -/
def bottomUnitIso (b : ℕ) : structureModule (graphAmbient ρ 0 b) ≅
    ((smoothPullbackSystem k).pull
      ((systemPoints k).terminal.from (windowSpace ρ 0 b))).obj (systemPoints k).O :=
  pointUnitIso (windowSpace ρ 0 b)

end SatakeTheory

end
