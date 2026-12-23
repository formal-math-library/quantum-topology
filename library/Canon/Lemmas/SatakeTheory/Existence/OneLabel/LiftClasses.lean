import Canon.Lemmas.SatakeTheory.Existence.OneLabel.IntermediateClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LiftIntermediate

/-!
# Classes of the lifts to graphs of loops

The lift of a simple module of the Satake category to the graphs of loops is the intermediate
extension of the structure sheaf of an irreducible subvariety. So the functions have a non-zero
class with values in it.

## Main results

* `SatakeTheory.exists_ext_graphLift_ne_zero`: the class of the lift of a simple module.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsSatake LanglandsStatement

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {a b : ℕ}

/-- **The lift of a simple module has a non-zero class.** -/
theorem exists_ext_graphLift_ne_zero (hG : HopfAlgebra.IsReductive k H)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hA : windowModules ρ P a b A) (hS : IsSimpleDModule A) :
    ∃ (c : ℕ) (h : Ext.{u} (structureModule (graphAmbient ρ a b)) ((graphLift ρ a b).obj A) c),
      h ≠ 0 := by
  have hab : a ≤ b := hA.2.2.resolve_right fun h => by
    obtain ⟨h', hS⟩ := hS
    let B : DModule (ρ.latticeAmbient b k) := ⟨A, h'⟩
    exact Simple.not_isZero B
      (IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule _).ι B h)
  obtain ⟨hs, hsep, hqc⟩ := smoothSeparated_graphAmbient ρ a b
  obtain ⟨m, hm, hI⟩ := ρ.exists_isIntersectionCohomology_of_mono hG P (𝟙 A) hA.1 hS
  obtain ⟨h, hi⟩ := isIntermediateExtensionOfStructure_graphLift_schubertCell hG hab hA hm hI
  exact exists_ext_ne_zero_of_isIntermediateExtension
    ((graphLocus ρ a b).isClosed.isLocallyClosed.inter
      ((ρ.isLocallyClosed_schubertCell P m).preimage (graphLattice ρ a b).left.continuous)) hi h

end SatakeTheory

end
