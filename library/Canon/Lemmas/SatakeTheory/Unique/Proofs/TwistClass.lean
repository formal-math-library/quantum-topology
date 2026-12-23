import Canon.Lemmas.SatakeTheory.Unique.KeptValues
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CurveClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TwistAction

/-!
# The values of Satake maps on twisted representations

Let the twist by `τ` multiply the sheaf of a representation by the pullback of a crystal on the
curve.  Then a map that preserves values and is the identity on tuples takes the twist of the object
over one step that the representation gives to the product of its value with this crystal.

## Main results

* `SatakeTheory.crystalClass_twist`: the class of the value.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

open LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG BZ : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
  {τ : LanglandsStatement.schemeDeRham X ⟶ BZ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

include hH hA in
/-- **The value on a twisted representation** is the product of the value on the representation with
the pullback of a crystal on the curve. -/
theorem crystalClass_twist (hη : IsClassifyingStack k Hd η)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
      S) (hS' : IsIdentityOnTuples S) {V : FDComod.{u, u} k Hd} {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero V) c) {v : (representationFamily X BG) _⦋0⦌}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
    (hl : ∀ {Y : Prestack k} (b : Y ⟶ BG) (x : Y ⟶ LanglandsStatement.schemeDeRham X),
      pullbackClass (prod.lift b (x ≫ τ) ≫ centralActionMap m) c =
        pullbackClass x l * pullbackClass b c)
    (hy : (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1})) (S.app _ v)) =
        FactorisationOperad.single (FactorisationColour.whole 0 true))
    (hz : (twistedIndex k H X).obj (HomotopyCategory.mk
      (V := (truncation 2).obj (automorphicFamily k H X : SSet.{u + 1}))
        (S.app _ ((representationFamily.twist X m τ).app _ v))) =
        FactorisationOperad.single (FactorisationColour.whole 0 true)) :
    crystalClass hL hz (alone _) =
      pullbackClass (kindCurve hL true) l * crystalClass hL hy (alone _) := by
  have := quasicategory_moduleBase k
  have hq := isCoCartesianFibration_representationFamily X BG
  have := hq.1
  have : Quasicategory (representationFamily X BG) :=
    quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : Quasicategory (automorphicFamily k H X : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryPoint X (⟨0⟩ : Labels.{u} 0)) l)
  have h := (isAction_twist hη hc hv hl hM).map (keepsAt_of_preservesValuesAndColimits hq hA hS)
  exact (isAction_iff hL hH hA (h.obj_eq 0) (crystalClass_crystalColour hL hS' hM _) hy hz).1 h

end SatakeTheory

end
