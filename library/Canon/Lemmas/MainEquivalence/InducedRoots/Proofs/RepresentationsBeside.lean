import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValueComparisons
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.AloneModules
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.IdleInducedReadings
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationReadings
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ColouredCrystals

/-!
# Representations beside modules

Representations of the dual group act on modules.  At all objects that a functor carries to chains
they are read beside the modules as pairs of both.

## Main results

* `SatakeTheory.MainEquivalence.readsPair_satakeReadings`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.ModuleOperation (modulePosition)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) (hH : IsReductive k H)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

include hH in
/-- **Representations beside modules** are read as such, at objects that a functor carries to
chains. -/
theorem readsPair_satakeReadings {z : RepresentationsAlone hχ S} {C M W}
    (w : ColourBeside _ _ _ C M W) :
    ReadsPair (satakeReadings hS hG hL hA hlift hfac hF) moduleOutputs
      (PlainOperator.toHecke.map C.base.toModule) (modulePosition C.base.operator)
      (modulePosition (PlainOperator.moduleObject.{u + 1} C.base.size).operator) (w.toColour z)
      w.toModule where
  isHomLift_left :=
    have := w.isHomLift_toColour z
    isHomLift_map_comp _ _ (𝟙 C.base) (w.toColour z)
  isHomLift_right :=
    have := w.isStronglyCocartesian_toModule
    isHomLift_map_comp _ _ C.base.toModule w.toModule
  isIso {ρ} _ {j} hj u h h' := by
    refine isIso_read_satakeReadings hS hG hL hA hF (fun s => ?_) (w.isIso_map_toColour z) _ _ _
    have hs : (PartTuple.ofSet _ {j}).position s = j := PartTuple.position_mem_ofSet s
    exact exists_keptPosition_eq _ (hs.trans_ne hj)
  eq_of_map_eq _ u := (isZeroTuple_read_alone (hlift := hlift) (hfac := hfac) hS hG hL hA hF hH z
    u).eq_of_map_eq
  isStronglyCocartesian h h' := by
    have hf : IsIdle (mapOperation (PlainOperator.toHecke.map C.base.toModule)) :=
      Set.eq_empty_of_forall_notMem fun _ h => nomatch h.1
    exact isStronglyCocartesian_ofFamily hG hF hA hH hf ((keepsLifts_satakeValues hχ hS hG hL
      hA).isStronglyCocartesian w.isStronglyCocartesian_toModule) _ _ _

end SatakeTheory.MainEquivalence

end
