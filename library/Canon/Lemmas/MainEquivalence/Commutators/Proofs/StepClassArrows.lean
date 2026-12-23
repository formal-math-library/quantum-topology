import Canon.Lemmas.MainEquivalence.Commutators.Proofs.StepClasses

/-!
# Crystals of the classes of the relative determinants

A map of Hecke colours whose image is multiplication with a class of the relative determinants is
such a multiplication on the crystals of the colours themselves.

## Main result

* `SatakeTheory.MainEquivalence.IsStepClassMap.exists_arrow_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory.CoarseFunctor Simplicial
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] RK1.hasShift_hoSheaves quasicategory_dgAlgebra

/-- Isomorphisms of the ends of a map give isomorphisms of its images. -/
def mapArrowIso {A B : Type*} [Category* A] [Category* B] (Q : A ⥤ B) {a b a' b' : A} (i : a ≅ a')
    (j : b ≅ b') (r : a ⟶ b) : Arrow.mk (Q.map r) ≅ Arrow.mk (Q.map (i.homCongr j r)) :=
  Q.mapArrow.mapIso (Arrow.isoMk (f := Arrow.mk r) (g := Arrow.mk (i.homCongr j r)) i j (by simp))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  [InnerFibration (automorphicFamily.proj k H X)]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {hG : HopfAlgebra.IsReductive k H}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S)}
  {C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {A B : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  {a : (toSheafColours _).obj C ≅ A} {b : (toSheafColours _).obj C' ≅ B}
  {r : (hoSatake hG hS 0).obj C ⟶ (hoSatake hG hS 0).obj C'}

/-- **The crystals of a class** of the relative determinants. -/
theorem IsStepClassMap.exists_arrow_iso (h : IsStepClassMap hL hG hΦ (hoSatakeHom hG hS hΦ a b r)) :
    ∃ (L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) (_ : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
      (c : unitSheaf (linePrestack k).deRham ⟶
        (LanglandsSpectral.hoPullback (toPoint (linePrestack k).deRham)).obj L) (M : _),
      Nonempty (Arrow.mk ((hoToFiber X hG 0 ⋙ colourCrystals hL hG (wholeObj.{u} 0)
        (0 : Fin 1)).map r) ≅ Arrow.mk (((stepLine hL hG).lineOperator c).app M)) := by
  obtain ⟨L, i, c, ⟨e⟩⟩ := h
  exact ⟨L, i, c, _, ⟨mapArrowIso (colourCrystals hL hG (wholeObj.{u} 0) (0 : Fin 1))
    (heckeImageIso hG hS hΦ a) (heckeImageIso hG hS hΦ b) _ ≪≫ e⟩⟩

end SatakeTheory.MainEquivalence

end
