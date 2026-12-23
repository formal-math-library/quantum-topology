import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.TwistedMaps
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.KeepIsofibration
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.MovedScalars
import Canon.Lemmas.SatakeTheory.Tori.Scalars.FullTransports
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.RepresentationPieces
import Canon.Lemmas.SatakeTheory.Tori.StrictStructure

/-!
# Colours of the objects whose scalars are colours

Let the scalars of the objects of the automorphic family be moved to their colours, as constant
sheaves on the curve.  A Satake map gives the new colours if it gives the old ones, as it is the
identity on sheaves on the curve.  So the objects may be changed to have these colours strictly.

## Main results

* `SatakeTheory.Tori.areNaturallyEquivalentOver_moved`: the colours of the moved objects.
* `SatakeTheory.Tori.exists_map_of_moved`: the moved objects with strict colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hSt : IsIdentityOnTuples S)
  {m : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    (globalAutomorphicFamily χ hχ : SSet.{u + 1})}
  (hm : MovesScalars m) {v : satakeFamily hχ S ⟶ representationFamily X BG}

include hH hS in
/-- Satake maps keep coCartesian edges among all sheaves on the local Hecke spaces. -/
theorem isCoCartesianEdge_representation_ι (e : (representationFamily X BG) _⦋1⦌)
    (he : IsCoCartesianEdge (representationFamily.proj X BG) e) :
    IsCoCartesianEdge (localProjection k H X) ((S ≫ (automorphicFamily k H X).ι).app _ e) :=
  have hq : IsCoCartesianFibration (localProjection k H X) :=
    isCoCartesianFibration_localHeckeSheaves hH
  isCoCartesianEdge_of_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
    ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
      (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)) _).2
      (isLocallyCoCartesianEdge_map_representation hS e he))

include hH hS hSt hm in
/-- **The colours of moved objects** are the images of representations with the given colours and
constant scalars. -/
theorem areNaturallyEquivalentOver_moved
    (hv : v ≫ representationFamily.proj X BG = satakeFamily.proj hχ S ≫ nerveMap coloursWithBase)
    (h₀ : IsTransportOf (representationFamily.proj X BG) forgetBase (satakeFamily.proj hχ S) v
      (pullback.snd _ S))
    (h₁ : IsTransportOf (representationFamily.proj X BG) dropColours (satakeFamily.proj hχ S) v
      ((pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ≫
        constantRepresentations X BG)) :
    AreNaturallyEquivalentOver (localProjection k H X) (v ≫ S ≫ (automorphicFamily k H X).ι)
      (pullback.fst _ S ≫ m ≫ (globalAutomorphicFamily χ hχ).ι ≫
        globalHeckeSheaves.keepColours χ hχ) := by
  have hq : IsCoCartesianFibration (localProjection k H X) :=
    isCoCartesianFibration_localHeckeSheaves hH
  have := hq.1
  let f := pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S
  let E : Fin 2 → (satakeFamily hχ S ⟶ localHeckeSheaves k H X) :=
    ![f ≫ globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι,
      f ≫ globalAutomorphicFamily.keepScalars χ hχ ≫ constantTuples X ≫ automorphicPullback H X]
  have hp : (S ≫ (automorphicFamily k H X).ι) ≫ localProjection k H X =
    representationFamily.proj X BG := (Category.assoc _ _ _).trans hS.choose
  have hc := isCoCartesianEdge_representation_ι hH hS
  have e₀ : pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S ≫ S ≫
      (automorphicFamily k H X).ι = E 0 := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
    rfl
  have e₁ : ((f ≫ globalAutomorphicFamily.keepScalars χ hχ) ≫ constantRepresentations X BG) ≫ S ≫
      (automorphicFamily k H X).ι = E 1 := by
    change _ = f ≫ _ ≫ constantTuples X ≫ automorphicPullback H X
    rw [← hSt, constantRepresentations]
    simp only [Category.assoc]
  have hk : ((globalAutomorphicFamily χ hχ).ι ≫ globalHeckeSheaves.keepColours χ hχ) ≫
    localProjection k H X = globalAutomorphicFamily.proj χ hχ ≫ nerveMap algebraPart := rfl
  refine areNaturallyEquivalentOver_of_splitsFibre hq (fun Y => splitsFibre_keepPiece Y hq
    (hasSheafTuples_localHeckeSheaves hH).splitsFibre) (t := satakeFamily.proj hχ S)
    ((Category.assoc _ _ _).trans ((v ≫= hp).trans hv)) ?_ (e := E) (e' := E)
    (Fin.forall_fin_two.2 ⟨e₀ ▸ h₀.comp_over hp hc, e₁ ▸ h₁.comp_over hp hc⟩)
    (Fin.forall_fin_two.2 ⟨hm.isTransportOf_forgetBase.comp_left f,
      hm.isTransportOf_dropColours.comp_left f⟩)
      fun i => CatTransfer.areNaturallyEquivalentOver_rfl _
  exact (Category.assoc _ _ _).trans ((f ≫= ((Category.assoc _ _ _).trans
    ((m ≫= hk).trans ((Category.assoc _ _ _).symm.trans (hm.proj =≫ _))))).trans rfl)

include hH hS hSt hm in
/-- **Moved objects with strict colours**: the map to all sheaves gives one of the sources to the
automorphic family with the given representations as colours. -/
theorem exists_map_of_moved
    (hv : v ≫ representationFamily.proj X BG = satakeFamily.proj hχ S ≫ nerveMap coloursWithBase)
    (h₀ : IsTransportOf (representationFamily.proj X BG) forgetBase (satakeFamily.proj hχ S) v
      (pullback.snd _ S))
    (h₁ : IsTransportOf (representationFamily.proj X BG) dropColours (satakeFamily.proj hχ S) v
      ((pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ≫
        constantRepresentations X BG)) :
    ∃ b : satakeFamily hχ S ⟶ globalAutomorphicFamily χ hχ,
      AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ hχ) (pullback.fst _ S ≫ m) b ∧
      b ≫ globalAutomorphicFamily.keepColours χ hχ = v ≫ S := by
  have hq : IsCoCartesianFibration (localProjection k H X) :=
    isCoCartesianFibration_localHeckeSheaves hH
  have := hq.1
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hH
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hlocal hA).1
  let f := pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S
  have hav : AreNaturallyEquivalentOver (automorphicFamily.proj k H X)
      ((f ≫ m) ≫ globalAutomorphicFamily.keepColours χ hχ) (v ≫ S) := by
    refine areNaturallyEquivalentOver_fullSubfamily (q := localProjection k H X) ?_
    have e : ((f ≫ m) ≫ globalAutomorphicFamily.keepColours χ hχ) ≫ (automorphicFamily k H X).ι =
        f ≫ m ≫ (globalAutomorphicFamily χ hχ).ι ≫ globalHeckeSheaves.keepColours χ hχ :=
      (Category.assoc _ _ _).trans (Category.assoc _ _ _)
    exact e ▸ CatTransfer.areNaturallyEquivalentOver_symm hq
      (areNaturallyEquivalentOver_moved hH hS hSt hm hv h₀ h₁)
  obtain ⟨b, hb, -, hbc⟩ := exists_strict_structure (globalAutomorphicFamily.keepColours_proj χ hχ)
    (isIsofibration_keepColours hχ (hglobal L χ hχ) hlocal hA) _ hav
  exact ⟨b, hb, hbc⟩

end SatakeTheory.Tori
