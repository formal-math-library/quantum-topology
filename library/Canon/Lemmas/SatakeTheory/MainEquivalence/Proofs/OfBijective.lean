import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.OfCompactObjects
import Canon.Lemmas.SatakeTheory.MainEquivalence.StableEquivalence

/-!
# The geometric Langlands equivalence from maps between compact objects

The coarse Langlands functor restricts to an equivalence from the compact half-twisted crystals to
the coherent sheaves with support in `N` as soon as it does so on homotopy categories.  What is left
of the equivalence is thus a statement about graded groups of maps: full faithfulness on compact
objects, and which sheaves they are sent to.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.6.

## Main results

* `SatakeTheory.exists_langlandsEquivalence_of_bijective`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory
open scoped Cardinal
open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Hd : Type u}
  [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

/-- **The equivalence from maps between compact objects.**  Let a colimit-preserving Langlands
functor be bijective on maps between compact objects, up to homotopy, and let its values on them be
the coherent sheaves with support in `N`, up to isomorphism.  Then there is an equivalence with an
Ind-completion of these sheaves that is a Langlands functor over quasi-coherent sheaves. -/
theorem exists_langlandsEquivalence_of_bijective (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (N : Prestack.SupportCondition (localSystems X BG))
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hcL : HasLanglandsLaws η S coeff c)
    (h₁ : ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x →
      c.app _ x ∈ (Prestack.supportedCoherent (localSystems X BG) N).obj (op ⦋0⦌))
    (h₂ : ∀ x y, SSet.IsCardinalCompact.{u} ℵ₀ x → SSet.IsCardinalCompact.{u} ℵ₀ y →
      Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (Prestack.isStableCategory_qcoh (localSystems X BG)) c).map :
          (SSet.hoObj x ⟶ SSet.hoObj y) → _))
    (h₃ : ∀ M ∈ (Prestack.supportedCoherent (localSystems X BG) N).obj (op ⦋0⦌),
      ∃ x, SSet.IsCardinalCompact.{u} ℵ₀ x ∧
        Nonempty ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (Prestack.isStableCategory_qcoh (localSystems X BG)) c).obj (SSet.hoObj x) ≅
            SSet.hoObj M)) :
    ∃ (I : SSet.{u + 1})
      (j : (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶ I)
      (Ψ : I ⟶ Prestack.QCoh (localSystems X BG)) (E : (halfTwisted L : SSet.{u + 1}) ⟶ I),
      IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
        AreEquivalentFunctors (j ≫ Ψ)
          (Prestack.supportedCoherent (localSystems X BG) N).ι ∧
        InfinityCat.IsEquivalence E ∧ HasLanglandsLaws η S coeff (E ≫ Ψ :) := by
  have hS := isStableCategory_halfTwisted L
  have hA := Prestack.isStableCategory_qcoh (localSystems X BG)
  have := hS.quasicategory
  have := hA.quasicategory
  have hco : Limits.HasCoproducts.{u} (SSet.hoFunctor.obj (halfTwisted L : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have : Limits.HasCoproducts.{u} (StableHomotopy hS) := hco
  obtain ⟨f, hf, hfe⟩ := StableHomotopy.exists_isEquivalence_fullSubcomplex (hC := hS) (hD := hA)
    (factorsFiniteSums.{u} (StableHomotopy hS)) (c := c)
    ((isRightExact_iff_isColimitCocone _).2 fun K _ h x hh =>
      (preservesSmallColimits_iff _).1 hc K (fun _ => inferInstance) h x hh)
    (P := {x | SSet.IsCardinalCompact.{u} ℵ₀ x})
    (fun x => by
      let := hoPreadditive hS
      let := suspensionHasShift hS
      have := hS.quasicategory
      have := hasZeroObject_hoFunctor hS.exists_zero
      have := additive_shiftFunctor_hoFunctor hS
      let := cofiberPretriangulated hS (suspensionShiftIso hS)
      exact isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hS
        (isCocomplete_halfTwisted L) x)
    (fun x hx => (vertex_mem_fullSubcomplex_iff _).1 (h₁ x hx)) (fun x hx y hy => h₂ x y hx hy)
    (fun M hM => h₃ M ((vertex_mem_fullSubcomplex_iff _).2 hM))
  exact exists_langlandsEquivalence_of_compactObjects
    (LanglandsSpectral.isArtinStack_localSystems X hGd BG η hη)
    (LanglandsSpectral.isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1.2.1 N
    (by
      have := (SpectralFibration.isCoCartesianFibration_spectralFamily X BG).1
      exact quasicategory_fibre _ _)
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL) hc hcL (fun x => Iff.rfl) hf hfe

end SatakeTheory

end
