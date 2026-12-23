import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.CompactValues
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.OfBijective

/-!
# The geometric Langlands equivalence from retracts of values

The coarse Langlands functor lifts to an equivalence with the ind-coherent sheaves with support in
`N` as soon as it is fully faithful on compact objects and its values at them are coherent with
support in `N` and have all such sheaves as retracts.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.6.

## Main results

* `SatakeTheory.exists_langlandsEquivalence_of_retracts`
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

/-- **The equivalence from retracts of values.**  Let a colimit-preserving Langlands functor be
bijective on maps to compact objects, up to homotopy.  Let its values at them be coherent with
support in `N`, and let each such sheaf be a retract of one of these values.  Then there is an
equivalence with an Ind-completion of these sheaves that is a Langlands functor over quasi-coherent
sheaves. -/
theorem exists_langlandsEquivalence_of_retracts (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (N : Prestack.SupportCondition (localSystems X BG))
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hcL : HasLanglandsLaws η S coeff c)
    (hF : ∀ F, factorsFiniteSums.{u} (StableHomotopy (isStableCategory_halfTwisted L)) F →
      ∀ G, Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (Prestack.isStableCategory_qcoh (localSystems X BG)) c).map : (G ⟶ F) → _))
    (hN : ∀ F, SSet.IsCardinalCompact.{u} ℵ₀ F →
      c.app _ F ∈ (Prestack.supportedCoherent (localSystems X BG) N).obj (op ⦋0⦌))
    (hM : ∀ M ∈ (Prestack.supportedCoherent (localSystems X BG) N).obj (op ⦋0⦌),
      ∃ F, factorsFiniteSums.{u} (StableHomotopy (isStableCategory_halfTwisted L)) F ∧
        Nonempty (Retract (SSet.hoObj M) ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (Prestack.isStableCategory_qcoh (localSystems X BG)) c).obj F))) :
    ∃ (I : SSet.{u + 1})
      (j : (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶ I)
      (Ψ : I ⟶ Prestack.QCoh (localSystems X BG)) (E : (halfTwisted L : SSet.{u + 1}) ⟶ I),
      IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
        AreEquivalentFunctors (j ≫ Ψ)
          (Prestack.supportedCoherent (localSystems X BG) N).ι ∧
        InfinityCat.IsEquivalence E ∧ HasLanglandsLaws η S coeff (E ≫ Ψ :) := by
  have hCc := isCocomplete_halfTwisted L
  have h := CoarseFunctor.Vanishing.factorsFiniteSums_iff_isCardinalCompact (hC :=
    isStableCategory_halfTwisted L) hCc
  refine exists_langlandsEquivalence_of_bijective hG hGd hη hL N hc hcL hN
    (fun x y _ hy => hF _ ((h ⟨⟨y⟩⟩).2 hy) (SSet.hoObj x)) fun M hM' => ?_
  obtain ⟨K, hK, ⟨r⟩⟩ := hM M hM'
  exact MainEquivalence.exists_isCardinalCompact_iso hCc ((h K).1 hK) (hF K hK K) r

end SatakeTheory

end
