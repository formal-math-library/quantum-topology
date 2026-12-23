import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.OrbitAdjointColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.BunGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.BundleArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.KeptColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ActionColimits

/-!
# CoCartesian edges of the family over the sources of a Satake map

Let the family over the sources of a Satake map be embedded in the sections of colours by the orbit
of a compact half-twisted crystal on the stack of bundles.  The universal colours keep coCartesian
edges along cartesian arrows, so the embedding keeps all coCartesian edges.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.keeps_satakeFamily`: universal colours.
* `SatakeTheory.CoarseFunctor.isCoCartesianEdge_map_satakeFamily`: the embedding.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement LanglandsSpectral ClassicalLanglands LanglandsTheory
  SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

/-- A family of modules with new labels is an equivalence when it is one of modules. -/
theorem isEquivalence_of_relabelled {A K : SSet.{u}} {Q : A ⟶ nerve HeckeActionOperad.{u}}
    {T : LabelledOperator.{u}} {v' : K ⟶ fibre Q
      (nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))}
    (hv : IsEquivalence v')
    {v : K ⟶ fibre (pullback.snd (pullback.snd Q (nerveMap PlainOperator.toHecke))
      (nerveMap LabelledOperator.relabel)) (nerveEquiv.symm T)}
    (h : v ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ = v' ≫ (fibre _ _).ι) :
    IsEquivalence v := by
  obtain ⟨v₀, hv₀, h₀⟩ := exists_relabelled T hv
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback Q (nerveMap PlainOperator.toHecke))) (s := nerveEquiv.symm T)
    (v := nerveEquiv.symm (PlainOperator.toHecke.obj (LabelledOperator.relabel.obj T)))
    (ComposableArrows.ext₀ rfl)
  have hk : (v ≫ e.hom) ≫ (fibre _ _).ι = (v₀ ≫ e.hom) ≫ (fibre _ _).ι :=
    (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) he).trans ((h.trans h₀.symm).trans
      ((congrArg (v₀ ≫ ·) he).symm.trans (Category.assoc _ _ _).symm)))
  obtain rfl : v = v₀ := (cancel_mono e.hom).1 ((cancel_mono (fibre _ _).ι).1 hk)
  exact hv₀

section Satake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hH : HopfAlgebra.IsReductive k H) (hHd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hLS : (localSystems X BG).IsPerfectArtinStack)
  (hS : IsSatakeMap P Pd η S)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))

include hH hHd hη hLS hS hi hA

/-- **The universal colours of the family over the sources of a Satake map** keep coCartesian edges
along cartesian arrows. -/
theorem keeps_satakeFamily {T T' : LabelledOperator.{u + 1}} (f : T ⟶ T')
    (hf : LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f) :
    Y.Keeps f := by
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hH
  have hG := hG' L χ hχ
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS.1 hG hL hF
  have hcc := isCoCartesianEdge_satakeFamily_colours hχ hS.1 hG hL hF
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s) {O} (hO : sheafClass O = 1) N :=
    isAction_of_sheafClass_eq_one hG hL hH hS hF e N hO
  refine Y.isCoCartesianEdge_adjoint_of_actOn (.of_isPullback (.of_hasPullback _ _) hQ)
    (isCoCartesianFibration_representationFamily X BG)
    (plainPart_colours (satakeFamily_colours_proj hχ hS.1))
    (isCoCartesianEdge_plainPart_colours hQ hcc)
    (fun f hact hlabel => exists_value_satakeFamily hχ hS.1 hG hL hF f hact hlabel
      (plainPart_colours (satakeFamily_colours_proj hχ hS.1)))
    (exists_isEquivalence_lift_representations X BG) (fun m => ?_)
    (exists_edge_actOn_satakeFamily hS.1 hG hL hF hone) f hf
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq (isIso_fibreMap_of_card_eq_zero (hχ := hχ)
    (S := S) hS.1.choose (Y := HeckeActionOperad.moduleObject.{u + 1} (m + 1)) rfl)
      (isEquivalence_crystalsToFibre hG (m + 1))
  have := hD.1
  have := hD.2.1
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hG hL hF hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (HeckeUnit.actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hH hS hχ hG hL hF)
  exact keeps_actOn hη hHd hLS hQ hcc (fun f hf hact hlabel => identifiesFibre_satakeFamily hχ hS.1
      hG hL hF (identifiesFibre_forgetting hχ hG hL hF f hf hact hlabel)) hD
    (fun hg hb => ModuleFibre.preservesColimitsInEachVariable_satakeFamily hH hS.1 hG
      hD.preservesSmallColimits hg hb)
    (preservesSmallColimits_adjoint_satakeFamily hH hHd hη hLS hS.1 hS.2.1 hi hA Y hone rfl)
    (fun hten ht _ hP _ hO => isEquivalence_act_satakeFamily hH hS.1 hG hten hP ht
      (fun hg => carries_colourAction_of_isPair hS.1 hG hL hF hone
        (sheafClass_structureSheaf _) hg) (hO ▸ isUnit_one))
    (generatesUnderColimits_twistedExteriorCrystals hH L (Labels.{u} m))
    (fun hq hten hten' ht _ hP _ hJ _ hM => exists_keptValue_satakeFamily hH hHd hη hLS hS.1 hS.2.1
      hU hi hA Y hq (isCoCartesianFibration_representationFamily X BG) _ hten hten' ht hP hJ hG
      (isEquivalence_of_relabelled (T := labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) hD hM)
      ((congrArg (· ≫ pullback.fst _ S) hM).trans ((Category.assoc _ _ _).trans
        (((congrArg (D ≫ ·) (forgetSource_ι _)).symm.trans (Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ _) hD')))))

/-- **The embedding of the family over the sources of a Satake map** keeps coCartesian edges. -/
theorem isCoCartesianEdge_map_satakeFamily {e}
    (he : IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e) :
    IsCoCartesianEdge (SectionFamily.proj _ _) (Y.map.app _ e) :=
  Y.isCoCartesianEdge_map (isCoCartesianFibration_representationFamily X BG)
    (keeps_satakeFamily hH hHd hη hLS hS hi hA Y) he

end Satake

end SatakeTheory.CoarseFunctor
