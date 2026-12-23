import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.OrbitCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.OrbitEdges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SectionImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SpectralEdges
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SystemSections

/-!
# Existence of the coarse Langlands functor

Let a compact half-twisted crystal on the stack of bundles corepresent a coefficient.  The crystal
turns every half-twisted crystal into sections of colours, and the trivial local system embeds the
sheaves on local systems in the same sections.  The sections of half-twisted crystals come from
local systems, which defines a functor.  It intertwines Hecke functors with evaluations and has the
coefficient as its global sections.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_hasLanglandsLawsFor`: existence for every ratio of relative
  determinants.
* `SatakeTheory.CoarseFunctor.exists_hasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral
  ClassicalLanglands LanglandsTheory SatakeTheory.Tori
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **A Langlands functor exists** for every coefficient that a compact object corepresents and
every ratio of relative determinants. -/
theorem exists_hasLanglandsLawsFor (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff) {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ) :
    ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
      SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLawsFor η S hχ coeff c := by
  obtain ⟨A, Ψ, hA, hT, hR⟩ := hcoeff
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨hC, hC'⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  -- the sections of colours of half-twisted crystals
  obtain ⟨i, hi⟩ := exists_fromBunSheaves_plain (hχ := hχ) hS.1.choose
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A)
  -- the sections of colours of sheaves on local systems
  obtain ⟨x₀⟩ := nonempty_curvePoint X
  obtain ⟨t, ht⟩ := exists_isTransportOf (isCoCartesianFibration_representationFamily X BG)
    LabelledOperator.coloursIso.{u + 1}.hom (pullback.fst _ _) (pullback.snd _ _)
    (IsPullback.of_hasPullback (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours)).w
  obtain ⟨YB, hYB⟩ := exists_evaluationEmbedding x₀ ht.comp_eq ht
    (exists_rightAdjoint_evaluationOrbit x₀ ht.comp_eq ht hη hLS)
  have hV : HasRestrictionValues (fromTupleSheaves X BG) YB := fun {s m} l {E} hE {M} hM => by
    simpa only [hYB] using areNaturallyEquivalent_evaluationOrbit x₀ ht.comp_eq ht l hE hM
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  replace hj := hj.trans (by rw [← fromSheaves_eq])
  exact exists_hasLanglandsLawsFor_of_sections hG hη hLS hS hi
    (fun n => generatesUnderColimits_twistedExteriorCrystals hG L _) YA.toColourEmbedding YB
    (fun e he => isCoCartesianEdge_map_satakeFamily hG hGd hη hLS hS hi hA YA he)
    (fun e he => isCoCartesianEdge_map_spectralFamily hη hGd hLS hV he)
    (fun hT => preservesSmallColimits_adjoint_satakeFamily hG hGd hη hLS hS.1 hS.2.1 hi hA YA
      (fun e _ hO N => isAction_of_sheafClass_eq_one (hC' L χ hχ) hC hG hS hF e N hO) hT)
    (isFullyFaithful_evaluationEmbedding x₀ (isEquivalenceOver_coloursLast ht.comp_eq ht) YB
      hYB.symm hη hLS) hV
    (map_mem_fibrewiseImage_halfTwisted hG hGd hη hχ.isDetLine hLS hS hi hA ht.comp_eq ht x₀ YA YB
      hYB)
    hje hj fun Φ hΦ hY _ _ c hc =>
      isRightAdjointOn_of_orbits hG hGd hη hLS hS hT hR hi YA hj YB hV hΦ hY hc

/-- **A Langlands functor exists** for every coefficient that a compact object corepresents. -/
theorem exists_hasLanglandsLaws (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff : IsCompactlyCorepresented coeff) :
    ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
      SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLaws η S coeff c := by
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨c, hc, h⟩ := exists_hasLanglandsLawsFor hG hGd hη hS hcoeff hχ
  exact ⟨c, hc, χ, hχ, h⟩

end SatakeTheory.CoarseFunctor

end
