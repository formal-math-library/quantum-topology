import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.SectionImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# Langlands functors and ratios of determinant lines

A Langlands functor is the value, on modules without labels, of a map from the family over the
sources of a Satake map to the spectral family. The first family depends on a choice, the ratio of
determinant lines. A Langlands functor comes from a map of families for every choice of the ratio.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main result

* `SatakeTheory.CoarseFunctor.exists_plainMap_of_isDetRatio`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **A Langlands functor comes from a map of families for every ratio.** -/
theorem exists_plainMap_of_isDetRatio (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) (hcoeff : IsCompactlyCorepresented coeff)
    (hc : HasLanglandsLaws η S coeff c)
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι) :
    ∃ (Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG))
      (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S)),
      (∀ e, IsCoCartesianEdge (plainProj (satakeFamily.proj hχ S)) e →
        IsCoCartesianEdge (plainProj (spectralFamily.proj X BG)) (Φ.app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s)) ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (Φ ≫ pullback.fst _ _ ≫ spectralFamily.keepColours X BG)
        (pullback.fst _ _ ≫ pullback.snd _ S) ∧
      AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ j) := by
  obtain ⟨A, Ψ, hA, hΨ, hΨc⟩ := hcoeff
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨hC, hC'⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hr := isCoCartesianFibration_representationFamily X BG
  have hP := isCoCartesianFibration_satakeFamily hχ hS.1 (hC' L χ hχ) hC hF
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hB' : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (IsPullback.of_hasPullback _ _) hB
  have := hB'.1
  -- the sections of colours of half-twisted crystals and of sheaves on local systems
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X BG))
  obtain ⟨x₀⟩ := nonempty_curvePoint X
  obtain ⟨YB, hff, hV⟩ := exists_structureSheafOrbit x₀ hη hLS hO hj
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A)
  have hYA := fun e he => isCoCartesianEdge_map_satakeFamily (e := e) hG hGd hη hLS hS hi hA YA he
  have hYB := fun e he => isCoCartesianEdge_map_spectralFamily (e := e) hη hGd hLS hV he
  have hcA {n : ℕ} {T : LabelledOperator.{u + 1}}
      (hT : LabelledOperator.proj.obj T = PlainOperator.moduleObject n) :=
    preservesSmallColimits_adjoint_satakeFamily hG hGd hη hLS hS.1 hS.2.1 hi hA YA
      (fun e _ hO N => isAction_of_sheafClass_eq_one (hC' L χ hχ) hC hG hS hF e N hO) hT
  -- the Langlands functor compares them
  obtain ⟨χ', hχ', i', hi', h'⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA hc hje hj hO YB hV
  obtain ⟨YA'⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ' hGd hη hS.1 (i'.app _ A)
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  have h := (equivalent_sections_of_isDetRatio hG hS.1 hi hi' YA YA').trans (h' YA')
  obtain ⟨Φ, hΦ, hΦY, hΦe⟩ := YA.toColourEmbedding.exists_comparison YB.toColourEmbedding hr hB' hYB
    hff (map_mem_fibrewiseImage_satakeFamily hG hη hLS hS hi
      (fun n => generatesUnderColimits_twistedExteriorCrystals hG L _) YA.toColourEmbedding
      YB.toColourEmbedding hYA hYB hcA hff hV fun F => by
        obtain ⟨e, he⟩ := h.symm.exists_edge F
        exact (ColourEmbedding.map_mem_fibrewiseImage_iff hr _).2 ⟨_, e, he⟩)
  have hΦc := fun e he => hΦe e (hYA e he)
  refine ⟨Φ, hΦ, hΦc, preservesSmallColimits_fibreMap (hC' L χ hχ) hS.1 hC hF YA.toColourEmbedding
    YB.toColourEmbedding hΦ hΦc hΦY (fun _ => hff _) fun _ =>
      hasParts_of_adjoint hη hLS _ _ hcA hV, ?_, ?_⟩
  · exact ColourEmbedding.areNaturallyEquivalentOver_colours hr
      (plainPart_colours (satakeFamily_colours_proj hχ hS.1))
      (plainPart_colours (spectralFamily.keepColours_proj X BG))
      (isCoCartesianEdge_plainPart_colours hP
        (isCoCartesianEdge_satakeFamily_colours hχ hS.1 (hC' L χ hχ) hC hF))
      (isCoCartesianEdge_plainPart_colours hB (isCoCartesianEdge_spectralFamily_keepColours X BG))
      YA.toColourEmbedding YB.toColourEmbedding hΦY
  · exact areNaturallyEquivalent_of_isFullyFaithful (hff _) (((hΦY.fibreMap
      (hF := by rw [Category.assoc, YB.map_proj, hΦ]) (hG := YA.map_proj)
      (nerveEquiv.symm (PlainOperator.moduleObject 0))).comp_left i).trans h)

end SatakeTheory.CoarseFunctor

end
