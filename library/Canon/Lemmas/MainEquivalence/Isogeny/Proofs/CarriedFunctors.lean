import Canon.Lemmas.MainEquivalence.Isogeny.AloneSections
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneCrystals
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.AloneSpectralValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CarriedColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PlainMapOfRatio
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PlainMapSections
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedSatakeMap
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictionAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Langlands functors and restriction of colours

Let `r : W₂ ⟶ W₁` be a map of the classifying stacks of two dual groups, and `c₁`, `c₂` Langlands
functors of the two groups.  A functor `κ` of half-twisted crystals that carries the colours of `W₁`
and the coefficients of the Langlands functors takes `c₂`, followed by direct image along `r`, to
`c₁`: both functors have the same sections of colours of `W₁`, with new labels alone.

## Main results

* `SatakeTheory.MainEquivalence.equivalent_comp_directImage`
* `SatakeTheory.MainEquivalence.nonempty_iso_comp_directImage`: on homotopy categories.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory HopfAlgebra
  DerivedGeometry.Prestack SatakeTheory.Tori _root_.MainEquivalence SatakeTheory.CoarseFunctor
open LanglandsTheory.ModuleLabels (fromTupleSheaves)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Composites of maps of families keep coCartesian edges, small colimits, colours and modules. -/
theorem exists_comp_familyMaps [UnivLE.{u, w}] {B C E₁ E₂ E₃ R N₁ N₂ N₃ : SSet.{w}}
    {q₁ : E₁ ⟶ B} {q₂ : E₂ ⟶ B} {q₃ : E₃ ⟶ B} {r : R ⟶ C} (hr : IsCoCartesianFibration r)
    {col₁ : E₁ ⟶ R} {col₂ : E₂ ⟶ R} {col₃ : E₃ ⟶ R} {Ψ : E₁ ⟶ E₂} {hΨ : Ψ ≫ q₂ = q₁}
    {Φ : E₂ ⟶ E₃} {hΦ : Φ ≫ q₃ = q₂}
    (hcc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Ψ.app _ e))
    (hcc' : ∀ e, IsCoCartesianEdge q₂ e → IsCoCartesianEdge q₃ (Φ.app _ e))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Ψ hΨ s))
    (hcolim' : ∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ hΦ s))
    (hcol : AreNaturallyEquivalentOver r (Ψ ≫ col₂) col₁)
    (hcol' : AreNaturallyEquivalentOver r (Φ ≫ col₃) col₂) {b : B _⦋0⦌} {i₁ : N₁ ⟶ fibre q₁ b}
    {i₂ : N₂ ⟶ fibre q₂ b} {i₃ : N₃ ⟶ fibre q₃ b} [Quasicategory (fibre q₃ b : SSet.{w})]
    {p : N₁ ⟶ N₂} {c : N₂ ⟶ N₃}
    (h : AreNaturallyEquivalent (i₁ ≫ fibreMap Ψ hΨ b) (p ≫ i₂))
    (h' : AreNaturallyEquivalent (i₂ ≫ fibreMap Φ hΦ b) (c ≫ i₃)) :
    ∃ hp : (Ψ ≫ Φ) ≫ q₃ = q₁, (∀ e, IsCoCartesianEdge q₁ e →
        IsCoCartesianEdge q₃ ((Ψ ≫ Φ).app _ e)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (fibreMap (Ψ ≫ Φ) hp s)) ∧
      AreNaturallyEquivalentOver r ((Ψ ≫ Φ) ≫ col₃) col₁ ∧
      AreNaturallyEquivalent (i₁ ≫ fibreMap (Ψ ≫ Φ) hp b) ((p ≫ c) ≫ i₃) := by
  have hp : (Ψ ≫ Φ) ≫ q₃ = q₁ := by rw [Category.assoc, hΦ, hΨ]
  have hs (s) : fibreMap (Ψ ≫ Φ) hp s = fibreMap Ψ hΨ s ≫ fibreMap Φ hΦ s := rfl
  refine ⟨hp, fun e he => hcc' _ (hcc e he), fun s => ?_, ?_, ?_⟩
  · rw [hs]
    exact PresentableObj.preservesSmallColimits_comp (hcolim s) (hcolim' s)
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left Ψ hcol'
    rw [← Category.assoc] at h
    exact CatTransfer.areNaturallyEquivalentOver_trans hr h hcol
  · have h := (h.comp_right (fibreMap Φ hΦ b)).trans
      ((Category.assoc p i₂ _).symm ▸ h'.comp_left p)
    rwa [Category.assoc, ← hs, ← Category.assoc] at h

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : BorelTorus k H₁ Λ₁} {P₂ : BorelTorus k H₂ Λ₂} {Pd₁ : BorelTorus k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : BorelTorus k Hd₂ (Module.Dual ℤ Λ₂)}
  {W₁ W₂ : Prestack k} {η₁ : classifyingPoints k Hd₁ ⟶ W₁.obj}
  {η₂ : classifyingPoints k Hd₂ ⟶ W₂.obj}
  {S₁ : representationFamily X W₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  {S₂ : representationFamily X W₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {coeff₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ QCoh (point k)}
  {coeff₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ QCoh (localSystems X W₁)}
  {c₂ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ QCoh (localSystems X W₂)}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H₁]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] in
/-- Values of a right adjoint after a functor that carries the coefficients. -/
theorem isRightAdjointOn_comp (hLS : (localSystems X W₁).IsPerfectArtinStack)
    {c₁ : (halfTwisted L₁ : SSet.{u + 1}) ⟶ QCoh (localSystems X W₁)}
    (hR : IsRightAdjointOn (underlyingPullback (toPoint (localSystems X W₁))) c₁ coeff₁)
    {κ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : AreNaturallyEquivalent (κ ≫ coeff₁) coeff₂) :
    IsRightAdjointOn (underlyingPullback (toPoint (localSystems X W₁))) (κ ≫ c₁) coeff₂ := by
  have := quasicategory_dgAlgebra k
  have := (Prestack.isStableCategory_qcoh (point k)).quasicategory
  obtain ⟨⟨Γ, ⟨adj⟩⟩, -⟩ := exists_globalSections (isCoCartesianFamily_moduleFamilyProj k) hLS
  refine (isRightAdjointOn_iff adj _ _).2 (hκ.symm.trans ?_)
  rw [Category.assoc]
  exact ((isRightAdjointOn_iff adj _ _).1 hR).comp_left κ

variable (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
  (hη₁ : IsClassifyingStack k Hd₁ η₁) (hS₁ : IsSatakeMap P₁ Pd₁ η₁ S₁)
  (hS₂ : IsSatakeMap P₂ Pd₂ η₂ S₂) (hcoeff₁ : IsCompactlyCorepresented coeff₁)
  (hc₁ : HasLanglandsLaws η₁ S₁ coeff₁ c₁) {r : W₂ ⟶ W₁}
  {κ : (halfTwisted L₂ : SSet.{u + 1}) ⟶ halfTwisted L₁}
  (hκ : CarriesColours (representationRestriction X r ≫ S₂) S₁ κ)
  (hκc : AreNaturallyEquivalent (κ ≫ coeff₁) coeff₂)

include h₁ h₂ hd₁ hη₁ hS₁ hS₂ hcoeff₁ hc₁ hκ hκc

omit [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] in
/-- **The sections of colours of `W₁`** of crystals for the second group are those of their images
in the sheaves on the local systems of the first. -/
theorem exists_sections_of_carriesColours {A : (halfTwisted L₂ : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L₂}
    (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L₂).deRham))
      (Ψ ≫ (halfTwisted L₂).ι)) (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff₂)
    (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A)
    {j : (QCoh (localSystems X W₁) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X W₁))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))} (hje : InfinityCat.IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X W₁ ≫ (fibre _ _).ι)
    {O : (QCoh (localSystems X W₁) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (Y₁ : OrbitEmbedding (plainProj (spectralFamily.proj X W₁)) (representationFamily.proj X W₁)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W₁) (j.app _ O))
    (hV : HasRestrictionValues (fromTupleSheaves X W₁) Y₁.toColourEmbedding)
    {χ : RatioFamily.{u, u + 1} L₂} (hχ : IsDetRatio χ) :
    ∃ i : (halfTwisted L₂ : SSet.{u + 1}) ⟶ fibre
        (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S₂)))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)),
      i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫
        pullback.fst _ (representationRestriction X r ≫ S₂) =
          globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι ∧
      ∃ Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S₂)))
          (representationFamily.proj X W₁)
          (pullback.fst _ _ ≫ pullback.snd _ (representationRestriction X r ≫ S₂)) (i.app _ A),
        AreNaturallyEquivalent (i ≫ fibreMap Y.map Y.map_proj _)
          ((κ ≫ c₁) ≫ j ≫ fibreMap Y₁.map Y₁.map_proj _) := by
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₁ hη₁
  have hS := hasUnitValues_restriction hS₂ r
  obtain ⟨χ₁, hχ₁, Ψ, hΨp, hcc₂, hcolim₂, hcol₂, hbun⟩ := hκ hχ
  obtain ⟨i, hi⟩ := exists_fromBunSheaves_plain (hχ := hχ) hS.1.choose
  obtain ⟨i₁, hi₁⟩ := exists_fromBunSheaves_plain (hχ := hχ₁) hS₁.1.choose
  obtain ⟨Φ, hΦp, hcc₁, hcolim₁, hcol₁, hF₁⟩ :=
    exists_plainMap_of_isDetRatio h₁ hd₁ hη₁ hS₁ hcoeff₁ hc₁ hi₁ hje hj
  obtain ⟨Y⟩ := nonempty_orbitEmbedding_satakeFamily h₂ hχ hd₁ hη₁ hS.1 (i.app _ A)
  have := hje.2.1
  obtain ⟨hp, hcc, hcolim, hcol, hF⟩ := exists_comp_familyMaps
    (isCoCartesianFibration_representationFamily X W₁) hcc₂ hcc₁ hcolim₂ hcolim₁ hcol₂ hcol₁
    (hbun i hi i₁ hi₁) hF₁
  have hR := isRightAdjointOn_comp hLS
    (exists_plainMap_of_hasLanglandsLaws h₁ hS₁ hLS hc₁ hj).1 hκc
  exact ⟨i, hi, Y, equivalent_sections_of_plainMap h₂ hd₁ hη₁ hS
    (isIdentityOnTuples_representationRestriction hS₂.2.1 r) hΨ hΨc hA hR hi hje hj hO hp hcc hcolim
      hcol hF Y Y₁ hV⟩

variable (hd₂ : IsReductive k Hd₂) (hη₂ : IsClassifyingStack k Hd₂ η₂)
  (hcoeff₂ : IsCompactlyCorepresented coeff₂) (hc₂ : HasLanglandsLaws η₂ S₂ coeff₂ c₂)

include hd₂ hη₂ hcoeff₂ hc₂

/-- **Langlands functors and restriction of colours**: a functor that carries colours and
coefficients, followed by a Langlands functor, is a Langlands functor followed by direct image. -/
theorem equivalent_comp_directImage
    {hQ₁ : Quasicategory (QCoh (localSystems X W₁) : SSet.{u + 1})}
    {hQ₂ : Quasicategory (QCoh (localSystems X W₂) : SSet.{u + 1})}
    {q : (⟨_, hQ₂⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hQ₁⟩} (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (localSystemsMap X r))) q) :
    AreNaturallyEquivalent (κ ≫ c₁) (c₂ ≫ q.hom) := by
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  have hLS₁ := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₁ hη₁
  have hLS₂ := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₂ hη₂
  obtain ⟨A, Ψ, hA, hΨ, hΨc⟩ := hcoeff₂
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  obtain ⟨j₁, hje₁, hj₁⟩ := exists_moduleSheaves (ModuleLabels.isEquivalence_fromTupleSheaves X W₁)
  obtain ⟨j₂, hje₂, hj₂⟩ := exists_moduleSheaves (ModuleLabels.isEquivalence_fromTupleSheaves X W₂)
  rw [← fromSheaves_eq] at hj₁ hj₂
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X W₁))
  have hO₂ : sheafClass ((underlyingPullback (localSystemsMap X r)).app _ O) = 1 := by
    rw [← pullbackClass_sheafClass, hO, map_one]
  obtain ⟨Y₁, hff, hV₁⟩ := exists_structureSheafOrbit x₀ hη₁ hLS₁ hO hj₁
  obtain ⟨Y₂, -, hV₂⟩ := exists_structureSheafOrbit x₀ hη₂ hLS₂ hO₂ hj₂
  obtain ⟨χ, hχ, i₂, hi₂, hs₂⟩ := equivalent_sections_of_hasLanglandsLaws h₂ hd₂ hη₂ hS₂ hΨ hΨc hA
    hc₂ hje₂ hj₂ hO₂ Y₂ hV₂
  obtain ⟨i, hi, Y, hs⟩ := exists_sections_of_carriesColours h₁ h₂ hd₁ hη₁ hS₁ hS₂ hcoeff₁ hc₁ hκ
    hκc hΨ hΨc hA hje₁ hj₁ hO Y₁ hV₁ hχ
  obtain ⟨Y'⟩ := nonempty_orbitEmbedding_satakeFamily h₂ hχ hd₂ hη₂ hS₂.1 (i₂.app _ A)
  obtain ⟨_, _, P, adjP, hP⟩ := exists_rightAdjoint_representationRestriction X r hd₂ hη₂ hd₁ hη₁
  have key := areNaturallyEquivalent_of_toAloneColours
    (isCoCartesianFibration_representationFamily X W₁) hP.2.1
    (equivalent_toAloneColours_satakeFamily r h₂ hS₂.1 hi₂ hi Y' Y hP)
    (equivalent_toAloneColours_spectralFamily r hLS₂ hLS₁ adj hj₁ hj₂ Y₁ Y₂ hP) (hs₂ Y')
  have := quasicategory_colourSectionsOver (isCoCartesianFibration_representationFamily X W₁)
    (PlainOperator.moduleObject 0)
  have := hje₁.2.1
  have e := areNaturallyEquivalent_of_isFullyFaithful (hff _) (f := (κ ≫ c₁) ≫ j₁)
    (g := (c₂ ≫ q.hom) ≫ j₁) (by simpa only [Category.assoc] using hs.symm.trans key)
  exact areNaturallyEquivalent_of_isFullyFaithful hje₁.isFullyFaithful e

/-- **Langlands functors and restriction of colours**, on homotopy categories. -/
theorem nonempty_iso_comp_directImage
    {q : StableHomotopy (isStableCategory_qcoh (localSystems X W₂)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X W₁))}
    (adj : hoPull (localSystemsMap X r) ⊣ q) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L₂)
        (isStableCategory_halfTwisted L₁) κ ⋙ StableHomotopy.map _ (isStableCategory_qcoh _) c₁ ≅
      StableHomotopy.map (isStableCategory_halfTwisted L₂) (isStableCategory_qcoh _) c₂ ⋙ q) := by
  have : Algebra.Smooth k Hd₁ := hd₁.1
  have : Algebra.Smooth k Hd₂ := hd₂.1
  have hLS₁ := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₁ hη₁
  have hLS₂ := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hd₂ hη₂
  obtain ⟨R, ⟨a⟩⟩ := IsCompactlyGenerated.exists_adjunction
    (K := ⟨QCoh (localSystems X W₁), (isStableCategory_qcoh _).quasicategory⟩)
    (L := ⟨QCoh (localSystems X W₂), (isStableCategory_qcoh _).quasicategory⟩) hLS₁.2.1 hLS₂.2.1
    ⟨underlyingPullback (localSystemsMap X r)⟩ (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L₂)
    (hD := isStableCategory_qcoh (localSystems X W₁)) (equivalent_comp_directImage h₁ h₂ hd₁ hη₁ hS₁
      hS₂ hcoeff₁ hc₁ hκ hκc hd₂ hη₂ hcoeff₂ hc₂ a)
  exact ⟨eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ i ≪≫ eqToIso (StableHomotopy.map_comp _ _) ≪≫
    Functor.isoWhiskerLeft _ (a.homotopyCategoryAdjunction.rightAdjointUniq adj)⟩

end SatakeTheory.MainEquivalence

end
