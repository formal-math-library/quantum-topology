import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.NoRoots
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.CoefficientInvariance
import Canon.Lemmas.SatakeTheory.Tori.Proofs.OfFamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.SpectralSide
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.VacuumTorus

/-!
# Langlands for tori from maps of families

For a torus, the geometric Langlands equivalence follows from a map of the family over the sources
of each Satake map to the spectral family that is an equivalence on half-twisted crystals on the
bundles and has there the vacuum coefficient as global sections.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.

## Main results

* `SatakeTheory.Tori.langlandsForTori_of_familyMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra

namespace SatakeTheory.Tori

/-- **Langlands for tori from maps of families**: for some identification of the ratios of the
determinant line, and for every Satake map, a map of families in the direction of the Langlands
functor that is an equivalence on half-twisted crystals on bundles and has there the vacuum
coefficient as global sections. -/
theorem langlandsForTori_of_familyMap (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : X.left.Modules) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hT : Function.Injective P.torus)
    (hfamily : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η →
      ∀ L : StackLine (bunStack X (hopfGroup k H)), IsDetLine L →
      ∀ F : SchemeTorsor P.toBorelTorus.torusGroup X, IsRhoTorsor P.toBorelTorus θ F →
      ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
        (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
            (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
          (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F))),
      ∃ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
        IsPullbackToPoint ((halfTwisted L).ι ≫ Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap
            (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) coeff ∧
        ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ),
          ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
          IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S →
          ∃ (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
            (hq : Φ ≫ spectralFamily.proj X BG = satakeFamily.proj hχ S),
            PreservesLocallyCoCartesianEdges (satakeFamily.proj hχ S)
              (spectralFamily.proj X BG) Φ ∧
            (∀ s, SSet.PreservesSmallColimits.{u} (fibreMap Φ hq s)) ∧
            AreNaturallyEquivalentOver (scalarFamily.proj k)
              (Φ ≫ spectralFamily.keepScalars X BG)
              (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) ∧
            AreNaturallyEquivalentOver (representationFamily.proj X BG)
              (Φ ≫ spectralFamily.keepColours X BG) (pullback.snd _ S) ∧
            ∀ e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex,
              e ≫ (fibre (satakeFamily.proj hχ S) moduleVertex).ι ≫ pullback.fst _ S =
                globalAutomorphicFamily.fromBunSheaves χ hχ ≫
                  (fibre (globalAutomorphicFamily.proj χ hχ) moduleVertex).ι →
              ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
                InfinityCat.IsEquivalence c ∧
                AreNaturallyEquivalent (e ≫ fibreMap Φ hq moduleVertex)
                  (c ≫ spectralFamily.fromSheaves X BG) ∧
                IsRightAdjointOn
                  (Prestack.underlyingPullback (Prestack.toPoint (localSystems X BG))) c coeff) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let C := Prestack.supportedCoherent LS (nilpotentSupport X Hd η)
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
      (∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I) (Ψ : I ⟶ Prestack.QCoh LS),
        IsIndCompletion.{u} j → SSet.PreservesSmallColimits.{u} Ψ →
          AreEquivalentFunctors (j ≫ Ψ) C.ι → InfinityCat.IsEquivalence Ψ) ∧
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (∃ (L : StackLine B) (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
        IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χN ∧
          IsExponentialCrystal e ∧
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d ∧
          ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
            Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
              (StackLine.pullback (X := B) (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
      ∀ L : StackLine B,
        IsDetLine L →
        ∀ (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsRhoTorsor P.toBorelTorus θ F → IsExtensionCharacter P F χN →
          IsExponentialCrystal e →
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d →
          let N := bunUnipotentStack P.toBorelTorus X F
          let p : N.toBasedCategory ⥤ᵇ B.toBasedCategory :=
            bunUnipotentToBunGroup P.toBorelTorus X F
          ∀ (V : ModuleCat.{u} k) [Module.Invertible k V]
            (i : StackLine.Iso ((StackLine.constant N V).tensor (StackLine.constant N V))
              (L.pullback p)),
            let pStar : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh N.deRham :=
              (halfTwisted L).ι ≫
                Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (rootSection p i))
            let expChar := (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χN)).app _ e
            (∃ coeff, IsTwistedCohomology pStar expChar (2 * d) coeff) ∧
            ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
              IsTwistedCohomology pStar expChar (2 * d) coeff →
              ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
                IsSatakeMap (H := H) (X := X) P.toBorelTorus Pd.toBorelTorus η S →
                ∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  InfinityCat.IsEquivalence c ∧ IsLanglandsFunctor η S coeff c := by
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  obtain ⟨r, ⟨ε⟩⟩ := Pd.toBorelTorus.exists_bialgEquiv_of_injective
    (hdual.injective_torus (BorelTorus.roots_eq_empty_of_injective hT) hGd)
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ?_⟩
  obtain ⟨hI, hI'⟩ := exists_and_isEquivalence_of_isIndCompletion
    (isIndCompletion_nilpotentSupport X hη ε)
  refine ⟨hI, hI', langlandsForTori_vacuumData hθ P hθω hG hT, ?_⟩
  intro L hL F χN e₀ d hF hχN he₀ hd
  dsimp only
  intro V _ i
  obtain ⟨hex, hpull⟩ := langlandsForTori_coefficient P hT
    ((halfTwisted L).ι ≫ Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i))) χN he₀ hd
  refine ⟨hex, fun coeff' hcoeff' S hS => ?_⟩
  obtain ⟨coeff, hcoeff, χ, hχ, h⟩ := hfamily BG η hη L hL F hF V i
  obtain ⟨Φ, hq, hΦe, hΦ, hsc, hcol, hc⟩ := h S hS
  obtain ⟨e, he⟩ := exists_lift_of_isIso_fibreMap rfl
    (isIso_fibreMap_moduleVertex (hχ := hχ) hS.1.choose)
    (globalAutomorphicFamily.fromBunSheaves χ hχ)
  obtain ⟨c, hce, hc', hcs⟩ := hc e he
  have := isEquivalence_bunUnipotentStack (P := P.toBorelTorus) (C := X) (F := F) hT
  have hN : SSet.trivialFibrations (bunUnipotentStack P.toBorelTorus X F).deRham.proj :=
    ClassicalPrestack.trivialFibrations_deRham_proj _ fun R => by
      obtain ⟨a, ha⟩ := exists_point_of_injective hT R
      exact ⟨a, ha⟩
  have hlaws := hasLanglandsLaws_of_coefficient ⟨χ, hχ, hasLanglandsLawsFor_of_familyMap hG hη
    (isPerfectArtinStack_localSystems X hη ε) hS hq hΦe hΦ hsc hcol he hc' hcs⟩
    (areNaturallyEquivalent_of_isPullbackToPoint hN hcoeff (hpull coeff' hcoeff'))
  exact ⟨c, hce, hlaws.isLanglandsFunctor hG hGd hη hL hdual hS hθ hθω
    ⟨F, χN, e₀, d, V, inferInstance, i, hF, hχN, he₀, hd, hcoeff'⟩⟩

end SatakeTheory.Tori

end
