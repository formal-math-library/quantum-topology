import Canon.InfinityCat.CompactlyGenerated
import Canon.InfinityCat.EquivalentFunctors
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothDimension
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.DetLine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData
import Canon.Lemmas.StatementNotions.RankOne
import Canon.SatakeTheory.CanonicalSquareRoot
import Canon.SatakeTheory.EventuallyCoconnective

/-!
# The coarse functor from its three open parts

The classifying stack of the dual group, the data of the vacuum coefficient and the coefficient
exist, and the coefficient is linear over complexes, preserves colimits and is corepresented by a
compact object.  So the statement on the coarse functor follows from compact generation of
half-twisted crystals and from the three claims on functors with the laws of a Langlands functor for
such a coefficient.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.coarseFunctor_of_parts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat LanglandsStatement

namespace SatakeTheory.CoarseFunctor

/-- **The coarse functor from its parts**: compact generation, and for each vacuum coefficient the
existence, the uniqueness and the boundedness of Langlands functors. -/
theorem coarseFunctor_of_parts (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (θ : SatakeTheory.CanonicalSquareRoot X.hom)
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (hG : HopfAlgebra.IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (P : HopfAlgebra.Pinning k H Λ)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)) (hdual : P.IsDual Pd)
    (hgen : ∀ L : StackLine (bunStack X (hopfGroup k H)), IsDetLine L →
      InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}))
    (hcore : ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj),
      IsClassifyingStack k Hd η → ∀ L : StackLine (bunStack X (hopfGroup k H)), IsDetLine L →
      ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
        IsVacuumCoefficient P θ.lineBundle.obj coeff → IsVectLinear coeff →
        SSet.PreservesSmallColimits.{u} coeff → IsCompactlyCorepresented coeff →
      ∀ S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}),
        IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S →
        (∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
          SSet.PreservesSmallColimits.{u} c ∧ HasLanglandsLaws η S coeff c) ∧
        (∀ c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
          SSet.PreservesSmallColimits.{u} c → HasLanglandsLaws η S coeff c →
          SSet.PreservesSmallColimits.{u} c' → HasLanglandsLaws η S coeff c' →
          AreEquivalentFunctors c c') ∧
        ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG),
          SSet.PreservesSmallColimits.{u} c → HasLanglandsLaws η S coeff c →
          ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
            SatakeTheory.IsEventuallyCoconnective
              (Prestack.connectiveSheaves (localSystems X BG)) (c.app _ x)) :
    (∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj), IsClassifyingStack k Hd η →
      let LS := localSystems X BG
      let B := bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      let T := ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (∃ (L : StackLine B) (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
        IsDetLine L ∧ IsRhoTorsor P.toBorelTorus θ.lineBundle.obj F ∧
          IsExtensionCharacter P F χN ∧ IsExponentialCrystal e ∧
          (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
            (F := F)).IsSmoothOfDimension d ∧
          ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
            Nonempty (StackLine.Iso ((StackLine.constant _ V).tensor (StackLine.constant _ V))
              (StackLine.pullback (X := B) (bunUnipotentToBunGroup P.toBorelTorus X F) L))) ∧
      ∀ L : StackLine B,
        IsDetLine L →
        InfinityCat.IsCompactlyGenerated.{u} (halfTwisted L : SSet.{u + 1}) ∧
        ∀ (F : SchemeTorsor T X)
          (χN : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
            (ClassicalPrestack.affineLine k).toBasedCategory)
          (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
          (d : ℤ),
          IsRhoTorsor P.toBorelTorus θ.lineBundle.obj F → IsExtensionCharacter P F χN →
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
                (∃ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c ∧ IsLanglandsFunctor η S coeff c) ∧
                (∀ c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c → IsLanglandsFunctor η S coeff c →
                  SSet.PreservesSmallColimits.{u} c' → IsLanglandsFunctor η S coeff c' →
                  AreEquivalentFunctors c c') ∧
                ∀ c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh LS,
                  SSet.PreservesSmallColimits.{u} c → IsLanglandsFunctor η S coeff c →
                  ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x →
                    SatakeTheory.IsEventuallyCoconnective (Prestack.connectiveSheaves LS)
                      (c.app _ x) := by
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k Hd (isEquivalence_toAnimated k)
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ⟨?_, fun L hL => ⟨hgen L hL, ?_⟩⟩⟩
  · have hL := isDetLine_detCohomologyLine H X
    obtain ⟨F, hF⟩ := exists_isRhoTorsor P.toBorelTorus
      (StatementNotions.isLocallyFreeOfRank_one θ.lineBundle.property)
    obtain ⟨χ, hχ⟩ := exists_isExtensionCharacter hG P θ.lineBundle.obj ⟨θ.iso⟩ F hF
    obtain ⟨e, he⟩ := exists_isExponentialCrystal (k := k)
    obtain ⟨d, hd⟩ := exists_isSmoothOfDimension_bunFixedTorus hG P.toBorelTorus X F
    obtain ⟨n, N, a₀, ha₀, hpairs⟩ :=
      BunUnipotentPoint.exists_atlasPoint_curve hG P.toBorelTorus X F
    obtain ⟨g, hg, hmap⟩ := exists_generators_of_atlas (Z := bunUnipotentStack P.toBorelTorus X F)
      (eqToIso ha₀) (fun a => let ⟨b, m₁, m₀, x, hx, hb⟩ := hpairs a
        ⟨b, m₁, m₀, x, hx, fun f₁ f₀ => (hb f₁ f₀).exists⟩)
      (StackLine.pullback (bunUnipotentToBunGroup P.toBorelTorus X F) _)
    obtain ⟨V, hV, hi⟩ := exists_constant_root_of_generators _ g hg hmap
    exact ⟨_, F, χ, e, d, hL, hF, hχ, he, hd, V, hV, hi⟩
  intro F χ e d hF hχ he hd
  dsimp only
  intro V _ i
  obtain ⟨hex, hall⟩ := coefficient_clauses hG
    (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i) χ he (2 * d)
  refine ⟨hex, fun coeff hc S hS => ?_⟩
  obtain ⟨hlin, hcol, hcorep⟩ := hall coeff hc
  have hv : IsVacuumCoefficient P θ.lineBundle.obj coeff :=
    ⟨F, χ, e, d, V, inferInstance, i, hF, hχ, he, hd, hc⟩
  obtain ⟨⟨c, hc', h⟩, h₁, h₂⟩ := hcore BG η hη L hL coeff hv hlin hcol hcorep S hS
  exact ⟨⟨c, hc', h.isLanglandsFunctor hG hGd hη hL hdual hS
      (StatementNotions.isLocallyFreeOfRank_one θ.lineBundle.property) ⟨θ.iso⟩ hv⟩,
    fun c c' a ha a' ha' => h₁ c c' a ha.hasLanglandsLaws a' ha'.hasLanglandsLaws,
    fun c a ha => h₂ c a ha.hasLanglandsLaws⟩

end SatakeTheory.CoarseFunctor

end
