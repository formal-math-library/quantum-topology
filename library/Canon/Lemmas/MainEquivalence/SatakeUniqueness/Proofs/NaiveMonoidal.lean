import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.NaiveUniqueness
import Canon.Lemmas.SatakeTheory.Unique.OneLabelTransport

/-!
# The naive Satake functor as a monoidal functor

The source takes the naive Satake functor from the geometric Satake equivalence: over one moving
point it is that equivalence, as a monoidal functor, spread along the curve.  The definition of the
naive Satake functor asks this of the values only.  Here it is shown for the functor, with its
convolution.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
Proposition 4.4.4 and Section 4.6.3.

## Main definitions and results

* `SatakeTheory.IsSpreadSatake`: the geometric Satake equivalence, spread along the curve.
* `SatakeTheory.OneLabelFunctor.IsCarriedTo`: images of monoidal functors to objects over one label.
* `SatakeTheory.isNaiveSatake_iff_isCarriedTo`: **the naive Satake functor extends the geometric
  Satake equivalence**, monoidally.
-/

universe w u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory AlgebraicGeometry MonoidalCategory Simplicial DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsSatake LanglandsTheory SatakeTheory.OneLabel
  SatakeTheory.MainEquivalence
open ClassicalLanglands (pushforwardDModule)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- The functor `T` carries the monoidal functor `R` to `F`: both are naturally isomorphic after
`T`, and the isomorphism is compatible with the convolutions of pairs of values. -/
def OneLabelFunctor.IsCarriedTo {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴]
    {P : 𝒳 ⥤ FactorisationOperad.{w}} {Q : 𝒴 ⥤ FactorisationOperad.{w}}
    (R : OneLabelFunctor C P) (T : 𝒳 ⥤ 𝒴) (F : OneLabelFunctor C Q) : Prop :=
  ∃ e : F.toFunctor ≅ R.toFunctor ⋙ T, ∀ V W, ∃ h : F.pair V W ⟶ T.obj (R.pair V W),
    h ≫ T.map (R.fst V W) = F.fst V W ≫ e.hom.app V ∧
    h ≫ T.map (R.snd V W) = F.snd V W ≫ e.hom.app W ∧
    h ≫ T.map (R.mul V W) = F.mul V W ≫ e.hom.app (V ⊗ W)

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory HasDerivedCategory.standard

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The geometric Satake equivalence, spread along the curve**: the commutative monoidal functor
`F` from the representations of the dual group to the half-twisted sheaves over one moving point is
the geometric Satake equivalence at a point, followed by the functor that spreads the objects of the
Satake category along the curve.  The last clause compares the underlying functors; the convolution
on `F` is the one with the commutativity of the tensor product. -/
def IsSpreadSatake (hH : HopfAlgebra.IsReductive k H) (θ : CanonicalSquareRoot X.hom)
    (P : HopfAlgebra.BorelTorus k H Λ) (Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ))
    (F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))) : Prop :=
  haveI := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  ∃ (ρ : MatrixRealisation k H) (_ : MonoidalCategory (ρ.SatakeCategory P))
    (C : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P) (_ : C.Monoidal)
    (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      HoCrystals (CrystalPoint.schemePrestack Y.obj))
    (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      fun _ _ => isSatakeModule_pushforward ρ hH)
    (ι : Type) (D : ι → HalfFormChart θ) (hD : ∀ x, ∃ i, x ∈ (D i).domain) (B : AdjointForm k H),
    IsSelfDual ρ ∧ (∃ j : Fin ρ.count, ∀ i, i = j) ∧ IsSatakeEquivalence ρ P Pd C ∧
      AreMonoidalComparisons E ∧ L.crystal = levelCrystal ρ P E ∧ F.IsExchanged ∧
      F.toFunctor = C ⋙ L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
        stepSheaf hH (.ofCharts D hD) B (leftFibrations_chains hH).1

variable [ConnectedSpace (PrimeSpectrum A)] {hH : HopfAlgebra.IsReductive k H}
  {θ : CanonicalSquareRoot X.hom} {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)} {W : Prestack k}
  {η : classifyingPoints k A ⟶ W.obj}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The naive Satake functor extends the geometric Satake equivalence.**  A map of families that
keeps the values of the operations, colimits and the crystals on tuples is the naive Satake functor
if and only if over one moving point it is the geometric Satake equivalence at a point, spread along
the curve, as a monoidal functor on the representations of the dual group. -/
theorem isNaiveSatake_iff_isCarriedTo (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k A η) :
    IsNaiveSatake hH θ P.toBorelTorus Pd.toBorelTorus η S ↔
      PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X) S ∧
        IsIdentityOnTuples S ∧
        ∃ (R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W)))
          (F : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (sheafFamily.proj
            (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))),
          R.IsExchanged ∧ (∀ V, ∃ v, R.toFunctor.obj V = HomotopyCategory.mk v ∧
            IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) ∧
          IsSpreadSatake hH θ P.toBorelTorus Pd.toBorelTorus F ∧
          R.IsCarriedTo (mapHo (S ≫ (automorphicFamily k H X).ι)) F := by
  have := hH.1
  have := hA.1
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  have hQ := hasTuples_localHeckeSheaves (X := X) hH
  constructor
  · intro hS
    obtain ⟨ρ, j, hρ, hj⟩ := exists_isSelfDual_place (k := k) (H := H)
    obtain ⟨hss, M, C, hC, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩, hI⟩ :=
      exists_satakeEquivalence_of_place hH hA hdual hj
    obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, hEr⟩ :=
      exists_monoidal_isCrystalComparison.{u + 1} k
    obtain ⟨K, hK⟩ := exists_latticeCrystals hH
      (isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss) hE hloc hpull
    obtain ⟨n, D, hD⟩ := HalfFormChart.exists_cover θ
    obtain ⟨B⟩ := nonempty_adjointForm hH
    obtain ⟨T, rfl, hTK, hTC⟩ := exists_constructedSatake hH (.ofCharts D hD) B
      (leftFibrations_chains hH).1 hA hE hloc hpull hEc hE₀ hext hdual hη hρ hss C
      hM.hasConvolutionMembers hψ he hn ha hpsi hI hK
    cases hTK
    cases hTC
    have hE' : AreMonoidalComparisons E :=
      { isCrystalComparison := hE
        isLocalization := hloc
        nonempty_pullback := hpull
        nonempty_unit := hE₀
        extendsReductionPoints := hEr
        keepsExternalProducts := hext
        map_smul := hEc }
    obtain ⟨R, hRe, _, hRl, hR⟩ := exists_representationLabels X hη
    have hΦ := preservesValuesAndColimits_comp hS.1
      (preservesValuesAndColimits_automorphicInclusion (X := X) hH)
    obtain ⟨e, he, hmul⟩ := T.exists_iso_imageFunctor hq hΦ hA hRe hRl hQ hS.2.1 fun V hV => by
      obtain ⟨v, hv, hv'⟩ := hR V
      obtain ⟨_, _, _, _, _, hE₂, T', i, hi⟩ := hS.isConstructedValue hA hdual hη hV hv'
      obtain ⟨l, hl⟩ := ConstructedSatake.exists_iso_of_simple hA hdual hV hη T T'
        hE'.toAreComparisons hext.takesExternalFunctors hE₂.toAreComparisons
      rw [hv]
      exact ⟨l ≪≫ i, IsHomLift.comp_of_lift_id _ _ l.hom i.hom⟩
    refine ⟨hS.1, hS.2.1, R, T.functor, hRe, hR, ⟨T.realisation, M, T.system, hC, E, T.crystals, _,
      D, hD, B, hρ, ⟨j, hj⟩, ⟨hM, inferInstance, hI⟩, hE', hK, T.isExchanged, T.toFunctor_eq⟩, e,
      fun V V' => ?_⟩
    have := he V
    have := he V'
    obtain ⟨h, hh, h₁, h₂⟩ := OneLabelFunctor.exists_pairMap T.functor (imageFunctor hq hQ R hΦ) hQ
      (e.hom.app V) (e.hom.app V')
    exact ⟨h, h₁, h₂, hmul V V' h h₁ h₂⟩
  · rintro ⟨hp, ht, R, F, -, hR, ⟨ρ, M, C, hC, E, L, ι, D, hD, B, hρ, hj, hCe, hE, hL, -, hF⟩, e, -⟩
    refine ⟨hp, ht, ρ, M, C, hC, hρ, hj, hCe, fun V v hv =>
      ⟨_, ⟨E, L, hE, hL, ⟨Iso.refl _⟩⟩, ι, D, hD, B, ?_⟩⟩
    obtain ⟨v', hv', hv''⟩ := hR V
    obtain ⟨i, hi⟩ := exists_iso_of_isGivenByRepresentation hη hv'' hv
    have hΦ := preservesValuesAndColimits_comp hp
      (preservesValuesAndColimits_automorphicInclusion (X := X) hH)
    let j := eqToIso (congrArg (·.obj V) hF).symm ≪≫ e.app V ≪≫
      (mapHo (S ≫ (automorphicFamily k H X).ι)).mapIso (eqToIso hv' ≪≫ i)
    exact ⟨j, isHomLift_id_steps_one ((congrArg (fun G => (indexFunctor _).obj (G.obj V))
      hF).symm.trans (F.obj_toFunctor V)) ((congrArg (·.obj (HomotopyCategory.mk v))
        ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ.choose))).trans
          (@IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ _ hi)) _⟩

end SatakeTheory

end
