import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.CompactValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.SimpleRepresentations
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairingHomology
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.BaseCrystals
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.BaseSectionValues
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologySystemSimple

/-!
# Values of representations as a functor of kernels

## Main results

* `SatakeTheory.MainEquivalence.exists_valueHomology`: the values of all representations at one
  half-twisted crystal, read on a chart, are the values of one homological functor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement Limits
  LanglandsSpectral DerivedGeometry SSet MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.PointFibre (ratPoint)
open SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakeTheory.MainEquivalence

/-- **The values of representations** at a half-twisted crystal `T`, on a chart, are the values of a
homological functor at the kernels of the representations at the base point.  It vanishes at a
crystal if the values of `T` on loops pair with it to zero. -/
theorem exists_valueHomology {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : BorelTorus k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hHd : IsReductive k Hd)
    {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P Pd η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) {ρ : MatrixRealisation k H}
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    {K : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
      fun _ _ => LanglandsSatake.isSatakeModule_pushforward ρ hH}
    (hK : ∀ (W : FDComod.{u, u} k Hd) (μ : Module.Dual ℤ Λ), Simple W → Pd.IsHighestWeight W μ →
      ∃ V : ρ.SatakeCategory P, ρ.IsIntersectionCohomologySystem P μ.toAddMonoidHom V ∧
        IsKernelUpToLine hL η S W ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj
          ((satakeCrystal K).obj V)))
    (w : FramedChart L (x ⟨0⟩)) (T : StableHomotopy (isStableCategory_halfTwisted L)) :
    ∃ (G : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham) ⥤ AddCommGrpCat.{u})
      (_ : G.IsHomological),
      (∀ {l : Λ →+ ℤ} {O : RepresentationSheaf X η} {V : ρ.SatakeCategory P}, P.IsDominant l →
        (∀ hM, IsSimpleOfWeightAt P ((S ≫ (automorphicFamily k H X).ι).app _
          ((fromSpreadSheaves X BG 0).app _ O.1).1) hM (x ⟨0⟩) l) →
        ρ.IsIntersectionCohomologySystem P l V →
        ∀ n : ℤ, IsZero (G.obj (((baseCrystal K).obj V)⟦n⟧)) ↔
          IsZero ((chartValues L w.1).obj (((satakeAt η a x O).obj T)⟦n⟧))) ∧
      ∃ σ Θ, IsLoopValue hH 𝒜 F hG ht σ hL Θ ∧ ∀ W Ψ,
        HasKernel (𝟙 _) (deRhamMap (prodSnd _ (sliceBase w.1.1)))
          ((colourPullback (deRhamMap (prodFst _ _))).obj ((toSheafColours _).obj W)) Ψ →
        IsZero (Ψ.obj ((toSheafColours _).obj (Θ.obj T))) → ∀ n : ℤ, IsZero (G.obj (W⟦n⟧)) := by
  obtain ⟨σ⟩ := w.2
  have hw : Algebra.Smooth k ((squareRootGerbe L).p.obj w.1.1) := w.1.2.1
  have : Algebra.Smooth k ((sliceBase w.1.1).p.obj (sliceOrigin w.1.1)) := hw
  obtain ⟨Θ, hΘ⟩ := exists_isLoopValue hH 𝒜 F hG ht σ hL
  obtain ⟨Ω, hΩ⟩ := exists_hasKernel (𝟙 _)
    (isUniversallyLeftAdjointable_prodSnd hH (sliceBase w.1.1)) ((toSheafColours _).obj (Θ.obj T))
  obtain ⟨G, _, hG'⟩ := exists_isHomological_pairing hH (sliceOrigin w.1.1) hΩ
  refine ⟨G, inferInstance, fun {l O V} hl hO hV n => ?_, σ, Θ, hΘ, fun W Ψ hΨ h =>
    isZero_homology_of_pairing _ hΩ (hG' W) hΨ h⟩
  obtain ⟨W, μ, hW, hμ, rfl, hO'⟩ := exists_simple_of_isSimpleOfWeightAt hH hHd hη hS O hO
  obtain ⟨V', hV', hK'⟩ := hK W μ hW hμ
  obtain ⟨v⟩ := (nonempty_iso_intersectionCohomologySystem_iff hH P ρ hl hl hV hV').2 rfl
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_hasKernel_loopValue hK' ha hO' hΘ
  obtain ⟨j⟩ := nonempty_baseCrystal_iso K V'
  obtain ⟨e⟩ := hΦ.nonempty_baseSection_iso hH hΩ
  have h : Nonempty (Ω.obj ((colourPullback (deRhamMap (prodFst _ (sliceBase w.1.1)))).obj
        ((toSheafColours _).obj ((baseCrystal K).obj V))) ≅
      (toSheafColours _).obj ((hoPull (deRhamMap (baseSection k H (sliceBase w.1.1)))).obj
        (Θ.obj ((satakeAt η a x O).obj T)))) :=
    ⟨Ω.mapIso ((colourPullback _).mapIso
        ((toSheafColours _).mapIso ((baseCrystal K).mapIso v) ≪≫ j)) ≪≫ e.symm ≪≫
      (colourPullback _).mapIso (i.app T).symm ≪≫
      (InfinityCat.Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
        (deRhamMap (baseSection k H (sliceBase w.1.1))))).app (Θ.obj ((satakeAt η a x O).obj T))⟩
  exact (hG' _ _ h n).trans ((isZero_baseSection_iff hH 𝒜 F hG hL σ hΘ _ n).trans
    ((isZero_chartHomology_iff _ w.1.2.2 _).symm.trans ((chartHomology w.1).mapIso
      (((ofHalfTwisted L).commShiftIso n).app _).symm).isZero_iff))

end SatakeTheory.MainEquivalence
