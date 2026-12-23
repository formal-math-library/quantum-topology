import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SystemKernels
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.SimpleRepresentations
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TranslatedValues

/-!
# Hecke functors of central coweights

A coweight `κ` of a reductive group that is orthogonal to the roots gives a loop `t ^ κ` with values
in the centre.  The Hecke functor at a point of the curve of the representation of weight `κ` of the
dual group takes the values of crystals on bundles at the bundles changed by `t ^ (-κ)`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_loopPoint_iso`: values at loops.
* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_iso_of_central`: values at bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
  LanglandsSatake
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.CoarseFunctor.Joint (chartComplex derivedPullback)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

/-- **Hecke functors of central coweights** translate loops. -/
theorem nonempty_actionAtPoint_loopPoint_iso {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hw : ∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM (x ⟨0⟩) κ)
    (hκ : ∀ α ∈ P.positiveRoots, κ α = 0) {b : (squareRootGerbe L).obj}
    {σ : DiscSection (x ⟨0⟩) ((squareRootGerbeProj L).obj b)} {Θ}
    (hΘ : IsLoopValue hH 𝒜 F hG ht σ hL Θ) {R : CommAlgCat.{u} k} [hR : Algebra.Smooth k R]
    (f : (squareRootGerbe L).p.obj b ⟶ R) (g : LoopGroup k H R) :
    haveI : ∀ l, Algebra.Smooth k (((framedChains k H 1).prod
      (sliceBase b)).p.obj (loopPoint b f l)) := fun _ => hR
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O.1) ⋙ Θ ⋙ chartComplex (loopPoint b f g) ≅
      Θ ⋙ chartComplex (loopPoint b f (constantLoop k H R (P.loopPoint κ)⁻¹ * g))) := by
  have := hH.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨V₀, μ, hV₀, hμ, rfl, hO⟩ := exists_simple_of_isSimpleOfWeightAt hH hHd hη hS O hw
  obtain ⟨ρ, hρ, hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, has, hpsi⟩, hI⟩ :=
    exists_satakeEquivalence hH hHd hdual
  obtain ⟨E', hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨K, hK⟩ := exists_latticeCrystals hH
    (isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss) hE hloc hpull
  have hA := isKernelUpToLine_system hH 𝒜 F hL hHd hE hloc hpull hEc hE₀ hext hdual hη hρ hss C hM
    hψ he hn has hpsi hI hK hS hV₀
  obtain ⟨Φ, hΦ, hT⟩ := exists_hasKernel_loopValue hA ha hO hΘ
  exact hΦ.nonempty_loopPoint_iso hκ hH hE hK (hI μ V₀ hV₀ hμ) hloc hpull hE₀ hρ hT f g (hg := hR)
    (hg' := hR)

/-- **Hecke functors of central coweights** translate bundles. -/
theorem nonempty_actionAtPoint_iso_of_central {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hw : ∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM (x ⟨0⟩) κ)
    (hκ : ∀ α ∈ P.positiveRoots, κ α = 0) {E : OffPoint (hopfGroup k H) (pointCover ht)}
    {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)} {Θ}
    (hΘ : IsLoopValue hH 𝒜 F hG ht c₀.discSection hL Θ) {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
    {f : E.algebra ⟶ R} {g : LoopGroup k H R} {c : RegluedRoot L E f (loopSection k H R g)}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (hc : c₀.HasValues Θ (ofHalfTwisted L) c) {c' : RegluedRoot L E f
      (loopSection k H R (constantLoop k H R (P.loopPoint κ)⁻¹ * g))}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)]
    (hc' : c₀.HasValues Θ (ofHalfTwisted L) c') :
    Nonempty (ofHalfTwisted L ⋙ chartComplex c'.point ⋙ derivedPullback (c'.inv ≫ c.hom.map).hom ≅
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O.1) ⋙ ofHalfTwisted L ⋙ chartComplex c.point) :=
  RegluedRoot.HasValues.nonempty_iso_of_loops (nonempty_actionAtPoint_loopPoint_iso hH hHd hdual hη
    hS ha ht 𝒜 F hL O hw hκ hΘ (c₀.inv ≫ f) g) hc hc'

end SatakeTheory.MainEquivalence

end
