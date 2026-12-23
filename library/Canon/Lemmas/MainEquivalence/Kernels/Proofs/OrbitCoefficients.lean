import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalTheorem
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SystemKernels
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.SimpleRepresentations
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConvolutionCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopKernels

/-!
# The Casselman-Shalika formula for crystals on bundles

The coefficients of a half-twisted crystal at a rational point of the curve are its values, with a
character, on the orbits of translations of a bundle.  The coefficient at `1` after the Hecke
functor of an irreducible representation is the coefficient at the translation of its weight.

See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns*.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_orbitCoefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory
  LanglandsTheory.Hecke LanglandsSatake LanglandsSpectral LanglandsStatement MonoidalCategory SSet
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

/-- **The Casselman-Shalika formula for bundles**: let the object of the Satake category of the
orbit of `t^(-κ)` be that of an irreducible representation, with a spread sheaf `O`.  Then the
coefficient at `1` after the Hecke functor of `O` is the coefficient at `t^κ`. -/
theorem nonempty_orbitCoefficient_iso {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (hH : IsReductive k H)
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha : IsColourValue hS.1 hG a)
    {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) {ι : Type u} [Fintype ι]
    (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base) (R : RootDecomposition P.torus D.P)
    (hDt : D.torus = P.torus) (hDr : D.root = R.rootCurve) (hDl : ∀ x l, D.P.toLinearMap x l = l x)
    (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hDb : P.HasBasedRootDatum D.P b) (𝒜 : HalfFormAtlas X)
    (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (O : RepresentationSheaf X η) {l κ : Λ →+ ℤ}
    (hl : ∀ hM, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1) hM (x ⟨0⟩) l) (hκ : P.IsDominant κ)
    (hκl : ∃ c c' : ArcGroup k H k, D.tpow (ofAdd (-κ)) =
      ArcGroup.toLoopGroup k H k c * D.tpow (ofAdd l) * ArcGroup.toLoopGroup k H k c')
    {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
    (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1))
    {Θ} (hΘ : IsLoopValue hH 𝒜 F hG ht c₀.discSection hL Θ) (c : OrbitRoot L ht D b E 0)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)] (hc : c₀.HasValues Θ (ofHalfTwisted L) c)
    (c' : OrbitRoot L ht D b E κ) [Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)]
    (hc' : c₀.HasValues Θ (ofHalfTwisted L) c') :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O.1) ⋙ orbitCoefficient L ht D b c ≅ orbitCoefficient L ht D b c') := by
  have := hH.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  have hM : ((S ≫ (automorphicFamily k H X).ι).app _
      ((fromSpreadSheaves X BG 0).app _ O.1).1).1 =
        ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)) := by
    have h := congrArg (fun f => f.app _ ((fromSpreadSheaves X BG 0).app _ O.1).1) hS.1.choose
    exact h.trans
      ((DerivedGeometry.mem_ofSimplex_vertex_iff _ _).1 ((fromSpreadSheaves X BG 0).app _ O.1).2)
  have hl₀ : P.IsDominant l := (hl hM).1
  have hred : D.P.IsReduced := (SatakeCategory.exists_rootDecomposition_pinning hH hDb).1
  have hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i} := by
    obtain ⟨b', hb', hR'⟩ := R.exists_hasBasedRootDatum (P := P.toBorelTorus)
    have hs : b'.support = b.support := Finset.coe_injective
      (D.P.root.injective.image_injective (hR'.image_support.trans hDb.image_support.symm))
    obtain rfl : b' = b := by
      cases b; cases b'; cases hs; rfl
    exact R.positiveRoots_eq hb'
  obtain ⟨V₀, μ, hV₀, hμ, rfl, hO⟩ := exists_simple_of_isSimpleOfWeightAt hH hHd hη hS O hl
  obtain ⟨ρ, hρ, hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, has, hpsi⟩, hI⟩ :=
    exists_satakeEquivalence hH hHd hdual
  have hdec := isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss
  obtain ⟨E', hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨K, hK⟩ := exists_latticeCrystals hH hdec hE hloc hpull
  have hKM := hasUniversalProduct hH hE hloc hpull hext.takesExternalProducts hρ hK hM
    (MatrixRealisation.isSumOfIntersectionCohomology_of_level hH P.toBorelTorus ρ hdec)
  have hA := isKernelUpToLine_system hH 𝒜 F hL hHd hE hloc hpull hEc hE₀ hext hdual hη hρ hss C hM
    hψ he hn has hpsi hI hK hS hV₀
  obtain ⟨Φ, hΦ, hT⟩ := exists_hasKernel_loopValue hA ha hO hΘ
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isConvolution hH K (C.obj V₀) 1
  obtain ⟨e₀, he₀⟩ := exists_isExponentialCrystal k
  let e : sheafColours (ClassicalPrestack.affineLine k).deRham := (toSheafColours _).obj (hoObj e₀)
  obtain ⟨W, hW⟩ := exists_isWhittakerCrystal hH R hDr hDl hDt hDp e 0
  obtain ⟨W', hW'⟩ := exists_isWhittakerCrystal hH R hDr hDl hDt hDp e κ
  obtain ⟨N, hN, ⟨i⟩⟩ := nonempty_convolution_iso hH hE hloc hpull hE₀ hρ hK R hDr hDl hDt hpos hDp
    hDb hKM hHd hdual C (fun l _ V hV hl => hI l V hV hl) he₀ hW hκ hW' hl₀ (hI μ V₀ hV₀ hμ) hκl hΦ₀
  exact nonempty_orbitCoefficient_convolution_iso hH R hDr hDl hDt hpos hDp he₀ hκ hW hW' hΦ₀ hN i
    hΦ hT hc hc'

end SatakeTheory.MainEquivalence

end
