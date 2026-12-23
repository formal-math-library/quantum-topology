import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CentralCoweights
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopRoots

/-!
# Hecke functors of central coweights and coefficients at changed bundles

Let `κ` be a coweight that is orthogonal to the roots. The Hecke functor at a point of the
representation of weight `κ` of the dual group takes the coefficients at the bundle that a loop `g`
makes of a bundle to those at the bundle that `t ^ (-κ) g` makes of it.

## Main results

* `SatakeTheory.MainEquivalence.exists_regluedRoots_of_central`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
  LanglandsSatake
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.CoarseFunctor
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **Hecke functors of central coweights** move coefficients at the bundles that loops make of a
bundle. -/
theorem exists_regluedRoots_of_central {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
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
    [Algebra.Smooth k E.algebra]
    (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] (f : E.algebra ⟶ R) {g g' : LoopGroup k H R}
    (hg : constantLoop k H R (P.loopPoint κ)⁻¹ * g = g') :
    ∃ (c : RegluedRoot L E f (loopSection k H R g))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point))
      (c' : RegluedRoot L E f (loopSection k H R g'))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)), ∀ ψ : R,
      Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O.1) ⋙ c.coefficient ψ ≅ c'.coefficient ψ) := by
  subst hg
  obtain ⟨Θ, hΘ⟩ := exists_isLoopValue hH 𝒜 F hG ht c₀.discSection hL
  obtain ⟨c, hc, hcv⟩ := exists_regluedRoot hH 𝒜 F hG hL c₀ hΘ.some f g
  obtain ⟨c', hc', hcv'⟩ := exists_regluedRoot hH 𝒜 F hG hL c₀ hΘ.some f
    (constantLoop k H R (P.loopPoint κ)⁻¹ * g)
  obtain ⟨i⟩ := nonempty_actionAtPoint_iso_of_central hH hHd hdual hη hS ha ht 𝒜 F hL O hw hκ hΘ
    hcv hcv'
  refine ⟨c, hc, c', hc', fun ψ => ?_⟩
  have := c.isIso
  have := c'.isIso
  let e := c'.inv ≫ c.hom.map
  have : IsIso c'.inv := inferInstanceAs (IsIso (CategoryTheory.inv c'.hom.map))
  have he : c'.hom.map ≫ e = c.hom.map := IsIso.hom_inv_id_assoc c'.hom.map c.hom.map
  obtain ⟨j⟩ := Joint.nonempty_coefficient_iso_of_values (Ξ := StableHomotopy.map
    (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L) (actionAtPoint a x O.1) ⋙
      ofHalfTwisted L) (ConcreteCategory.bijective_of_isIso e) i (f ≫ c'.hom.map).hom
        (c'.hom.map.hom ψ)
  have h₁ : e.hom.comp (f ≫ c'.hom.map).hom = (f ≫ c.hom.map).hom :=
    congrArg CommAlgCat.Hom.hom ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) he))
  have h₂ : e.hom (c'.hom.map.hom ψ) = c.hom.map.hom ψ := congrArg (fun φ => φ.hom ψ) he
  exact ⟨(j ≪≫ eqToIso (congrArg₂ (fun φ v => (_ ⋙ ofHalfTwisted L) ⋙
    Joint.coefficient (X := squareRootGerbe L) c.point φ v) h₁ h₂)).symm⟩

end SatakeTheory.MainEquivalence

end
