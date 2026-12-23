import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LoopKernel
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.CompactValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.OppositeWeights
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitCoefficients

/-!
# Roots on orbits, and coefficients of the values of representations

Over a family of bundles with a root, the bundles that the loops of two orbits make have roots such
that the coefficients of the values of a representation on the orbit of `1` are the coefficients on
the orbit of `t ^ κ`.

## Main result

* `SatakeTheory.MainEquivalence.exists_orbitCoefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry SSet LanglandsTheory MonoidalCategory SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **Coefficients of the values of a representation** on the orbit of `1` are those of the crystal
on the orbit of `t ^ κ`, if the weight of the representation has the orbit of `t ^ (-κ)`. -/
theorem exists_orbitCoefficient_iso {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    (hGd : IsReductive k Hd) [ConnectedSpace (PrimeSpectrum Hd)]
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG' a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t)
    {ι : Type u} [Fintype ι] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)
    (R : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus) (hDr : D.root = R.rootCurve)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hDb : P.HasBasedRootDatum D.P b) (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hκ : P.IsDominant κ) (hO : IsOppositeWeight S P D (x ⟨0⟩) O.1 κ)
    {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
    (c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)) :
    ∃ (c : OrbitRoot L ht D b E 0) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point))
      (c' : OrbitRoot L ht D b E κ) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)),
      Nonempty (satakeAt η a x O ⋙ orbitCoefficient L ht D b c ≅ orbitCoefficient L ht D b c') := by
  have := hGd.1
  have : Algebra.FiniteType k Hd := inferInstance
  obtain ⟨θ⟩ := nonempty_canonicalSquareRoot X
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hG
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨l, hl, hκl⟩ := hO
  obtain ⟨Θ, hΘ⟩ := exists_isLoopValue hG 𝒜 F hG' ht c₀.discSection hL
  obtain ⟨i⟩ := hΘ
  obtain ⟨c, h, hc⟩ := exists_regluedRoot hG 𝒜 F hG' hL c₀ i (toOrbit D b b.height 0 E.algebra)
    (D.orbitPoint b b.height 0 E.algebra)
  obtain ⟨c', h', hc'⟩ := exists_regluedRoot hG 𝒜 F hG' hL c₀ i (toOrbit D b b.height κ E.algebra)
    (D.orbitPoint b b.height κ E.algebra)
  exact ⟨c, h, c', h', nonempty_orbitCoefficient_iso hG hGd hdual hη hS ha ht D b R hDt hDr hDl hDp
    hDb 𝒜 F hL O hl hκ hκl c₀ ⟨i⟩ c hc c' hc'⟩

end SatakeTheory.MainEquivalence

end
