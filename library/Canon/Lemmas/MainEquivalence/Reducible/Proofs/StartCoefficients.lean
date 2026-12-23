import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitRoots
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OrbitDegree
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Proofs.VacuumFrame

/-!
# The vacuum coefficient after the functor of a representation

Let `κ` be a dominant coweight, and consider the functor of the irreducible representation of the
weight opposite to `κ` at a point of the curve. The vacuum coefficient of its values at a
half-twisted crystal depends on the crystal at one bundle alone. This bundle has a reduction to the
Borel subgroup of degree `ρ(ω) - κ`.

## Main results

* `SatakeTheory.MainEquivalence.exists_rootPoint_isZero_coeff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.PointFibre (ratPoint)
open Limits (IsZero)
open SatakeTheory.CoarseFunctor.Joint (chartComplex)
open _root_.MainEquivalence (HasBorelDegree)

namespace SatakeTheory.MainEquivalence

/-- A crystal that is zero at a point has no coefficients there. -/
theorem isZero_coefficient {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.Smooth k S] {f : S →ₐ[k] X.p.obj w} {ψ : X.p.obj w}
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} (h : IsZero ((chartComplex w).obj F)) :
    IsZero ((Joint.coefficient w f ψ).obj F) :=
  (Joint.directImage f).map_isZero ((Joint.exponentialTwist ψ).map_isZero h)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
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
  {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hχ' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hχ' a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t)
  {ι : Type u} [Fintype ι] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base)
  (R : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus) (hDr : D.root = R.rootCurve)
  (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hDb : P.HasBasedRootDatum D.P b) {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) {g : ℤ}
  (hg : Scheme.Modules.HasLineDegree X.hom θ g)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)

include hG hGd hdual hη ha ht hθω hg hcoeff hDt hDr hDl hDp hDb

/-- **The vacuum coefficient after the functor of a representation** sees a crystal at one bundle
alone, whose degree is `ρ(ω) - κ`. -/
theorem exists_rootPoint_isZero_coeff (O : RepresentationSheaf X η) {κ : Λ →+ ℤ}
    (hκ : P.toBorelTorus.IsDominant κ) (hO : IsOppositeWeight S P D (x ⟨0⟩) O.1 κ) :
    ∃ (w : (squareRootGerbe L).obj) (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj w)),
      HasBorelDegree P.toBorelTorus (SquareRootPoint.point (L := L) w)
        (g • ∑ᶠ l ∈ P.toBorelTorus.positiveCoroots, (l : Λ →+ ℤ) - κ) ∧
      ∀ Z : StableHomotopy (isStableCategory_halfTwisted L),
        IsZero ((chartComplex w).obj ((ofHalfTwisted L).obj Z)) →
          IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
            coeff).obj ((satakeAt η a x O).obj Z)) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : D.P.IsReduced := (SatakeCategory.exists_rootDecomposition_pinning hG hDb).1
  obtain ⟨E, r, _, c₀, hr, _, hv⟩ := exists_discFrame_vacuum ht hG hDt hDp hDb hθω hcoeff hg
  obtain ⟨c, hc, w, hw, ⟨i⟩⟩ := exists_orbitCoefficient_iso hG hGd hdual hη hS ha ht D b R hDt hDr
    hDl hDp hDb O hκ hO c₀
  have hB := hasBorelDegree_orbitPoint hG hr D b R hDt hDl hDb b.height κ w.glueing
  refine ⟨w.point, hw, hB.of_hom hG w.hom, fun Z hZ => ?_⟩
  have h₁ : IsZero ((c.coefficient (D.orbitCharacter b b.height 0 E.algebra)).obj
      ((satakeAt η a x O).obj Z)) :=
    have h := ((shiftFunctor _ _).map_isZero (isZero_coefficient hZ)).of_iso (i.app Z)
    ((shiftFunctor _ _).map_isZero h).of_iso
      (shiftShiftNeg _ (Nat.card (D.OrbitIndex b b.height 0) : ℤ)).symm
  have h₂ : ∀ (l : LoopGroup k H (MvPolynomial (D.OrbitIndex b b.height 0) E.algebra))
      (_ : l = D.orbitLoop b b.height 0 E.algebra)
      (c : RegluedRoot L r.offPoint (toOrbit D b b.height 0 E.algebra) (loopSection k H _ l))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)) (T),
      IsZero ((c.coefficient (D.orbitCharacter b b.height 0 E.algebra)).obj T) →
        IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
          coeff).obj T) := by
    rintro _ rfl
    exact hv
  refine h₂ _ ?_ c hc _ h₁
  rw [CellDatum.orbitPoint, D.constantLoop_tpow_zero, mul_one]

end SatakeTheory.MainEquivalence

end
