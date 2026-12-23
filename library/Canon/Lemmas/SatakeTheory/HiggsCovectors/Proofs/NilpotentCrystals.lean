import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.PointActions
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.ExtensionCharacter
import Canon.LanglandsStatement.RhoTorsor
import Canon.LanglandsStatement.TwistedCohomology

/-!
# Nilpotent crystals and their coefficients

Half-twisted crystals on which a noetherian ring acts such that all covectors are nilpotent, the
actions of several representations at points of the curve, and the object that corepresents the
vacuum coefficient.

## Main definitions

* `SatakeTheory.MainEquivalence.IsNilpotentCrystal`
* `SatakeTheory.MainEquivalence.wordActions`
* `SatakeTheory.MainEquivalence.IsVacuumObject`
* `SatakeTheory.MainEquivalence.IsChartTStructure`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory ClassicalLanglands
  HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat SSet DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint LanglandsSpectral SatakeTheory.Tori
  Triangulated
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh structureSheaf)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}

variable (X) in
/-- Points of the curve. -/
abbrev CurvePoint : Type u := Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)

/-- Half-twisted crystals on which a noetherian ring acts such that all covectors are nilpotent. -/
def IsNilpotentCrystal : ObjectProperty (HoHalfTwisted L) := fun M =>
  ∃ (K : Type u) (_ : CommRing K) (_ : IsNoetherianRing K) (_ : Algebra k K)
    (α : K →ₐ[k] End ((onGerbe L).obj M)),
    ∀ ⦃z : (squareRootGerbe L).obj⦄ (ξ : Covector z), IsCovectorOf α ξ → IsNilpotent ξ

variable (η) (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))

/-- The actions of several representations at points of the curve, one after the other. -/
def wordActions (w : List (CurvePoint X × RepresentationSheaf X η)) :
    HoHalfTwisted L ⥤ HoHalfTwisted L :=
  w.foldr (fun p F => F ⋙ representationActions η b p.1 p.2) (𝟭 _)

variable (P) in
/-- An object that corepresents the vacuum coefficient, in the degrees in which it is exact. -/
def IsVacuumObject [IsSmoothProjectiveCurve X.hom] (θ : X.left.Modules) (y : HoHalfTwisted L) :
    Prop :=
  ∃ (F : SchemeTorsor P.toBorelTorus.torusGroup X)
    (ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory)
    (e : (QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) (d : ℤ)
    (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
        (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)),
    IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F ψ ∧ IsExponentialCrystal e ∧
      (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
        (F := F)).IsSmoothOfDimension d ∧
      IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
          (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
        ((underlyingPullback (deRhamMap ψ)).app _ e) d coeff ∧
      Nonempty (coyoneda.obj (Opposite.op y) ≅ StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff ⋙
          coyoneda.obj (Opposite.op (hoObj (structureSheaf (Prestack.point k)))))

/-- A t-structure of half-twisted crystals that is read on the charts of the gerbe. -/
def IsChartTStructure (t : TStructure (HoHalfTwisted L)) : Prop :=
  ∀ n M,
    (t.le n M ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
      (squareRootGerbe L).HasInfinitesimalLifting w →
        ∀ m > n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj M))) ∧
    (t.ge n M ↔ ∀ (w : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj w)],
      (squareRootGerbe L).HasInfinitesimalLifting w →
        ∀ m < n, IsZero ((chartCohomology w m).obj ((onGerbe L).obj M)))

end SatakeTheory.MainEquivalence

end
