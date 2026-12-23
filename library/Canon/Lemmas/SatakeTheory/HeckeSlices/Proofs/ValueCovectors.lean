import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeVariety
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TuplePoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedModifications
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals

/-!
# Functors whose values have the covectors of modifications

A functor from half-twisted crystals on bundles to those with a point of the curve may be given by
modifications of the bundles with lattices in the variety of a weight.  Then the characteristic
covectors of its values, on the parameters of a versal bundle, come from those of the crystal at the
modifications.

## Main definition

* `SatakeTheory.HeckeSlices.HasModifiedCovectors`
-/

noncomputable section

universe u

open ClassicalLanglands CategoryTheory AlgebraicGeometry Limits LanglandsStatement DerivedGeometry
  HopfAlgebra SatakeTheory.CoarseFunctor SatakeTheory.Transforms SatakeTheory.OpenWindow
  SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement.PuncturedDiscData
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {L : StackLine (bunStack X (hopfGroup k H))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Functors whose values have the covectors of modifications.**  At a versal bundle the
characteristic covectors of the value come from those of the crystal at modifications with lattices
in the variety of `-l`.  Conversely a covector is characteristic for the value if its compatible
modifications lie over finitely many points of some open set and all modifications over one point
have, over larger fields, characteristic covectors with the same pullback. -/
def HasModifiedCovectors (T : BorelTorus k H Λ) (l : Λ →+ ℤ)
    (Φ : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))) : Prop :=
  ∃ (ρ : MatrixRealisation k H) (N : ℕ) (_ : ρ.IsBounded N (T.loopPoint (-l)))
    (U₁ O₁ : (schubertScheme T ρ N (-l)).left.Opens) (_ : HasLoop (schubertι T ρ N (-l)) U₁),
    O₁ ≤ U₁ ∧ O₁ ≠ ⊥ ∧
    ∀ {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
      (c : FramedPoint hV hs (squareRootGerbeProj L)), c.IsVersal (2 * N) →
      Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)) →
      ∀ {F : HoHalfTwisted L} {A : Type u} [CommRing A] [IsNoetherianRing A] [Algebra k A]
        (α : A →ₐ[k] End ((onGerbe L).obj F)) (β : A →ₐ[k] End ((onGerbeProd L _).obj (Φ.obj F))),
        (∀ a, ∃ f : F ⟶ F, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map (Φ.map f) = β a) →
        ∀ {y : (schemePoints (testScheme (bundleAt c.point).algebra)).obj}
          [IsDomain ((schemePoints _).p.obj y)] {χ : A →ₐ[k] (schemePoints _).p.obj y}
          {ξ : Covector y}, IsField ((schemePoints _).p.obj y) →
          let β' := mapAction (Crystals.pull (tupleFunctor c.point c.position))
            (mapAction (Crystals.ofStable _) β)
          let i := schubertι T ρ N (-l)
          let IsComp U (w : (typedRoots c.frame i U L).obj) := IsCompatiblePoint
            (typedBase c.frame i U L) (typedKind c.frame i U L) (typedResult c.frame i U L)
              (mapAction (Crystals.ofStable _) α) χ ξ w
          (Crystals.IsCharacteristic β' χ ξ → ∃ U, HasLoop i U ∧ ∃ w, IsComp U w) ∧
          ∀ S : Set (schubertScheme T ρ N (-l)).left, S.Finite → S ⊆ O₁ →
            (∀ U, HasLoop i U → ∀ w, IsComp U w →
              U.ι '' support ((typedKind c.frame i U L).obj w) ⊆ S) →
            ∀ {e} (m : y ⟶ ((typedInclusion (bundleAt c.point).algebra U₁).comp
                (schemeMap prod.fst)).obj e), IsField ((schemePoints _).p.obj e) →
              (∀ (w : (typedRoots c.frame i U₁ L).obj)
                (n : e ⟶ (typedRootForget c.frame i U₁ L).obj w),
                IsField ((typedRoots c.frame i U₁ L).p.obj w) → ∃ v, ∃ f : w ⟶ v,
                  IsEqualPoint (typedBase c.frame i U₁ L) (typedResult c.frame i U₁ L)
                    (mapAction (Crystals.ofStable _) α) χ ξ
                    (m ≫ ((typedInclusion (bundleAt c.point).algebra U₁).comp
                      (schemeMap prod.fst)).map (n ≫ (typedRootForget c.frame i U₁ L).map f))) →
              Crystals.IsCharacteristic β' χ ξ

end SatakeTheory.HeckeSlices

end
