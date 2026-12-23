import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KeptCoordinates

/-!
# Sheaves on chains of modifications with a point of affine space

A sheaf on the chains of Hecke actions with a datum, such as a point of affine space, is half-twisted
when the loops that change the signs of the roots on the curve act on it by negation.  Its colours
are pulled back when they are sheaves on the chains without the datum.

## Main definitions

* `MainEquivalence.IsHalfTwistedDatum g x`
* `MainEquivalence.HasPulledBackColours χ hχ n x`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Half-twisted sheaves on chains with a datum**: the loops that change the signs of the roots of
the chain on the curve act by negation. -/
def IsHalfTwistedDatum {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {M : SSet.{u + 1}}
    (g : M ⟶ (globalAutomorphicPoints χ hχ).left) (x : (globalDatumSheaves g) _⦋0⦌) : Prop :=
  let ω := globalDatumOperations g
  let P := partPoints ω x.1
  let q : P ⟶ _ := pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω
  let r : P ⟶ _ := pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω
  ∀ e : P _⦋1⦌, q.app _ e = (nerve (SubOperation HeckeActionOperad.toFinPtd x.1)).σ 0
      ((nerve (SubOperation HeckeActionOperad.toFinPtd x.1)).δ 1 (q.app _ e)) →
    IsGlobalNegationLoop χ hχ ((r ≫ dgPointsOverMap g rfl).app _ e) →
    Prestack.IsNegationEdge ((r ≫ globalDatumAlgebras g).app _ (P.δ 1 e))
      (x.2.1.app _ (P.δ 1 e)) (x.2.1.app _ e)

variable (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- **The sheaves on chains with a point of affine space.** -/
abbrev coordinateFamily : SSet.{u + 1} :=
  globalDatumSheaves (globalCoordinateSpace χ hχ n).hom

/-- The colours of a sheaf on chains with a point of affine space are pulled back. -/
def HasPulledBackColours (x : (coordinateFamily χ hχ n) _⦋0⦌) : Prop :=
  ∃ (w : (localHeckeSheaves k H X) _⦋0⦌)
    (e : SSet.Edge ((datumSheaves.fromChains (coordinateSpace k H X n).hom).app _ w)
      ((globalDatumSheaves.keepColours (keptCoordinates χ hχ n)
        (keptCoordinates_hom χ hχ n)).app _ x)), IsInvertibleEdge e

end MainEquivalence
