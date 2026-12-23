import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.AdicImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology

/-!
# Direct images and the weights of the `ℓ`-adic cohomology of webs

The direct images for the pivots of webs commute with the Frobenius automorphism. So they restrict
to the parts of the cohomology with given weights.

## Main definitions

* `WebsterWilliamson.QuotientStack.ChernClasses.weightPivotImage`: the direct images for pivots on
  the part of weight `v`.
* `WebsterWilliamson.QuotientStack.ChernClasses.pivotImage`: the direct images for pivots in the
  parts of weight `p` of the cohomology in the degrees `p - l`.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open scoped DirectSum

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- Direct images for pivots commute with an endomorphism, if those for coordinates do. -/
theorem FlagTheory.CoordinateImage.pivotPush_app {k R : Type} [Field k] [CommRing R]
    {T : FlagTheory.{w} k R} {I : T.CoordinateImage} {φ : T.Endomorphism}
    (h : ∀ {S : QuotientStack k} {U : OpenPart S} {m : ℕ} (D : U.Coordinates m)
      (y : T.H (Weil.openSubstack U)), I.push D (φ.app _ y) = φ.app _ (I.push D y))
    {N : ℕ} {V : Web N} {p : V.Pivot} (hp : Function.Injective (V.edge (V.left p.vertex)))
    (y : T.H (p.web.stack k)) :
    I.pivotImage.push p hp (φ.app _ y) = φ.app _ (I.pivotImage.push p hp y) :=
  (congrArg (I.push _) (φ.app_pull (p.isAffineBundle_elimination k).isSmooth y).symm).trans (h _ _)

namespace ChernClasses

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {b : ℤ} {ε : ℕ}

/-- The direct images for coordinates commute with the Frobenius automorphism. -/
theorem push_frobenius (hε : ε ≤ 1) {S : QuotientStack k} {U : OpenPart S} {m : ℕ}
    (D : U.Coordinates m) (y : (c.flagTheory b hε).H (Weil.openSubstack U)) :
    (c.coordinateImage b hε).push D ((c.frobenius b hε).app _ y) =
      (c.frobenius b hε).app _ ((c.coordinateImage b hε).push D y) :=
  c.gysinSum_frobenius D y

variable {N : ℕ}

variable (K : Type) [Field K] [CharZero K] [Algebra ℤ_[ℓ] K]

variable (b) in
/-- The direct images for pivots on the part of weight `v`. -/
def weightPivotImage (hε : ε ≤ 1) (v : ℤ) : (c.weightTheory b hε K v).PivotImage (N := N) :=
  ((c.coordinateImage b hε).pivotImage.baseChange K).part (fun _ hp ↦
    FlagTheory.PivotImage.baseChange_push_app
      (FlagTheory.CoordinateImage.pivotPush_app (c.push_frobenius hε) hp) K) _

/-- The direct images for pivots in the parts of weight `p` of the cohomology in the degrees
`p - l`. -/
def pivotImage (l : ℤ) : (c.cohomologyTheory K l).PivotImage (N := N) :=
  c.weightPivotImage _ K _ 0

end ChernClasses

end WebsterWilliamson.QuotientStack
