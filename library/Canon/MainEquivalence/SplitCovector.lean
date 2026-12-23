import Canon.MainEquivalence.PointValues
import Canon.MainEquivalence.SplitPair

/-!
# Split covectors of the stack of bundles

Let `G` be a reductive group with a base of its roots. A split pair, a divisor with values in the
coweights and differentials for the simple roots, is a bundle induced from the torus with a
covector of the stack of bundles: in a rational frame the covector is a sum of coordinates at the
simple roots with these differentials as coefficients. We define covectors of this form, also with
further roots and with other frames on the discs.

## Main definitions

* `SatakeTheory.MainEquivalence.IsAdapted`: frames on a disc that are adapted to a rational frame.
* `SatakeTheory.MainEquivalence.RootPair`: split pairs for the simple roots.
* `SatakeTheory.MainEquivalence.IsCovectorAt`: covectors in a rational frame.
* `SatakeTheory.MainEquivalence.IsSplitCovector`: the covectors of split pairs.
* `SatakeTheory.MainEquivalence.IsVacuumCovector`: those of pairs without zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry AlgebraicSet
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra CurveField KaehlerDifferential
  Opposite
open DerivedGeometry.ClassicalPrestack
open Multiplicative (ofAdd)
open scoped LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι]
  (D : CellDatum k H ι Λ Y)
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- **A frame on a disc that is adapted** to a rational frame `s` and a covector: `s` is this frame,
moved by an element of `U` and the translation given by the divisor `d`, and in `s` the covector is
the sum of the coordinates at the roots with the differentials `η` as coefficients. -/
def IsAdapted (U : Subgroup (LoopGroup k H k)) (d : Place k (FunctionField X) →₀ (Λ →+ ℤ))
    (η : ι → Ω[FunctionField X⁄k])
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H)))
    (s : RationalFrame X ⟨.of k k, T⟩) {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
    (r : DiscFrame ht ⟨.of k k, T⟩) : Prop :=
  ∃ (u : LoopGroup k H k) (y : Y) (f : ι → FunctionField X),
    u ∈ U ∧ (∀ m, d (FunctionField.place x) m = D.P.toLinearMap m y) ∧
    (∀ i, f i • KaehlerDifferential.D k (FunctionField X) (FunctionField.ofGerm t) = η i) ∧
    IsLoop s r (u * D.tpow (ofAdd y)) ∧
    ∀ (c : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩), loopForm r ξ (tangentAdjoint (u * D.tpow (ofAdd y))
      (bigCellTangent D.isRootHom (c, a))) =
        ∑ i, (a i * FunctionField.expansion ht (f i)).coeff (-1)

variable (X) in
/-- Split pairs of a curve for the simple roots. -/
abbrev RootPair (b : D.P.Base) :=
  SplitPair k (FunctionField X) fun i : b.support ↦ -D.P.root i

variable {D} {b : D.P.Base}

/-- **A covector of the stack of bundles in a rational frame**: a sum of coordinates at the roots in
`Φ`, with the differentials of a split pair at the simple ones. The frames on the discs are moved by
elements of `U` and the divisor of the pair. -/
def IsCovectorAt (U : Subgroup (LoopGroup k H k)) (Φ : Set ι) (p : RootPair X D b)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))) :
    Prop :=
  ∃ (s : RationalFrame X ⟨.of k k, T⟩) (η : ι → Ω[FunctionField X⁄k]),
    (∀ i : b.support, η i = p.form i) ∧ (∀ i ∉ Φ, η i = 0) ∧
    ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
      ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsAdapted D U p.divisor η ξ s r

/-- **The covector of a split pair**: the bundle is induced from the torus, and the covector is a
sum of coordinates at the simple roots. -/
def IsSplitCovector (p : RootPair X D b)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))) :
    Prop :=
  IsCovectorAt ⊥ b.support p ξ

variable (D b) in
/-- **Vacuum covectors**: the covectors of the split pairs without zeros. -/
def IsVacuumCovector
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))) :
    Prop :=
  ∃ p : RootPair X D b, (∀ i y, p.zeros i y = 0) ∧ IsSplitCovector p ξ

end SatakeTheory.MainEquivalence

end
