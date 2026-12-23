import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.MainEquivalence.DegreeParts
import Canon.MainEquivalence.LeviType
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Types of bundles that become deep in one direction

Let `μ` be a coweight that is negative at one simple root `j₀` and vanishes at the others. The
degrees of the multiples of `-μ` give strata of bundles that come from a maximal Levi subgroup. They
are deep if there is room at the simple roots other than `j₀`.

## Main definitions

* `HopfAlgebra.CellDatum.DeepTypes`: the room, which grows without bound.
* `HopfAlgebra.CellDatum.DeepTypes.type`: the types of the strata.
* `HopfAlgebra.CellDatum.DeepTypes.below`: the bundles below a stratum.
* `HopfAlgebra.CellDatum.DeepTypes.levi`: the bundles for the Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG Filter LanglandsTheory.BunPicard
open LanglandsSpectral MainEquivalence SatakeTheory.Parabolic
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

namespace HopfAlgebra.CellDatum

/-- **Types of bundles that become deep** in the direction of `-μ`: the degrees of `q - m μ`, with
room for larger ones at the simple roots other than `j₀`. -/
structure DeepTypes {k H : Type u} {ι Λ Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup Λ] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) (q μ : Λ →+ ℤ) (j₀ : b.support) where
  /-- The room. -/
  room : ℕ → b.support → ℤ
  monotone_room : Monotone room
  room_nonneg (m : ℕ) : 0 ≤ room m
  room_self (m : ℕ) : room m j₀ = 0
  eventually_le_room (B : ℤ) : ∀ᶠ m in atTop, ∀ i ≠ j₀, B ≤ room m i
  eventually_le_sum (N : ℚ) : ∀ᶠ m : ℕ in atTop, ∀ i, N ≤ ∑ j, weightMatrix V i j *
    (q ((V j).weight 0) - m * μ ((V j).weight 0) + room m j : ℤ)

namespace DeepTypes

section Degrees

variable {k H : Type u} {ι Λ Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) (m : ℕ) (i : b.support)

/-- The degrees of the type `m`. -/
def type : ℤ :=
  q ((V i).weight 0) - m * μ ((V i).weight 0) + θ.room m i

/-- The degrees of the bundles below the stratum of the type `m`. -/
def bound : ℤ :=
  θ.type m i - ({j₀} : Set b.support).indicator 1 i

end Degrees

variable {k H Λ : Type u} {ι Y : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [AddCommGroup Λ] [AddCommGroup Y]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) (δ g m : ℕ)

/-- The bundles below the stratum of the type `m`. -/
def below : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :=
  fun e ↦ ∀ i, (restriction C e).family.LineDegreeLE (V i).c δ g (θ.bound m i)

/-- The bundles for the Levi subgroup that have the type `m`, and at the characters `χ a` of the
group the degrees of `q - m μ`. -/
def levi {r : ℕ} (κ : Fin r → H) (χ : Fin r → Λ) :
    ObjectProperty (BunPoint X (leviGroup (innerAction D.torus) μ)) :=
  fun W ↦ HasLeviType V {j₀} δ g (θ.type m) (restriction C W).family ∧
    D.HasDegreesLE V κ δ g (θ.type m) (fun a ↦ q (χ a) - m * μ (χ a)) (restriction C
      ((inducedFunctor X (leviInclusion (innerAction D.torus) μ)).obj W)).family

end DeepTypes

end HopfAlgebra.CellDatum

end
