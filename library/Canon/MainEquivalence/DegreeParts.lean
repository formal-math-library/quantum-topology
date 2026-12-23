import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.GerbeChart
import Canon.MainEquivalence.BorelForm
import Canon.MainEquivalence.CohomologyBound
import Canon.MainEquivalence.ContractingChart

/-!
# Bundles with bounded degrees

The lines of the characters of a group have degrees for each bundle on a curve. Values for them and
bounds for the first cohomology of fundamental representations give an open part of the stack of
bundles. If the bounds are large enough, they are bounds for the degrees of the highest weights. A
sequence of such parts exhausts the stack.

## Main definitions

* `HopfAlgebra.CellDatum.HasDegreesLE`: bundles with given bounds.
* `MainEquivalence.DeepSequence`: sequences of bounds that are large enough.
* `MainEquivalence.DeepSequence.HasFiniteTypes`: those with finitely many bounds up to twists.
* `MainEquivalence.DeepSequence.part`: the union of the first parts.
-/

noncomputable section

universe u

open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG CategoryTheory
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

variable {k H : Type u} {ι X Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] {D : HopfAlgebra.CellDatum k H ι X Y} {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ} (κ : Fin r → H) (δ g : ℕ)

/-- The first cohomology for the whole representation `V i` has the bound of a line of degree `θ i`,
and the lines of the characters `κ a` have the degrees `d a`. Here `g` is the genus of the curve and
`δ` the degree of the coordinate.

A bundle has a line of the highest weight of `V i` only in a Borel form. The bound implies that this
line has at most the degree `θ i` (`FundamentalRep.degree_le_of_lineDegreeLE`). The converse holds
for reduced Borel forms if `θ` is deep in the dominant cone (`exists_forall_lineDegreeLE_iff`), as
in a `DeepSequence`. For other `θ` the bound says more, since the other weights count too: the
trivial bundle, whose lines have degree `0`, need not have the bounds `0`. -/
structure HopfAlgebra.CellDatum.HasDegreesLE (θ : b.support → ℤ) (d : Fin r → ℤ)
    {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R) :
    Prop where
  weight_le (i : b.support) : T.LineDegreeLE (V i).c δ g (θ i)
  character_le (a : Fin r) : T.LineDegreeLE (fun _ _ : Fin 1 ↦ κ a) δ g (d a)
  le_character (a : Fin r) : T.LineDegreeLE (fun _ _ : Fin 1 ↦ antipode k (κ a)) δ g (-d a)

namespace MainEquivalence

/-- Bounds `θ m` and degrees `d m`, for `m` in a set `S` of numbers. For the matrix `A` the bounds
are at least `N`. The vectors below `θ m` that lie below no earlier bound with the same degrees are
those that agree with `θ m` on `J m`. If a vector `ζ` lies above one of them and is at least `limit`
for `A`, then it lies above `θ m`. -/
structure DeepSequence {I : Type*} [Fintype I] (A : I → I → ℚ) (N : ℚ) (r : ℕ) where
  /-- The numbers that count. -/
  S : Set ℕ
  /-- The bounds. -/
  θ : ℕ → I → ℤ
  /-- The degrees. -/
  d : ℕ → Fin r → ℤ
  /-- The places where the bound is reached. -/
  J : ℕ → Set I
  deep (m : ℕ) (hm : m ∈ S) (i : I) : N ≤ ∑ j, A i j * θ m j
  forall_not_le_iff (m : ℕ) (hm : m ∈ S) (t : I → ℤ) (ht : t ≤ θ m) :
    (∀ l ∈ S, l < m → d l = d m → ¬t ≤ θ l) ↔ ∀ j ∈ J m, t j = θ m j
  /-- The number in the last condition. -/
  limit : ℚ
  le_of_deep (m : ℕ) (hm : m ∈ S) (t : I → ℤ) (ht : t ≤ θ m) (hJ : ∀ j ∈ J m, t j = θ m j)
    (ζ : I → ℤ) (hζ : t ≤ ζ) (h : ∀ i, limit ≤ ∑ j, A i j * ζ j) : θ m ≤ ζ
  exists_le (t : I → ℤ) (c : Fin r → ℤ) : ∃ m ∈ S, d m = c ∧ t ≤ θ m

/-- Up to twists the sequence has finitely many bounds: those for `m` are the ones for one of
finitely many `m₀` and `δ` times the values of a cocharacter `ν`, which is orthogonal to the simple
roots outside `J m` and not negative on the others. -/
def DeepSequence.HasFiniteTypes {N : ℚ}
    (q : DeepSequence (HopfAlgebra.CellDatum.weightMatrix V) N r) (χ : Fin r → X) : Prop :=
  ∃ E : Finset ℕ, ∀ m ∈ q.S, ∃ m₀ ∈ E, m₀ ∈ q.S ∧ q.J m = q.J m₀ ∧ ∃ ν : X →+ ℤ,
    (∀ j ∉ q.J m, ν (D.P.root j) = 0) ∧ (∀ j : b.support, 0 ≤ ν (D.P.root j)) ∧
    (∀ i, q.θ m i = q.θ m₀ i + δ * ν ((V i).weight 0)) ∧ ∀ a, q.d m a = q.d m₀ a + δ * ν (χ a)

/-- The bundles with one of the first `m` bounds of a sequence. -/
def DeepSequence.part {A : b.support → b.support → ℚ} {N : ℚ} (q : DeepSequence A N r)
    [IsAlgClosed k] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) (m : ℕ) :
    ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :=
  (bunStack X _).unionPart fun (l : {l // l ∈ q.S ∧ l < m}) e ↦
    D.HasDegreesLE V κ δ g (q.θ l) (q.d l) (restriction C e).family

end MainEquivalence

end
