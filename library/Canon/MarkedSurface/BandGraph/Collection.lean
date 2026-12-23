/-
Compatible collections of arcs and essential loops, and the elements of the curves.
-/
import Canon.MarkedSurface.BandGraph.LoopElement
import Canon.MarkedSurface.SnakeGraph.Crossing
import Canon.MarkedSurface.SnakeGraph.Graph
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Compatible collections of arcs and loops

A collection of arcs and essential loops with multiplicities, no two of which cross, gives the
product of the powers of their elements, and, reading a multiplicity `k` of a loop as its
`k`-th bracelet, the product in which the power of a loop is replaced by a normalised Chebyshev
polynomial with coefficient.

Every generalized arc and closed loop, which may cross itself, has an element: the sum over the
perfect matchings of the snake graph of an arc, or over the good matchings of the band graph of a
loop. A contractible kink changes the sign, a curve that cuts out a contractible monogon has `0` and
a contractible loop `-2`. That the element is unique on a surface without punctures is
`MarkedSurface.existsUnique_isCurveElement`.

## Main definitions

* `MarkedSurface.CurveClass.Noncrossing`: two arcs or loops do not cross.
* `MarkedSurface.CompatibleCollection I M`: the collections.
* `MarkedSurface.IsCurveElement R S₀ c z`: `z` is the element of the curve `c`.
* `MarkedSurface.CompatibleCollection.bangleProd`: the product over a collection.
* `MarkedSurface.CompatibleCollection.braceletProd`: that with Chebyshev polynomials of the loops.
-/

open scoped Manifold

noncomputable section

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (M : Finset S)

/-- The classes of curves of a collection: an arc or an essential loop. -/
abbrev CurveClass : Type _ := Arc I M ⊕ EssentialLoop I M

variable {I M}

/-- The set `C` represents the class of curves `a`. -/
def CurveClass.IsRepresentative (a : CurveClass I M) (C : Set S) : Prop :=
  Sum.elim (fun γ : Arc I M => γ.IsRepresentative C)
    (fun ℓ : EssentialLoop I M => ℓ.IsRepresentative C) a

/-- Two classes of arcs or loops *do not cross*: they are equal, or representatives of them meet
only in marked points.

See more: msw-bases-cluster-algebras p.19
Convention: a class does not cross itself, its members being simple; copies of one curve can be moved apart. -/
def CurveClass.Noncrossing (a b : CurveClass I M) : Prop :=
  a = b ∨ ∃ C C', a.IsRepresentative C ∧ b.IsRepresentative C' ∧ C ∩ C' ⊆ ↑M

variable (I M) in
/-- The *compatible collections*: the finite collections, with multiplicities, of arcs and
essential loops, no two of which cross. Read as bangle collections they are the collections
`C°`; reading a loop of multiplicity `k` as one copy of its `k`-th bracelet gives exactly the
collections `C`, as there each loop occurs in at most one bracelet and no bracelet twice.

See more: msw-bases-cluster-algebras p.19
Convention: a collection is its function of multiplicities on isotopy classes, `0` meaning absent; boundary segments are no members. -/
def CompatibleCollection : Type _ :=
  {μ : CurveClass I M →₀ ℕ // (μ.support : Set (CurveClass I M)).Pairwise CurveClass.Noncrossing}

/-- The product of the values of the members of a collection, with multiplicities, for values
`a` on arcs and `u` on loops in a commutative ring. -/
def CompatibleCollection.bangleProd {A : Type*} [CommRing A] (a : Arc I M → A)
    (u : EssentialLoop I M → A) (μ : CompatibleCollection I M) : A :=
  μ.1.prod fun c k => Sum.elim a u c ^ k

/-- The product in which an arc of multiplicity `k` enters by the `k`-th power and a loop by
`T k` of its value, where, with `Y` the coefficient of the loop, `T 1 = u`, `T 2 = u² - 2 Y` and
`T (k + 2) = u T (k + 1) - Y T k`: the Dickson polynomials of the first kind. -/
def CompatibleCollection.braceletProd {A : Type*} [CommRing A] (a : Arc I M → A)
    (u Y : EssentialLoop I M → A) (μ : CompatibleCollection I M) : A :=
  μ.1.prod fun c k =>
    Sum.elim (fun γ => a γ ^ k)
      (fun ℓ => (Polynomial.dickson 1 (Y ℓ) k).eval (u ℓ)) c

section Elements

open ClusterAlgebra Cluster
open scoped Classical

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M} {P : Type*} [CoefficientSemifield P]
  {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- The element `z` is `∑ x(Q) y(Q) / (s · cross)` for the snake graph of `q`: the sum runs over
the perfect matchings `Q`, with weight `x(Q)` and height monomial `y(Q)`, `s` is the sum `⊕ y(Q)` in
the semifield and `cross` the product of the variables of the crossed arcs. -/
def IsMatchingQuotient (S₀ : SemifieldSeed P F ι) {Δ E' : Type*} {side : Δ → Fin 3 → ι ⊕ E'}
    {d : ℕ} (q : CrossingPath side d) (Pmin : Finset q.SnakeEdge)
    (J : Finset q.SnakeEdge → Finset (Fin d)) (s : P) (z : F) : Prop :=
  q.IsMinimalMatching Pmin ∧ (∀ Q, q.IsPerfectMatching Q → q.IsHeightSet Pmin Q (J Q)) ∧
    (s : WithZero P) =
      ∑ Q ∈ q.perfectMatchings, ((∏ j ∈ J Q, S₀.y (q.label j) : P) : WithZero P) ∧
    SemifieldSeed.coeff s * (∏ j, S₀.x (q.label j)) * z =
      ∑ Q ∈ q.perfectMatchings,
        SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * q.matchingWeight S₀.x Q

/-- The path `γ` is homotopic with fixed ends to one that passes through the triangles of `q`. -/
def CrossingPath.FollowsPath {R : Realisation o T} {d : ℕ}
    (q : CrossingPath R.triangulation.side d) {a b : S} (γ : Path a b) : Prop :=
  ∃ (η : Path a b) (t : Fin (d + 2) → ℝ) (h : Fin (d + 1) → ℝ → Fin 3 → ℝ),
    γ.Homotopic η ∧ q.PassesThrough η.extend t h

/-- An arc is a generalized arc. -/
instance : Coe (Arc (𝓡∂ 2) M) (Arc (𝓡∂ 2) M ⊕
    ((Σ a b : M, Path (a : S) b) ⊕ C(Circle, {x : S // x ∉ (↑M : Set S)})) × ℕ) := ⟨Sum.inl⟩

/-- The element `z` of the field of the seed `S₀` is the element `x_c` of the curve `c`, a
generalized arc or closed loop, in the triangles `R` of a surface without punctures. The curve is
the class of an arc, an essential loop, or any curve, which may cross itself. The last is given by
the number `kinks` of its contractible kinks, each of which changes the sign, and by what is left
when they are removed, up to homotopy: a path between marked points or a map of the circle off them.

* An arc `T i` of the triangulation has the variable `x i`, and a boundary segment has `1`.
* A path that contracts, so that it cuts out a contractible monogon, has `0`.
* Any other generalized arc has `∑ x(Q) y(Q) / (s · cross)`, summed over the perfect matchings `Q`
  of its snake graph, that of a homotopic path with the fewest crossings.
* A contractible loop has `-2`, and any other closed loop the corresponding sum over the good
  matchings of its band graph.

See more: msw-bases-cluster-algebras p.20
See more: msw-bases-cluster-algebras p.19
See more: msw-bases-cluster-algebras p.18
Convention: all marked points on the boundary is part of the condition, so no triangle is self-folded. Curves count up to homotopy, with the number `kinks` of kinks removed. An arc of `T` has the value `x i`, a boundary segment `1`. Over any semifield the sum is divided by `s`, `1` for principal coefficients. -/
def IsCurveElement (R : Realisation o T) (S₀ : SemifieldSeed P F ι)
    (c : (Arc (𝓡∂ 2) M ⊕
      ((Σ a b : M, Path (a : S) b) ⊕ C(Circle, {x : S // x ∉ (↑M : Set S)})) × ℕ) ⊕
        EssentialLoop (𝓡∂ 2) M) (z : F) : Prop :=
  (∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) ∧ match c with
  | .inl (.inl γ) => (∃ i, T i = γ ∧ z = S₀.x i) ∨
      γ ∉ Set.range T ∧ ∃ (d : ℕ) (q : CrossingPath R.triangulation.side d) (Pmin : _) (J : _)
        (s : P), q.IsCrossingSequence γ ∧ IsMatchingQuotient S₀ q Pmin J s z
  | .inl (.inr (.inl ⟨a, _, γ⟩, kinks)) => ∃ x, z = (-1) ^ kinks * x ∧
      ((∃ η, γ.Homotopic η ∧ (∀ t, η t = a) ∧ x = 0) ∨
      (∃ η e, γ.Homotopic η ∧
        Set.BijOn η (Set.Ioo 0 1) (Subtype.val '' R.triangulation.edgeSet e) ∧
        x = Sum.elim S₀.x (fun _ => 1) e) ∨
      ∃ (d : ℕ) (q : CrossingPath R.triangulation.side d) (Pmin : _) (J : _) (s : P),
        0 < d ∧ q.FollowsPath γ ∧
        (∀ (d' : ℕ) (q' : CrossingPath R.triangulation.side d'), q'.FollowsPath γ → d ≤ d') ∧
        IsMatchingQuotient S₀ q Pmin J s x)
  | .inl (.inr (.inr ζ, kinks)) => IsLoopElement R S₀ ζ kinks z
  | .inr ℓ => ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 z

end Elements

end MarkedSurface

end
