/-
The bangle, the band and the bracelet of a simple loop or of a simple arc on a marked surface,
as members of the rational vector space on the curve diagrams.
-/
import Canon.MarkedSurface.LoopBand
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Bangles, bands and bracelets

Let `Σ = (S, M)` be a marked surface, `D(Σ)` the set of the curve diagrams on `Σ` and `QD(Σ)`
the rational vector space with basis `D(Σ)`.  A simple loop `L` and an integer `k > 0` give
three members of `QD(Σ)`:

* the bangle `Bang_k(L)`, the diagram of `k` parallel copies of `L`;
* the band `Band_k(L)`, the average of the `k!` diagrams got from `k` parallel copies of `L`,
  cut across, by joining the `k` ends on one side of the cut to the `k` ends on the other side
  in all ways;
* the bracelet `Brac_k(L)`, the taut loop that runs `k` times around `L`.

For `k = 0` they are `1`, `1` and `2`, where `1` is the empty diagram.  For a simple arc `A`
between marked points and `k > 0` the three coincide: each is the `k`-th power of `A`, the
diagram of `k` parallel copies of `A`.

Here a diagram is a subset of `S`, and `QD(Σ)` is the space `Diagram M →₀ ℚ` of the finitely
supported rational functions on the diagrams.

## Main definitions

* `MarkedSurface.IsSimpleArc M A`: the subset `A` is a simple arc between marked points.
* `MarkedSurface.IsArcPower M A k K`: the subset `K` consists of `k` parallel copies of `A`.
* `MarkedSurface.IsBangleBandBracelet M C k x y z`: the members `x`, `y`, `z` of `QD(Σ)` are a
  `k`-th bangle, band and bracelet of the simple loop or simple arc `C`.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The subset `A` of `S` is a *simple arc* of the marked surface `(S, M)`: a curve diagram with
a single component, which is an arc between marked points, has no double point, and is not
trivial.  In terms of the image: `A` is a curve diagram, `A` without the marked points is
connected and some marked point lies on `A` (one component, an arc and not a loop), `A` has no
crossing, and `A` has no embedded monogon at a marked point (it is not an arc from a marked
point back to itself that bounds a disc without further marked points). -/
def IsSimpleArc (M A : Set S) : Prop :=
  IsCurveDiagram M A ∧ IsConnected (A \ M) ∧ (A ∩ M).Nonempty ∧
    (∀ p, ¬ (p ∈ A ∧ p ∉ M ∧ PlanarAt A p cross)) ∧
    ¬ HasMonogon M A

/-- The subset `K` of `S` consists of `k` *parallel copies* of the arc `A` of the marked surface
`(S, M)`: it is the union of `k` subsets `P 0, …, P (k - 1)`, each ambient isotopic to `A`
relative to the marked points, no two of which meet outside the marked points.  The copies
share the marked end points of `A`, which every isotopy fixes. -/
def IsArcPower (M A : Set S) (k : ℕ) (K : Set S) : Prop :=
  ∃ P : Fin k → Set S, (∀ i, AmbientIsotopic M A (P i)) ∧
    Pairwise (fun i j => P i ∩ P j ⊆ M) ∧ K = ⋃ i, P i

/-- The members `x`, `y`, `z` of `QD(Σ)`, the rational vector space with basis the curve
diagrams of the marked surface `Σ = (S, M)`, are a *`k`-th bangle*, a *`k`-th band* and a
*`k`-th bracelet* of the curve `C`: `x = Bang_k(C)`, `y = Band_k(C)` and `z = Brac_k(C)`.

* For a simple loop `C` and `k > 0`: `x` is a diagram of `k` parallel copies of `C`; `y` is the
  average `(1 / k!) ∑ D σ` over the `k!` permutations `σ` of the diagrams `D σ` got from `k`
  parallel copies of `C` cut across a short interval, by joining the end `j` on one side of the
  cut to the end `σ j` on the other side, all in one annular neighbourhood of `C`; `z` is a
  diagram that runs `k` times around `C` in an annular neighbourhood, tautly, with `k - 1`
  crossings.
* For a simple loop `C` and `k = 0`: `x = 1`, `y = 1` and `z = 2`, where `1` is the empty
  diagram.
* For a simple arc `C` between marked points and `k > 0`: `x = y = z` is a diagram of `k`
  parallel copies of `C`, which meet only in the marked end points: the `k`-th power of `C`.

See more: thurston-positive-basis-skein p.4
See more: thurston-positive-basis-skein p.4
Convention: `QD(Σ)` is `Diagram M →₀ ℚ`, a diagram being its image, not an isotopy class, so the relation holds for every choice of copies, annulus, cut, joining arcs and bracelet; `⟨A⟩ ^ k` is the diagram of `k` parallel copies of the arc `A`; for an arc and `k = 0` (not in the source) it fails. -/
def IsBangleBandBracelet (M C : Set S) (k : ℕ) (x y z : Diagram M →₀ ℚ) : Prop :=
  (IsSimpleLoop M C ∧ k = 0 ∧ ∃ E : Diagram M, (E : Set S) = ∅ ∧
      x = Finsupp.single E 1 ∧ y = Finsupp.single E 1 ∧ z = Finsupp.single E 2) ∨
    (IsSimpleLoop M C ∧ 0 < k ∧
      (∃ K : Diagram M, IsBangle M C k K ∧ x = Finsupp.single K 1) ∧
      (∃ (φ : Circle × ℝ → S) (θ : ℝ) (t : Fin k → ℝ) (D : Equiv.Perm (Fin k) → Diagram M),
        (∀ σ, IsBandDiagram M C φ θ t σ (D σ)) ∧
          y = ∑ σ, Finsupp.single (D σ) (k.factorial : ℚ)⁻¹) ∧
      ∃ B : Diagram M, IsBracelet M C k B ∧ z = Finsupp.single B 1) ∨
    (IsSimpleArc M C ∧ 0 < k ∧ ∃ K : Diagram M, IsArcPower M C k K ∧
      x = Finsupp.single K 1 ∧ y = Finsupp.single K 1 ∧ z = Finsupp.single K 1)

end MarkedSurface
