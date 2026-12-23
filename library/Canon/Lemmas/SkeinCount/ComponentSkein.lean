/-
Lemmas only: the framed skein with a framing variable for each component.
-/
import Canon.Geometry.SkeinCount.Series

/-!
# The framed skein with a framing variable for each component

* `SkeinsOnBranes.ComponentSkein`: the framed skein with parameters in a commutative ring, the
  framing variable and the value of the unknot depending on the component of the manifold.
* `SkeinsOnBranes.framingVariable`: the framing variables in the Laurent polynomials in `z`.

This file contains lemmas and auxiliary definitions only.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The power `a_j^k` of the framing variable of the component `j`, as a Laurent polynomial in
`z`. -/
def framingVariable (j : ConnectedComponents M) (k : ℤ) : LaurentPolynomial (FramingRing M) :=
  LaurentPolynomial.C (.single (.single j k) 1)

variable [IsManifold IM ∞ M] {R : Type*} [CommRing R]

/-- The relations of the framed skein with parameters `a`, `z`, `δ`, of which `a` and `δ` depend on
the component of `M`: `L₊ - L₋ = z L₀` for the skein triples, `L' = a j L` for a positive twist in
the framing of a circle of `L` in the component `j` of `M`, and `L ⊔ O = δ j L` for a trivial circle
`O` in a ball of that component which misses `L`. -/
def componentRelators (o : Manifold.Orientation IM M) (a : ConnectedComponents M → R) (z : R)
    (δ : ConnectedComponents M → R) : Set (OrientedLinkClass IM M →₀ R) :=
  {x | ∃ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily IM bp) (hm : IsBandFamily IM bm) (hz : IsBandFamily IM bz),
      Homfly.IsFramedSkeinTriple o bp bm bz ∧
      x = .single (.mk bp hp) 1 - .single (.mk bm hm) 1 - z • .single (.mk bz hz) 1} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M) (hb : IsBandFamily IM b)
      (hc : IsBandFamily IM (Function.update b k c)), IsFramingTwistAt o b k c ∧
      x = .single (.mk _ hc) 1 - a (b k 0) • .single (.mk b hb) 1} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
      (hb : IsBandFamily IM b) (hb' : IsBandFamily IM (Fin.append b (Homfly.circleBand φ))),
      IsOrientedBall o φ ∧ Disjoint (φ '' standardBall) (bandSet b) ∧
      x = .single (.mk _ hb') 1 - δ (φ 0) • .single (.mk b hb) 1}

/-- The framed skein with parameters `a`, `z`, `δ`, of which `a` and `δ` depend on the component of
`M`. -/
def ComponentSkein (o : Manifold.Orientation IM M) (a : ConnectedComponents M → R) (z : R)
    (δ : ConnectedComponents M → R) : Type _ :=
  (OrientedLinkClass IM M →₀ R) ⧸ Submodule.span R (componentRelators o a z δ)
deriving AddCommGroup, Module R

namespace ComponentSkein

variable (o : Manifold.Orientation IM M) (a : ConnectedComponents M → R) (z : R)
  (δ : ConnectedComponents M → R)

/-- The class of a combination of framed oriented links. -/
def proj : (OrientedLinkClass IM M →₀ R) →ₗ[R] ComponentSkein o a z δ :=
  Submodule.mkQ _

/-- The class of a framed oriented link. -/
def mk (c : OrientedLinkClass IM M) : ComponentSkein o a z δ :=
  proj o a z δ (Finsupp.single c 1)

/-- Every element is the class of a combination of links. -/
theorem proj_surjective : Function.Surjective (proj o a z δ) :=
  Submodule.mkQ_surjective _

variable {o a z δ}

/-- The combinations with the class zero are those that the relations span. -/
theorem proj_eq_zero_iff {f : OrientedLinkClass IM M →₀ R} :
    proj o a z δ f = 0 ↔ f ∈ Submodule.span R (componentRelators o a z δ) :=
  Submodule.Quotient.mk_eq_zero _

end ComponentSkein

end SkeinsOnBranes

end
