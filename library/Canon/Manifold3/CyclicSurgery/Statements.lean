/-
The cyclic surgery theorem of Culler, Gordon, Luecke and Shalen: statements.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.DehnFilling
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.SlopeDistance
import Canon.Knot.Peripheral
import Canon.Knot.TorusKnot
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The cyclic surgery theorem

Let `M` be a compact, connected, orientable, irreducible 3-manifold whose boundary is one torus,
and which has no Seifert fibration.  Two slopes whose fillings have cyclic fundamental group are
at distance at most one, so there are at most three of them.  For a knot of the 3-sphere that is
no torus knot, every surgery other than the trivial one with cyclic fundamental group is
integral.

A slope on the boundary torus is a pair of coprime integers, the coordinates in the meridian and
longitude of the parametrisation of the torus, up to a common sign.
-/

open scoped Manifold ContDiff
open Metric

namespace Manifold3

universe u

/-- **Cyclic surgery theorem.** Let `M` be a compact, connected, orientable 3-manifold whose
boundary is a single torus `T`.  Suppose that `M` is irreducible and admits no Seifert fibration.
Let `r₁` and `r₂` be slopes on `T`, given by coprime coordinates, and let `W₁` and `W₂` be the
Dehn fillings of `M` along them.  If `π₁(W₁)` and `π₁(W₂)` are cyclic, the trivial group
included, then the distance of `r₁` and `r₂` is at most `1`.

Catalogue: qt-thm-w-cyclic-surgery-theorem-distance-bound-for-cyclic
Convention: M carries a smooth atlas (in dimension 3 no restriction) and its boundary torus a parametrisation, in whose basis a slope is a coprime pair up to sign; a filling is any space obtained by the gluing.
First proved or stated (we believe): Culler, Gordon, Luecke, Shalen (1987), Dehn surgery on knots. -/
theorem slopeDistance_le_one_of_isCyclic {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r₁ r₂ : ℤ × ℤ)
    (h₁ : IsCoprime r₁.1 r₁.2) (h₂ : IsCoprime r₂.1 r₂.2)
    (W₁ : Type u) [TopologicalSpace W₁] (W₂ : Type u) [TopologicalSpace W₂]
    (hW₁ : IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
      (fun _ => T.curve 0 r₁.1 r₁.2) W₁)
    (hW₂ : IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
      (fun _ => T.curve 0 r₂.1 r₂.2) W₂)
    (x₁ : W₁) (hc₁ : IsCyclic (FundamentalGroup W₁ x₁))
    (x₂ : W₂) (hc₂ : IsCyclic (FundamentalGroup W₂ x₂)) :
    slopeDistance r₁ r₂ ≤ 1 :=
  sorry

/-- **At most three cyclic slopes.** Let `M` be a compact, connected, orientable 3-manifold whose
boundary is a single torus `T`.  Suppose that `M` is irreducible and admits no Seifert fibration.
Then there are at most three slopes on `T` along which a Dehn filling of `M` has cyclic
fundamental group, the trivial group included: of any four such slopes, two coincide.

Catalogue: qt-thm-w-at-most-three-cyclic-dehn-filling-slopes-cyclic
Convention: M carries a smooth atlas (in dimension 3 no restriction) and its torus a parametrisation; a slope is a coprime pair up to sign in its basis, and "at most three" says that of any four pairs with such fillings two agree up to sign.
First proved or stated (we believe): Culler, Gordon, Luecke, Shalen (1987), Dehn surgery on knots. -/
theorem exists_eq_or_eq_neg_of_four_isCyclic {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsf : IsEmpty (SeifertFibration M)) (T : BoundaryTori M 1) (r : Fin 4 → ℤ × ℤ)
    (hr : ∀ i, IsCoprime (r i).1 (r i).2)
    (hc : ∀ i, ∃ (W : Type u) (_ : TopologicalSpace W) (x : W),
      IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
        (fun _ => T.curve 0 (r i).1 (r i).2) W ∧ IsCyclic (FundamentalGroup W x)) :
    ∃ i j, i ≠ j ∧ (r j = r i ∨ r j = -r i) :=
  sorry

end Manifold3

namespace Knot

/-- **Cyclic surgeries on a knot of the 3-sphere are integral.** Let `K` be a tame knot of the
3-sphere with a closed tubular neighbourhood `ν`, and suppose that `K` is no torus knot (the
unknot counts as one).  Let `W` be obtained by Dehn surgery along the slope `p μ + q λ`, where
`μ` is the meridian and `q ≠ 0`.  If `π₁(W)` is cyclic, the trivial group included, then
`q = 1` or `q = -1`: the slope `p / q` is an integer.

The number `q` is the number of times the slope runs along the knot.  It is the same for the
null-homologous longitude as for every other choice of `λ` on the boundary of the tube.

Catalogue: qt-thm-w-integrality-of-cyclic-surgery-slopes-for-non-tor
Convention: p, q are read in the meridian and the parallel of an arbitrary tube of K; another longitude adds a multiple of q to p and keeps q, so the null-homologous one is included and integrality, |q| = 1, is the same.
First proved or stated (we believe): Culler, Gordon, Luecke, Shalen (1987), Dehn surgery on knots. -/
theorem eq_one_or_eq_neg_one_of_isCyclic_surgery
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (hK : ¬ IsTorusKnot K) (p q : ℤ) (hq : q ≠ 0)
    (W : Type*) [TopologicalSpace W] (hW : Manifold3.IsDehnSurgeryAlong ν p q W)
    (x : W) (hc : IsCyclic (FundamentalGroup W x)) :
    q = 1 ∨ q = -1 :=
  sorry

end Knot
