/-
The sutured monopole homology of a closure and the monopole homology of a knot.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.MonopoleFloer.IntegralHomology
import Canon.SeibergWitten.TuraevClass
import Canon.Sutured.KnotClosure
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.DirectSum.Basic

/-!
# Sutured monopole homology

For a closed connected surface `R` of genus `g ≥ 2` in a closed oriented 3-manifold `Y`, `HM(Y | R)`
is the sum of the monopole Floer groups of `Y` over the spin-c structures whose first Chern class
takes its top value `2g - 2` on `R`.  The sutured monopole homology of a closure `(Y, R̄)` of a
balanced sutured manifold is `HM(Y | R̄)`.  In a closure of a knot exterior the value of the Chern
class on a capped Seifert surface splits the sum, which is the monopole homology of the knot.

Surfaces are given by maps to the circle of which they are regular fibres.  For a field `u` of the
class `s` the first Chern class of `s` is the Euler class of the plane field orthogonal to `u`, so
its value on the fibre of `θ` is twice the degree of `(θ, u / |u|) : Y → S¹ × S²`.

## Main definitions

* `MonopoleFloer.HasChernValue o s θ k`: the first Chern class of `s` takes the value `k` on the
  surface dual to `θ`.
* `MonopoleFloer.IsCheckHomologySum o R V`: `V` is `HM(Y | R)`.
* `Sutured.SuturedManifold.Closure.spincStructures C`: the classes with value `2g - 2` on `R̄`.
* `Sutured.SuturedManifold.Closure.IsMonopoleHomology C V`: `V` is the sutured monopole homology.
* `Sutured.KnotClosure.summandStructures C i`: those classes among them with value `2i` on the
  capped Seifert surface.
* `Sutured.KnotClosure.IsMonopoleSummand C i V`: `V` is the summand of the monopole homology of the
  knot in degree `i`.
-/

open scoped Manifold ContDiff Polynomial DirectSum
open Set Manifold Module
open InstantonFloer.Admissible (FibreSurface)

universe w

noncomputable section

namespace MonopoleFloer

variable {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The integer `k` is the value `⟨c₁(s), [F]⟩` of the first Chern class of the spin-c structure
`s` on the surface `F` dual to the circle-valued map `θ`.  That is
`MonopoleFloer.hasChernValue_iff`: there `c₁(s)` is the first Chern class of the planes
complementary to a field of class `s`, and `[F]` is the class of `F` in `H₂(Y; ℤ)`.  For the class
`s` of a spin-c structure, a Hermitian plane bundle with a Clifford multiplication as in the book of
Kronheimer and Mrowka, `c₁(s)` is the first Chern class of its spinor bundle
(`MonopoleFloer.hasChernValue_eulerStructure_iff`).  The definition reads this value on maps: for a
positive frame and a smooth field `u` of the class `s`, it is twice the degree of the map
`(θ, u / |u|)` to `S¹ × S²`.  On a closed connected manifold every smooth map to the circle has
exactly one such value: `FurtherProofs.MonopoleKnot.exists_hasChernValue`,
`FurtherProofs.MonopoleKnot.hasChernValue_unique`.  On a fibration over the circle a field
positively transverse to the fibres has the value `2 - 2g` on a fibre of genus `g`, and the opposite
field has `2g - 2` (`MonopoleFloer.hasChernValue_fibration`,
`MonopoleFloer.hasChernValue_neg_fibration`).

Convention: `c₁(s)` is the Euler class of the plane field orthogonal to `u`, with `(u, plane)` positive, as for the monopole groups; `F` is a regular fibre, oriented so that the direction of increasing `θ` comes first; that one exists and depends on no choice is not part of the definition. 

See more: kronheimer-mrowka-knots-sutures-excision p.4 ; standard -/
def HasChernValue (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (θ : Y → ℂ) (k : ℤ) : Prop :=
  ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    Manifold.VectorFieldClass.mk u hu = s ∧
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧
    (k : ℝ) = 2 * SeibergWitten.IsTuraevClass.degree o he θ u

/-- The set `Sp(Y | R)` of the spin-c structures of `Y` whose first Chern class takes the value
`2g - 2` on the closed surface `R` of genus `g`. -/
def spincStructures (o : Manifold.Orientation (𝓡 3) Y) (R : FibreSurface (𝓡 3) Y) :
    Set (Manifold.VectorFieldClass (𝓡 3) Y) :=
  {s | HasChernValue o s R.map (2 * R.genus - 2)}

/-- The abelian group `V` is the homology `HM(Y | R)` of the closed connected surface `R` of genus
`g ≥ 2` in `Y`: the direct sum of the “to” monopole Floer groups with integer coefficients of the
spin-c structures whose first Chern class takes the value `2g - 2` on `R`. In a closed connected
manifold there is exactly one such group, up to isomorphism:
`MonopoleFloer.exists_isCheckHomologySum_iff`. For a surface in its product with the circle the
group is `ℤ` (`MonopoleFloer.ProductClosure.isCheckHomologySum`). Each group in the sum is finitely
generated (`MonopoleFloer.IsCheckHomology.finite`), so completing it changes nothing.

See more: kronheimer-mrowka-knots-sutures-excision p.4
Convention: a relation, as each group is one; the sum forgets the action of `U`; the source sums the completed groups, which are these groups, as no class in the sum has torsion Chern class; `R` is given with a dual map to the circle; the source's extension to several components is not covered. -/
def IsCheckHomologySum (o : Manifold.Orientation (𝓡 3) Y) (R : FibreSurface (𝓡 3) Y)
    (V : ModuleCat.{w} ℤ) : Prop :=
  IsConnected R.carrier ∧ 1 < R.genus ∧
    ∃ A : spincStructures o R → ModuleCat.{w} ℤ[X], (∀ s, IsCheckHomology o s.1 (A s)) ∧
      Nonempty ((⨁ s, A s) ≃ₗ[ℤ] V)

end MonopoleFloer

namespace Sutured.SuturedManifold.Closure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type w} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ}

/-- The spin-c structures of the closure whose first Chern class takes the value `2g - 2` on the
surface `R̄` of genus `g`, oriented as `R₊`. They are given as classes of vector fields without
zeros, which are the isomorphism classes of Hermitian rank two bundles with Clifford multiplication,
by `Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`. The value is that
of the first Chern class of this bundle on the surface:
`Sutured.SuturedManifold.Closure.eulerStructure_mem_spincStructures_iff`.

See more: kronheimer-mrowka-knots-sutures-excision p.4 ; kronheimer-mrowka-knots-sutures-excision p.20
Convention: a spin-c structure is a class of nowhere vanishing vector fields; the class of `R̄` enters through the dual map of the closure; meant for connected `R̄`, as in every closure of a balanced manifold, of genus at least two, so for `n = 2`; for other `R̄` the same set, a default. -/
def spincStructures (C : γ.Closure oY n) : Set (Manifold.VectorFieldClass (𝓡 3) Y) :=
  MonopoleFloer.spincStructures oY C.fibreSurface

/-- The abelian group `V` is the sutured monopole homology `HM(Y | R̄)` of the closure: the sum of
the monopole Floer groups of the spin-c structures with value `2g - 2` on `R̄`.  This is one group
for all closures of genus at least two of a balanced sutured manifold whose auxiliary surface has a
non-separating curve (`Sutured.SuturedManifold.exists_isMonopoleHomology_iff`).  Each of these
groups is finitely generated, so the completed groups, which the source adds up, are the same
(`Sutured.SuturedManifold.Closure.isMonopoleHomology_iff_finite`).

The closures of the source are those for `n = 2`: the sutured manifold is balanced, `R̄` has genus
at least two, and the auxiliary surface has a non-separating curve.  The others lie outside its
domain: the same sum is taken if `R̄` is connected of genus at least two, and if it is not, then no
group is the homology.

See more: kronheimer-mrowka-knots-sutures-excision p.20
Convention: a relation for the given closure, whose independence is a theorem; the “to” groups with integer coefficients; only for genus at least two, as in the source, where all these structures have non-torsion Chern class; the source's closures have `n = 2`; for others, outside its domain, the same sum. -/
def IsMonopoleHomology (C : γ.Closure oY n) (V : ModuleCat.{w} ℤ) : Prop :=
  MonopoleFloer.IsCheckHomologySum oY C.fibreSurface V

end Sutured.SuturedManifold.Closure

namespace Sutured.KnotClosure

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- The spin-c structures that enter the sutured monopole homology of the closure of the knot
exterior and whose first Chern class takes the value `2i` on the capped Seifert surface `Σ̄`. Each
structure of the closure lies in exactly one of these sets
(`Sutured.KnotClosure.existsUnique_mem_summandStructures`).

See more: kronheimer-mrowka-knots-sutures-excision p.27
Convention: for any closure of the exterior with two meridional sutures, as the `Ỹ` of the source is one; `Σ̄` enters through its dual function, which belongs to the closure; meant for genus at least two. -/
def summandStructures (C : KnotClosure K oZ) (i : ℤ) :
    Set (Manifold.VectorFieldClass (𝓡 3) C.Y) :=
  C.closure.spincStructures ∩
    {s | MonopoleFloer.HasChernValue C.orientation s C.cappedDual (2 * i)}

/-- The abelian group `V` is the summand `KHM(K, i)` of the monopole homology of the knot, computed
from the given closure of its exterior, of genus at least two: the direct sum of the monopole Floer
groups with integer coefficients of the spin-c structures with value `2i` on the capped Seifert
surface. The sutured monopole homology of the closure is the direct sum of these groups over all `i`
(`Sutured.KnotClosure.isMonopoleHomology_iff_exists_isMonopoleSummand`).

See more: kronheimer-mrowka-knots-sutures-excision p.27
Convention: a relation for the given closure, as the groups are. -/
def IsMonopoleSummand (C : KnotClosure K oZ) (i : ℤ) (V : ModuleCat.{0} ℤ) : Prop :=
  1 < C.closure.genus ∧ ∃ A : C.summandStructures i → ModuleCat.{0} ℤ[X],
    (∀ s, MonopoleFloer.IsCheckHomology C.orientation s.1 (A s)) ∧
      Nonempty ((⨁ s, A s) ≃ₗ[ℤ] V)

end Sutured.KnotClosure
