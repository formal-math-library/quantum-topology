/-
Agol's criterion for virtual fibring, for groups virtually inside right-angled Artin groups.
-/
import Canon.GroupTheory.RightAngledArtinGroup
import Canon.Manifold.Orientation
import Canon.Manifold3.FibredOverCircle
import Canon.Manifold3.Irreducible
import Canon.Manifold3.QuasiFibred
import Canon.Manifold3.ToroidalBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Covering.Basic

/-!
# The virtual fibring criterion

* `Manifold3.exists_finite_covering_isFibredOverCircle_and_isQuasiFibred`: a compact orientable
  irreducible 3-manifold with empty or toroidal boundary, other than the solid torus, whose
  infinite fundamental group virtually embeds in a right-angled Artin group, is virtually fibred,
  and each of its non-zero real classes becomes quasi-fibred in some finite cover.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Virtual fibring criterion** (Agol).  Let `M` be a compact, connected, orientable,
irreducible 3-manifold, not a solid torus, with empty or toroidal boundary, whose fundamental
group is infinite and has a subgroup of finite index that embeds in a finitely generated
right-angled Artin group.  Then `M` has a finite connected cover that fibres over the circle, and
for every non-zero `v ∈ H¹(M; ℝ)` there is a finite connected cover `p : M' → M` such that
`p^* v` lies in the closure of the cone of fibred classes of `M'`.

Catalogue: qt-thm-w-step-virtual-fibring-criterion
Convention: `M` is smooth, as every 3-manifold is, and coverings are smooth local diffeomorphisms; a finitely generated right-angled Artin group is that of a graph on `Fin n`; `p^* v` is `v` after the map induced on fundamental groups, at a point over `x₀`; fibred means with connected fibre. -/
theorem exists_finite_covering_isFibredOverCircle_and_isQuasiFibred
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (hsolid : ¬ Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1))
    (hbd : HasToroidalBoundary M) (x₀ : M) (hinf : Infinite (FundamentalGroup M x₀))
    (hraag : ∃ H : Subgroup (FundamentalGroup M x₀), H.FiniteIndex ∧
      ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)) (f : H →* Γ.RightAngledArtinGroup),
        Function.Injective f) :
    (∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        IsFibredOverCircle M') ∧
    ∀ v : RealFirstCohomology M x₀, v ≠ 0 →
      ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
        (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)) (y : M') (hy : p y = x₀),
        ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
          (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
          IsQuasiFibred (v.comp (MonoidHom.toAdditive (FundamentalGroup.mapOfEq p hy))) := sorry

end Manifold3
