/-
Oriented boundaries are the manifolds diffeomorphic to the boundary with its orientation.
-/
import Canon.Lemmas.Manifold.BoundaryLift
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.OrientedCobordism

/-!
# Diffeomorphisms of the boundary

The boundary of an oriented manifold `W` is a manifold, with the charts of `W` restricted to it, and
it carries the boundary orientation.  A map `j` into `W` makes an oriented manifold the oriented
boundary of `W` exactly when `j` is the inverse of an orientation-preserving diffeomorphism of the
boundary onto this manifold.

## Main results

* `Manifold.Orientation.isBoundary_iff_exists_diffeomorph`: oriented boundaries.
* `Manifold.isOrientedCobordism_iff_exists_diffeomorph`: oriented cobordisms.
-/

open Manifold.BoundaryStatement Set
open scoped ContDiff Manifold

namespace Manifold

variable {m : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]
  [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W)]
  [IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W)] (hcs : ChartsRestrict (n := m + 1) cs)
  {oW : Orientation (𝓡∂ (m + 1)) W} {o : Orientation (𝓡 m) ((𝓡∂ (m + 1)).boundary W)}
  (ho : o.IsBoundary Subtype.val oW) {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]

include hcs ho

/-- **Oriented boundaries**: a smooth map `j` makes an oriented manifold the oriented boundary of `W`
exactly when it is the inverse of a diffeomorphism of the boundary of `W`, with the restricted charts
and the boundary orientation `o`, that preserves orientation. -/
theorem Orientation.isBoundary_iff_exists_diffeomorph {oN : Orientation (𝓡 m) N} {j : N → W} :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧ oN.IsBoundary j oW ↔
      ∃ φ : (𝓡∂ (m + 1)).boundary W ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N, o.Preserves oN φ ∧ ∀ x, j (φ x) = x := by
  have hv : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Subtype.val : (𝓡∂ (m + 1)).boundary W → W) :=
    BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
  refine ⟨fun ⟨hj, h⟩ => ?_, fun ⟨φ, hφ, hj⟩ => ?_⟩
  · let e : N ≃ (𝓡∂ (m + 1)).boundary W :=
      (Equiv.ofInjective j h.2.1.injective).trans (Equiv.setCongr h.2.2.1)
    have he (x) : j (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
    let φ : (𝓡∂ (m + 1)).boundary W ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N :=
      { e.symm with
        contMDiff_toFun := h.contMDiff_of_comp hj (b := e.symm) ((funext he : j ∘ e.symm = _) ▸ hv)
        contMDiff_invFun := ho.contMDiff_of_comp hv (b := e) hj }
    refine ⟨φ, ho.preserves_of_comp_eq h (π := id) mdifferentiable_id (.id oW)
      (φ.mdifferentiable (by simp)) (funext he), he⟩
  · obtain rfl : j = Subtype.val ∘ φ.symm := funext fun y => by
      simpa using hj (φ.symm y)
    exact ⟨hv.comp φ.symm.contMDiff, ho.comp_of_preserves (φ.symm.contMDiff.of_le (by simp))
      φ.symm.toHomeomorph.isEmbedding φ.symm.surjective hφ.diffeomorph_symm⟩

/-- **Oriented cobordisms**: the pair `(W, j)` is an oriented cobordism from `M` to `M'` exactly when
`j` is the inverse of a diffeomorphism of the boundary of `W` onto the disjoint union of `M` and `M'`
that preserves orientation, if `M` has the reversed one. -/
theorem isOrientedCobordism_iff_exists_diffeomorph [T2Space W] [CompactSpace W] {M M' : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M'] [IsManifold (𝓡 m) ∞ M']
    {oM : Orientation (𝓡 m) M} {oM' : Orientation (𝓡 m) M'} {j : M ⊕ M' → W} :
    IsOrientedCobordism oM oM' oW j ↔
      ∃ φ : (𝓡∂ (m + 1)).boundary W ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (M ⊕ M'),
        o.Preserves ((-oM).sum oM') φ ∧ ∀ x, j (φ x) = x :=
  Orientation.isBoundary_iff_exists_diffeomorph hcs ho

end Manifold
