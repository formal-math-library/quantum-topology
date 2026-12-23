/-
The loops at the base point of a manifold act on its universal cover by deck transformations.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.UniversalCoverPaths

/-!
# The universal cover of a manifold and its deck transformations

Let `N` be a connected manifold, possibly with boundary and corners, with base point `x₀`.  The
classes of loops at `x₀`, with the product "first one loop, then the other", act on the left on the
universal cover `UniversalCover N x₀` of the classes of paths that start at `x₀`: a loop is put in
front of a path.  The universal cover is simply connected, `N` is its quotient by this action, and a
loop `γ` carries the class of the constant path to the end point of the lift of `γ` that starts
there.

* `RefinedNotions.TwistedAlexander.universalCover_deckAction`: these three properties.
-/

open UniversalCover

namespace RefinedNotions.TwistedAlexander

/-- The universal cover of a connected manifold `N` with base point `x₀` is simply connected, and
the group of the loops at `x₀`, in which `γ δ` is `γ` followed by `δ`, acts on it on the left by
deck transformations with the quotient `N`; a loop `γ` carries the base point of the universal cover
to the end point of the lift of `γ` that starts there. -/
theorem universalCover_deckAction {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [LocallyPathConnectedSpace H] (I : ModelWithCorners ℝ E H) {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [ConnectedSpace N] (x₀ : N) :
    letI := mulAction x₀
    SimplyConnectedSpace (UniversalCover N x₀) ∧
      ∃ hp : IsQuotientCoveringMap (proj : UniversalCover N x₀ → N)
          (FundamentalGroup.Concat N x₀),
        ∀ γ : FundamentalGroup N x₀, MulOpposite.op γ • basepoint x₀ =
          (hp.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨basepoint x₀, rfl⟩ :
            UniversalCover N x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace H N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hN := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I N
  let _ := mulAction x₀
  refine ⟨simplyConnectedSpace hN, isQuotientCoveringMap_proj hN, fun γ => ?_⟩
  refine Eq.trans ?_ (monodromy_proj hN (Path.Homotopic.Quotient.refl x₀) γ).symm
  change (⟨x₀, (FundamentalGroup.toPath γ).trans (Path.Homotopic.Quotient.refl x₀)⟩ :
    UniversalCover N x₀) = ⟨x₀, (Path.Homotopic.Quotient.refl x₀).trans γ⟩
  rw [Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]

end RefinedNotions.TwistedAlexander
