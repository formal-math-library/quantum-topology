/-
The underlying space of a loop group space of several models, recognised by its pieces.
-/
import Canon.Geometry.Manifold.LoopGroup.LoopManifold

/-!
# Recognising the space of a loop group space of several models

A space with an action of the loops that is covered by disjoint open copies of the pieces of a
loop group space of several models is the underlying space of it, by exactly one map that extends
the copies; this map is an equivariant homeomorphism.

## Main results

* `StatementNotions.LoopGroup.existsUnique_homeomorph_carrier`.
-/

noncomputable section

open Set Function LieGroup Topology
open scoped Manifold ContDiff

universe v w

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- **The underlying space by its pieces.** Let the loops act on a space `X`, and let equivariant
open embeddings of the pieces of `N` have disjoint images that cover `X`. Then exactly one
homeomorphism of the underlying space of `N` with `X` extends the embeddings, and it is
equivariant. -/
theorem existsUnique_homeomorph_carrier (N : HamiltonianLoopManifold.{v} m s) {X : Type w}
    [TopologicalSpace X] [MulAction (SobolevLoop E G s) X] (j : ∀ i, (N.part i).carrier → X)
    (hj : ∀ i, IsOpenEmbedding (j i))
    (hsmul : ∀ i (γ : SobolevLoop E G s) (x : (N.part i).carrier), j i (γ • x) = γ • j i x)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (j i)))
    (hcover : ⋃ i, range (j i) = univ) :
    ∃ e : N.carrier ≃ₜ X, (∀ i x, e ⟨i, x⟩ = j i x) ∧
      (∀ (γ : SobolevLoop E G s) (x : N.carrier), e (γ • x) = γ • e x) ∧
        ∀ e' : N.carrier ≃ₜ X, (∀ i x, e' ⟨i, x⟩ = j i x) → e' = e := by
  let f : N.carrier → X := fun x => j x.1 x.2
  have hinj : Injective f := by
    rintro ⟨i, x⟩ ⟨k, y⟩ h
    obtain rfl : i = k := by
      by_contra hik
      exact Set.disjoint_left.1 (hdisj hik) ⟨x, rfl⟩ ⟨y, h.symm⟩
    exact congrArg (Sigma.mk i) ((hj i).injective h)
  have hsurj : Surjective f := fun y => by
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
    exact ⟨⟨i, x⟩, rfl⟩
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => (hj i).continuous) (isOpenMap_sigma.2 fun i => (hj i).isOpenMap),
    fun _ _ => rfl, fun γ x => hsmul x.1 γ x.2, fun e' h => Homeomorph.ext fun x => h x.1 x.2⟩

end StatementNotions.LoopGroup

end
