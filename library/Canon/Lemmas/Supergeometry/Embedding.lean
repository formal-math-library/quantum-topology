import Canon.Lemmas.Supergeometry.OpenSub

/-!
# Embeddings of supermanifolds

## Main definitions

* `Supermanifold.Hom.IsEmbedding`: embeddings of supermanifolds.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {L M N : Supermanifold.{u}}

/-- A morphism `g : N → M` is an embedding: it is one of the spaces, and every function on `N` is,
near each point, the pullback of a function on `M`. -/
def Hom.IsEmbedding (g : Hom N M) : Prop :=
  Topology.IsEmbedding g ∧ ∀ (V : Opens N.space) (b : N.functions V), ∀ x ∈ V,
    ∃ (W : Opens M.space) (h : Opens.comap g.toContinuousMap W ≤ V) (a : M.functions W),
      g x ∈ W ∧ g.pullback W a = N.restrict h b

/-- The composite of two embeddings is an embedding. -/
theorem Hom.IsEmbedding.comp {g : Hom N M} {k : Hom L N} (hg : g.IsEmbedding)
    (hk : k.IsEmbedding) : (g.comp k).IsEmbedding := by
  refine ⟨hg.1.comp hk.1, fun V b x hx => ?_⟩
  obtain ⟨W, h, a, hxW, ha⟩ := hk.2 V b x hx
  obtain ⟨W', h', a', hxW', ha'⟩ := hg.2 W a (k x) hxW
  refine ⟨W', fun y hy => h (h' hy), a', hxW', (congrArg (k.pullback _) ha').trans ?_⟩
  exact (k.pullback_restrict h' a).trans ((congrArg (L.restrict _) ha).trans
    (L.restrict_restrict _ _ _))

end Supermanifold

end
