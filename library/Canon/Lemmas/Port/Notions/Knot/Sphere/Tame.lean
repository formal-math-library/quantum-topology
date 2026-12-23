import Canon.Lemmas.Port.Notions.Manifold.Tube

/-!
# Tame knots and links

A knot or link, as a subset of a space, is tame when it has a tubular neighbourhood.
-/

noncomputable section

namespace Port

variable {X : Type*} [TopologicalSpace X]

/-- A tame knot: a subset of the space that is the core circle of some tube.

-/
def IsTameKnot (K : Set X) : Prop := ∃ τ : SolidTorus → X, IsTube τ ∧ tubeCore τ = K

lemma IsTameKnot.image {Y : Type*} [TopologicalSpace Y] {K : Set X} (hK : IsTameKnot K)
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) : IsTameKnot (f '' K) := by
  obtain ⟨τ, ⟨g, hg, hτ⟩, rfl⟩ := hK
  refine ⟨f ∘ τ, ⟨f ∘ g, hf.comp hg, fun p => congrArg f (hτ p)⟩, ?_⟩
  simp [tubeCore, ← Set.range_comp, Function.comp_assoc]

end Port
