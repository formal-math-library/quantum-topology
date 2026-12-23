import Canon.Other.Proofs.Manifold.Tube

/-!
# Tame knots and links

A knot or link, as a subset of a space, is tame when it has a tubular neighbourhood.
-/

noncomputable section

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A tame knot: a subset of the space that is the core circle of some tube.

-/
def IsTameKnot (K : Set X) : Prop := ∃ τ : SolidTorus → X, IsTube τ ∧ tubeCore τ = K

/-- A tame link: a subset that is the union of the cores of finitely many disjoint tubes.

-/
def IsTameLink (L : Set X) : Prop :=
  ∃ (n : ℕ) (τ : Fin n → SolidTorus → X), IsTubeFamily τ ∧ ⋃ i, tubeCore (τ i) = L

lemma IsTameKnot.isTameLink {K : Set X} (hK : IsTameKnot K) : IsTameLink K := by
  obtain ⟨τ, hτ, rfl⟩ := hK
  refine ⟨1, fun _ => τ, ⟨fun _ => hτ, fun i j hij => absurd (Subsingleton.elim i j) hij⟩, ?_⟩
  exact Set.iUnion_const _

lemma IsTameKnot.image {Y : Type*} [TopologicalSpace Y] {K : Set X} (hK : IsTameKnot K)
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) : IsTameKnot (f '' K) := by
  obtain ⟨τ, ⟨g, hg, hτ⟩, rfl⟩ := hK
  refine ⟨f ∘ τ, ⟨f ∘ g, hf.comp hg, fun p => congrArg f (hτ p)⟩, ?_⟩
  simp [tubeCore, ← Set.range_comp, Function.comp_assoc]

end Canon
