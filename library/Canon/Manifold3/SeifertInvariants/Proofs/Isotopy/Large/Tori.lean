/-
Vertical tori of a Seifert fibration and their groups.
-/
import Canon.Manifold3.FibredTube
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Commensurable

/-!
# Vertical tori

A vertical torus is a two-sided torus of regular fibres that is injective on fundamental groups.
Two maps of the torus are commensurable when along some path their groups are commensurable.

## Main definitions

* `Manifold3.SeifertIsotopy.IsVerticalTorus`
* `Manifold3.SeifertIsotopy.AreCommensurable`
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A two-sided torus of regular fibres, injective on fundamental groups. -/
structure IsVerticalTorus (S : SeifertFibration M) (τ : C(Circle × Circle, M)) : Prop where
  /-- The torus has a collar. -/
  exists_collar : ∃ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c ∧ ∀ p, c (p, 0) = τ p
  /-- The torus is injective on fundamental groups. -/
  injective_map : ∀ p, Injective (FundamentalGroup.map τ p)
  /-- The second circles are fibres. -/
  fibre : ∀ u, (range fun v => τ (u, v)) ∈ S.fibres.classes
  /-- The fibres are regular. -/
  regular : ∀ p, S.fibreMk (τ p) ∈ S.regularPart

/-- Along some path the groups of the two tori are commensurable. -/
def AreCommensurable (τ τ' : C(Circle × Circle, M)) : Prop :=
  ∃ (p p' : Circle × Circle) (γ : Path (τ p) (τ' p')),
    Subgroup.Commensurable ((FundamentalGroup.map τ p).range.map
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom)
      (FundamentalGroup.map τ' p').range

end Manifold3.SeifertIsotopy
