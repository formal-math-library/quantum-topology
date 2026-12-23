/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Composite
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Composites
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CWComplex

/-!
# Coloured cobordisms have one composite

## Main results

* `Supplements.GraphHQFT.colouredComposite_unique`: all composites represent the same morphism.
* `Supplements.GraphHQFT.existsUnique_colouredComposite`: there is one composite over a CW complex
  of type `K(G, 1)`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT

universe w w' v' v u

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

/-- **Composites are unique**: over a `K(G, 1)` all composites of two coloured cobordisms represent
the same morphism. -/
theorem colouredComposite_unique (hX : IsEilenbergMacLaneOneB G X) (hφ : HasPushes φ)
    (K : P.Composite R Q) (K' : P.Composite R Q') : Q.SameMorphism Q' := by
  obtain ⟨_, K₀, h⟩ := exists_colouredComposite P R
  exact .trans _ _ _ (.symm _ _ (sameMorphism_of_notMem hX hφ K₀ K h))
    (sameMorphism_of_notMem hX hφ K₀ K' h)

/-- **The composite of two coloured cobordisms.**  Over a CW complex of type `K(G, 1)` the coloured
cobordisms `P` from `L` to `M` and `R` from `M` to `N` have a composite, and all their composites
represent the same morphism. -/
theorem existsUnique_colouredComposite {X : Type} [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)] (hX : IsEilenbergMacLaneOneB G X) {x : X}
    {φ : FundamentalGroup.Concat X x ≃* G} {L M N : ColouredSurface S φ}
    (P : ColouredCobordism L M) (R : ColouredCobordism M N) :
    ∃ Q : ColouredCobordism L N, Nonempty (P.Composite R Q) ∧
      ∀ Q', Nonempty (P.Composite R Q') → Q.SameMorphism Q' := by
  obtain ⟨Q, K, -⟩ := exists_colouredComposite P R
  exact ⟨Q, ⟨K⟩, fun Q' ⟨K'⟩ => colouredComposite_unique hX (hasPushes_of_cwComplex hX) K K'⟩

end Supplements.GraphHQFT
