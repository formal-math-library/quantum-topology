/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Composite

/-!
# Coloured graphs that are put together from two parts

Any two coloured cobordisms that can be composed are parts of one coloured graph, which they cover.

## Main results

* `Supplements.GraphHQFT.exists_parts`: two such cobordisms are parts of one.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT

universe w w' v' v u

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ}

/-- Coloured cobordisms `P` from `L` to `M` and `R` from `M` to `N` are **parts** of one coloured
cobordism `Q` from `L` to `N`: their images cover the manifold of `Q` and meet in `M` alone. -/
theorem exists_parts (P : ColouredCobordism L M) (R : ColouredCobordism M N) :
    ∃ (Q : ColouredCobordism L N) (h : Q.mapClass.Rep) (i : P.space.W → Q.space.W)
      (j : R.space.W → Q.space.W), Nonempty (P.toColouredXGraph.Part Q.toColouredXGraph h i) ∧
        Nonempty (R.toColouredXGraph.Part Q.toColouredXGraph h j) ∧ range i ∪ range j = univ ∧
          range i ∩ range j = range (i ∘ P.target.toFun) := by
  obtain ⟨Q, K, -⟩ := exists_colouredComposite P R
  exact ⟨Q, K.gluedMap, K.j₀, K.j₁, ⟨K.part₀⟩, ⟨K.part₁⟩, K.range_union, K.range_inter.trans
    (P.target.toDiffeomorph.surjective.range_comp (K.j₀ ∘ P.bare.incl₁)).symm⟩

end Supplements.GraphHQFT
