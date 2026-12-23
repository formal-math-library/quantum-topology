/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries

/-!
# Isomorphic coloured cobordisms

To be isomorphic along the identifications of the ends is an equivalence relation on coloured
cobordisms.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Same`: isomorphic coloured cobordisms.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Same.refl`, `Same.symm`, `Same.trans`: the laws.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- Two coloured cobordisms are isomorphic along the identifications of their ends. -/
def Same (P Q : ColouredCobordism M N) : Prop :=
  ∃ f : P.toColouredXGraph.Iso Q.toColouredXGraph,
    P.CarriesEnds Q f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h

/-- Every coloured cobordism is isomorphic to itself. -/
theorem Same.refl (P : ColouredCobordism M N) : P.Same P :=
  P.exists_carriesEnds_refl

variable {P Q R : ColouredCobordism M N}

/-- To be isomorphic is symmetric. -/
theorem Same.symm (h : P.Same Q) : Q.Same P :=
  let ⟨_, H⟩ := h
  ⟨_, carriesEnds_symm H⟩

/-- To be isomorphic is transitive. -/
theorem Same.trans (h : P.Same Q) (h' : Q.Same R) : P.Same R :=
  let ⟨_, H⟩ := h
  let ⟨_, H'⟩ := h'
  ⟨_, carriesEnds_trans H H'⟩

end FurtherTheory.GraphHQFT.ColouredCobordism

end
