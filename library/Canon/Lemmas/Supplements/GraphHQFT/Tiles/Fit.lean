/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Same
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Change
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Ends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Boxes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.FreeEnds
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Graph

/-!
# Boxes that end in given tiles

A coloured cobordism is isomorphic to one whose boxes end in given tiles of its ends.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_fitsTiles`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open FurtherTheorems.GraphHQFT.Thickening

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- The squares at the ends of arcs on the boundary are off its base points. -/
def GGraph.EndsApart (P : GGraph X x) : Prop :=
  ∀ r e, (∀ c top, (r, e) ∉ P.graph.legs c top) → ∀ q ∈ unitTile,
    P.graph.arc r (q.1, level e, q.2) ∉ boundaryPoints P.space

namespace ColouredSurface.EndIso

variable {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)

/-- An automorphism of the graph, which keeps the other end, carries an end to one that fits given
tiles. -/
theorem exists_fitsTiles (h : P.EndsApart) (T : Tiles M.toMarkedSurface) :
    ∃ (F : P.Iso P) (t : M.EndIso P o), t.FitsTiles T ∧
      (f.Carries t (.refl M rfl) F.toDiffeomorph
        fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h) ∧
      ∀ {N : ColouredSurface S φ} (s : N.EndIso P (!o)), s.Carries s (.refl N rfl) F.toDiffeomorph
        fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h := by
  obtain ⟨T₀, hT₀⟩ := f.exists_tiles fun m q hq ⟨p, hp, e⟩ =>
    h _ _ (f.tip_notMem m) q hq (e ▸ f.toFun_mem_boundaryPoints hp)
  obtain ⟨E, hE, H⟩ := T.exists_diffeomorph T₀
  obtain ⟨F, t, ht, hF, -, -, -, h₁, h₂⟩ := H f
  refine ⟨F, t, fun m => ?_, h₁, h₂⟩
  have hm : t.tip m = f.tip m := by
    rw [f.tip_eq_map t F.toGraphIso (carries_iff.1 h₁).1 m, hF]
    rfl
  filter_upwards [hE m, hT₀ m] with q hq hq'
  rw [hm, ← hq', ← hq]
  exact congrArg (endIncl P.space o) (DFunLike.congr_fun ht _)

end ColouredSurface.EndIso

namespace ColouredCobordism

variable (P : ColouredCobordism M N)

/-- **Boxes that end in given tiles**: a coloured cobordism is isomorphic to one with such boxes. -/
theorem exists_fitsTiles (T : Tiles M.toMarkedSurface) (T' : Tiles N.toMarkedSurface) :
    ∃ Q, P.Same Q ∧ Q.source.FitsTiles T ∧ Q.target.FitsTiles T' := by
  obtain ⟨R, -, -, hR⟩ := exists_narrowing_notMem P.graph (finite_boundaryPoints _).isClosed
    P.graph.end_notMem
  obtain ⟨Q, hQ, F, -, -, -, hF⟩ := P.exists_withBoxes R.rebox.sameStrata
  have hQ' : Q.EndsApart := hQ ▸ hR
  obtain ⟨F₁, s, hs, h₁, h₁'⟩ := Q.source.exists_fitsTiles hQ' T
  obtain ⟨F₂, t, ht, h₂, h₂'⟩ := Q.target.exists_fitsTiles hQ' T'
  have h₃ : P.Same Q := ⟨F, hF⟩
  have h₄ : Q.Same ⟨Q.toColouredXGraph, s, Q.target⟩ := ⟨F₁, h₁, h₁' _⟩
  exact ⟨⟨Q.toColouredXGraph, s, t⟩, (h₃.trans h₄).trans ⟨F₂, h₂' _, h₂⟩, hs, ht⟩

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
