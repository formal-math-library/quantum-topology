/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnionWithEmpty

/-!
# Disjoint unions with empty cobordisms

## Main results

* `Supplements.GraphHQFT.nonempty_union_empty`: a coloured cobordism is its disjoint union with an
  empty one.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A cobordism over `X` is its disjoint union with an empty one. -/
def unionEmpty (W E : XCobordism.{0} X x 2) [hE : IsEmpty E.W] : W.DisjointUnion E W :=
  have : IsEmpty E.xBase₀.M := ⟨fun m => hE.false (E.incl₀ m)⟩
  have : IsEmpty E.xBase₁.M := ⟨fun m => hE.false (E.incl₁ m)⟩
  { i := id
    j := isEmptyElim
    isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡∂ (2 + 1)) W.W ∞).isLocalDiffeomorph
    isLocalDiffeomorph_j := fun w => isEmptyElim w
    injective_i := Function.injective_id
    injective_j := fun w => isEmptyElim w
    isPreserving_i := W.orientation.isPreserving_id
    isPreserving_j := fun w => isEmptyElim w
    isCompl_range := by
      rw [range_id, range_eq_empty]
      exact isCompl_top_bot
    charMap_i := fun _ => rfl
    charMap_j := fun w => isEmptyElim w
    base₀ := (XManifold.DisjointUnion.ofIsEmpty E.xBase₀ W.xBase₀).symm
    base₁ := (XManifold.DisjointUnion.ofIsEmpty E.xBase₁ W.xBase₁).symm
    incl₀_i := fun _ => rfl
    incl₀_j := fun m => (hE.false (E.incl₀ m)).elim
    incl₁_i := fun _ => rfl
    incl₁_j := fun m => (hE.false (E.incl₁ m)).elim }

/-- The identity of a coloured graph carries the identifications of its ends to themselves. -/
theorem carries_partRefl {P : ColouredXGraph S φ} (h : P.mapClass.Rep) {L : ColouredSurface S φ}
    {o : Bool} (r : L.EndIso P o) {U : Set L.M} (hU : U = univ) :
    r.Carries r (.refl L hU) id (ColouredXGraph.Part.refl P h).Keeps := by
  subst hU
  refine ColouredSurface.EndIso.carries_refl_iff.2 ⟨fun _ => rfl, fun {p a} γ f hf => ?_⟩
  obtain ⟨_, ha, hf⟩ := hf
  obtain ⟨_, e⟩ := P.colouring.exists_betweenTracks_eq h ha (β := .refl _)
    (Path.Homotopic.Quotient.refl_trans _)
  have hf' : f.symm = Iso.refl _ := by
    refine hf.symm.trans ((congrArg (· ≪≫ _) (e.trans (P.colouring.iso_refl _ _ _))).trans ?_)
    exact Iso.symm_self_id _
  have hf₁ : f = Iso.refl _ := congrArg Iso.symm hf'
  rw [hf₁]
  exact (Iso.trans_refl _).symm

variable {L L' M M' : ColouredSurface S φ} {D₀ : L.DisjointUnion L' L} {D₁ : M.DisjointUnion M' M}

/-- **Unit**: a coloured cobordism is its disjoint union with an empty one. -/
theorem nonempty_union_empty (hL) (h₀ : D₀.i = .refl L hL) (hM) (h₁ : D₁.i = .refl M hM)
    (P : ColouredCobordism L M) (E : ColouredCobordism L' M') (hE : IsEmpty E.space.W) :
    Nonempty (ColouredCobordism.DisjointUnion D₀ D₁ P E P) := by
  have : IsEmpty E.bare.W := hE
  let h : P.mapClass.Rep := ⟨(Quotient.exists_rep P.mapClass).choose,
    (Quotient.exists_rep P.mapClass).choose_spec⟩
  exact ⟨{
    toManifoldUnion := unionEmpty P.bare E.bare
    unionMap := h
    part₀ := .refl P.toColouredXGraph h
    part₁ := .ofIsEmpty _ _ _ _
    bijective_arc := ⟨fun
      | .inr r, _, _ => (E.isEmpty_stratum.false (.inl r)).elim
      | _, .inr r, _ => (E.isEmpty_stratum.false (.inl r)).elim
      | .inl _, .inl _, h => congrArg Sum.inl h, fun r => ⟨.inl r, rfl⟩⟩
    bijective_coupon := ⟨fun
      | .inr c, _, _ => (E.isEmpty_stratum.false (.inr c)).elim
      | _, .inr c, _ => (E.isEmpty_stratum.false (.inr c)).elim
      | .inl _, .inl _, h => congrArg Sum.inl h, fun c => ⟨.inl c, rfl⟩⟩
    points_eq := ext fun w => ⟨fun hw => .inl ⟨w, hw, rfl⟩,
      Or.rec (fun ⟨_, hw, h⟩ => h ▸ hw) fun ⟨w, _⟩ => hE.elim w⟩
    source_i := h₀ ▸ carries_partRefl h P.source hL
    source_j := ⟨fun m => isEmptyElim (E.source.toFun m),
      fun {m} => isEmptyElim (E.source.toFun m.1.1)⟩
    target_i := h₁ ▸ carries_partRefl h P.target hM
    target_j := ⟨fun m => isEmptyElim (E.target.toFun m),
      fun {m} => isEmptyElim (E.target.toFun m.1.1)⟩ }⟩

end Supplements.GraphHQFT
