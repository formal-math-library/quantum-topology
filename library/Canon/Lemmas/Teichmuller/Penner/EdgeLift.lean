/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.CornerInduction
import Canon.Lemmas.FareySet.LiftEnds
import Canon.Lemmas.QuantumTrace.Bridge.Transport

/-!
# The lift of an edge between two cusps

An edge of an ideal triangulation on a Farey set lies over an edge of the triangulation of the
surface, and that edge has an injectively projected lift which runs from either cusp of the lifted
edge into the other.

## Main statements

* `Teichmuller.exists_reversed`: a line run backwards.
* `FareySet.IdealTriangulation.exists_lift_edgeSet`: the lift of an edge between its two cusps.
-/

open Topology Filter Set
open FareySet FareySet.IdealTriangulation

/-- A line run backwards has its two ends exchanged. -/
theorem Teichmuller.exists_reversed {E : Type*} [TopologicalSpace E] {u : Ioo (0 : ℝ) 1 → E}
    {l l' : Filter E} (hu : Continuous u) (h0 : Tendsto u (comap Subtype.val (𝓝 0)) l)
    (h1 : Tendsto u (comap Subtype.val (𝓝 1)) l') :
    ∃ r : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1, Function.Bijective r ∧ Continuous (u ∘ r) ∧
      Tendsto (u ∘ r) (comap Subtype.val (𝓝 0)) l' ∧
      Tendsto (u ∘ r) (comap Subtype.val (𝓝 1)) l := by
  let r : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1 := fun t =>
    ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩
  have hrr : Function.Involutive r := fun t => Subtype.ext (sub_sub_cancel 1 _)
  have hr : ∀ x : ℝ, Tendsto r (comap Subtype.val (𝓝 x)) (comap Subtype.val (𝓝 (1 - x))) :=
    fun x => tendsto_comap_iff.2
      ((tendsto_const_nhds.sub tendsto_id).comp (tendsto_comap (f := Subtype.val)))
  exact ⟨r, hrr.bijective, hu.comp (by fun_prop), h1.comp (by simpa using hr 0),
    h0.comp (by simpa using hr 1)⟩

namespace FareySet.IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- An edge over the edge `i` of the surface has a lift of that edge from either of its cusps to
the other, whose projection runs through the edge `i` once. -/
theorem exists_lift_edgeSet (T : IdealTriangulation G p cusp ι) {n : ℕ}
    {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) {a b : C}
    {i : ι} (hi : T.label s(a, b) = some i) :
    ∃ u : Ioo (0 : ℝ) 1 → E, Continuous u ∧ Function.Injective (fun t => p (u t)) ∧
      range (fun t => p (u t)) = T₀.edgeSet i ∧
      Tendsto u (comap Subtype.val (𝓝 0)) (cusp a) ∧
      Tendsto u (comap Subtype.val (𝓝 1)) (cusp b) := by
  obtain ⟨c, hc | hc⟩ := T.isLabelling.exists_isCorner_of_isSome (a := a) (b := b)
    (Option.isSome_iff_exists.2 ⟨i, hi⟩)
  · obtain ⟨L, hLc, hLp, h0, h1⟩ := T.exists_lift_edgeArc hL hc
    have e : (fun t => p (L t)) = edgeArc T₀ (π (a, b, c)).1 (π (a, b, c)).2 := funext hLp
    obtain rfl : T₀.side (π (a, b, c)).1 (π (a, b, c)).2 = i :=
      Option.some_injective _ ((hπ.label_eq a b c hc).symm.trans hi)
    exact ⟨L, hLc, e ▸ (isClosedEmbedding_edgeArc T₀ _ _).injective, e ▸ range_edgeArc T₀ _ _,
      h0, h1⟩
  · obtain ⟨L, hLc, hLp, h0, h1⟩ := T.exists_lift_edgeArc hL hc
    obtain ⟨r, hr, hrc, hr0, hr1⟩ := Teichmuller.exists_reversed hLc h0 h1
    have e : (fun t => p ((L ∘ r) t)) = edgeArc T₀ (π (b, a, c)).1 (π (b, a, c)).2 ∘ r :=
      funext fun t => hLp (r t)
    obtain rfl : T₀.side (π (b, a, c)).1 (π (b, a, c)).2 = i :=
      Option.some_injective _ ((hπ.label_eq b a c hc).symm.trans
        ((congrArg T.label Sym2.eq_swap).trans hi))
    exact ⟨L ∘ r, hrc, e ▸ (isClosedEmbedding_edgeArc T₀ _ _).injective.comp hr.1,
      e ▸ (hr.2.range_comp _).trans (range_edgeArc T₀ _ _), hr0, hr1⟩

end FareySet.IdealTriangulation
