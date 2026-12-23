/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Degree
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartColours

/-!
# The ends of a part that stay on the boundary

A coloured `G`-graph is a part of another one, and a surface that is one of its ends is carried to
the boundary of the larger graph.  Then a track of a marked point of the surface determines tracks
of arcs in both graphs that have the same image in the target.

## Main results

* `Supplements.GraphHQFT.tip_eq_of_end`: the arcs at a marked point correspond to each other.
* `Supplements.GraphHQFT.differsBy_track`: the tracks of these arcs differ by the unit.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

/-- Different ends of arcs are different points. -/
private theorem end_injective (Q : ColouredXGraph S φ) :
    Function.Injective fun e : Fin Q.graph.arcs × Bool =>
      Q.graph.arc e.1 (1 / 2, level e.2, 0) := by
  rintro ⟨r, e⟩ ⟨r', e'⟩ h
  have hb : ∀ e : Bool, ((1 / 2, level e, 0) : ℝ × ℝ × ℝ) ∈ box := fun e =>
    ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
  obtain rfl : r = r' := by
    by_contra hr
    exact (Q.graph.arc_disjoint r r' hr).ne_of_mem (mem_image_of_mem _ (hb e))
      (mem_image_of_mem _ (hb e')) h
  obtain ⟨U, -, hU, -, hi, -⟩ := Q.graph.isThick_arc r
  have hi' : InjOn (Q.graph.arc r) box := by
    refine hi.mono (subset_inter hU fun p hp => ?_)
    exact ⟨fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩
  have hl := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hi' (hb e) (hb e') h)
  cases e <;> cases e' <;> simp [level] at hl ⊢

variable {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  (F : P.Part Q h j) {M : ColouredSurface S φ} {o : Bool} {r : M.EndIso P o}

include F

/-- The half of an arc next to an end that stays on the boundary is kept. -/
theorem arc_eq_of_end {a : M.marks} (H : j (r.toFun a) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (he : |p.2.1 - level (r.tip a).2| ≤ 1 / 2) :
    Q.graph.arc (F.arc (r.tip a).1) p = j (P.graph.arc (r.tip a).1 p) := by
  obtain ⟨t, -, hQ, rfl | ⟨e, -, hi, he', -⟩⟩ := F.isPart.2.2.1 _ p hp
  · exact hQ
  · obtain rfl | rfl := Bool.eq_or_eq_not e (r.tip a).2
    · exact ((𝓡∂ (2 + 1)).disjoint_interior_boundary.ne_of_mem hi H
        (congrArg j (r.apply_mark a)).symm).elim
    · rw [abs_le] at he
      rw [abs_lt] at he'
      cases h : (r.tip a).2 <;> simp only [h, level, Bool.not_true, Bool.not_false] at he he' <;>
        norm_num at he he' <;> linarith [he.1, he.2, he'.1, he'.2]

/-- **Ends that stay on the boundary** keep their tracks: the track of an arc that a track `γ` of a
marked point determines in the larger graph differs from that in the part by the unit. -/
theorem differsBy_track {s : M.M → Q.space.W} (hs : ∀ m, s m = j (r.toFun m)) {p : M.Point}
    {a : M.marks} {γ : M.Track p a} {q : Q.Point} {b : Fin Q.graph.arcs}
    (hb : b = F.arc (r.tip a).1) {τ : Q.Track q (.inl b)} (hτ : MarkedSurface.MapsTrack s γ τ) :
    GGraph.DiffersBy φ h F.map τ (r.track γ) 1 := by
  subst hb
  obtain ⟨δ, δ', t₀, ht₀, rfl, rfl, h₁, h₂⟩ := hτ
  have hj := F.isClosedEmbedding.injective
  -- what is above the arc of the larger graph comes from above the arc of the part
  have hA : ∀ w ∈ Q.graph.above (.inl (F.arc (r.tip a).1)),
      ∃ v ∈ P.graph.above (.inl (r.tip a).1), j v = w := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨t, ht, hQ, -⟩ := F.isPart.2.2.1 (r.tip a).1 z hz.1
    exact ⟨_, ⟨(z.1, t, z.2.2), ⟨⟨hz.1.1, ht, hz.1.2.2⟩, hz.2⟩, rfl⟩, hQ.symm⟩
  have hA' : ∀ w, j w ∈ Q.graph.above (.inl (F.arc (r.tip a).1)) →
      w ∈ P.graph.above (.inl (r.tip a).1) := fun w hw => by
    obtain ⟨v, hv, hvw⟩ := hA _ hw
    exact hj hvw ▸ hv
  have hoff : ∀ v ∈ P.graph.above (.inl (r.tip a).1), v ∈ P.graph.supportᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.graph.thick_notMem _ hz.1 hz.2.ne'
  -- so the whole path lies in the part
  have hv : ∀ t : I, ∃ v : ↥P.graph.supportᶜ, j v = δ' t := fun t => by
    rcases le_total t t₀ with ht | ht
    · refine ⟨r.offMarks ⟨δ.1 t, δ.2.1 t (ht.trans_lt ht₀)⟩, (hs _).symm.trans (h₁ t ht).symm⟩
    · obtain ⟨v, hv, hvw⟩ := hA _ (h₂ t ht).1
      exact ⟨⟨v, hoff v hv⟩, hvw⟩
  choose e he using hv
  have hc : Continuous fun t => (e t : P.space.W) := by
    refine F.isClosedEmbedding.isEmbedding.continuous_iff.2 ?_
    rw [show (j ∘ fun t => (e t : P.space.W)) = fun t => (δ' t : Q.space.W) from funext he]
    exact continuous_subtype_val.comp δ'.continuous
  have hcopy : (Q.graph.copy (.inl (F.arc (r.tip a).1)) : Q.space.W) =
      j (P.graph.copy (.inl (r.tip a).1)) :=
    F.isPart.arc_eq_mid _ (by norm_num)
  let ρ : Path (r.point p).1 (P.graph.copy (.inl (r.tip a).1)) :=
    ⟨⟨e, continuous_induced_rng.2 hc⟩, Subtype.ext (hj ((he 0).trans ((h₁ 0 t₀.2.1).trans
      ((hs _).trans (congrArg (fun m => j (r.toFun m)) δ.1.source))))),
      Subtype.ext (hj ((he 1).trans ((congrArg Subtype.val δ'.target).trans hcopy)))⟩
  have hρ : r.track δ.track = .mk ρ := r.mapsTrack_iff.1 ⟨δ, ρ, t₀, ht₀, rfl, rfl,
    fun t ht => hj ((he t).trans ((h₁ t ht).trans (hs _))), fun t ht =>
      ⟨hA' _ (mem_of_eq_of_mem (he t) (h₂ t ht).1),
        fun ht' => hA' _ (mem_of_eq_of_mem (hs _).symm ((h₂ t ht).2 ht'))⟩⟩
  exact hρ ▸ GGraph.differsBy_one fun u => F.isPart.2.2.2 (e u) (δ' u) (he u).symm

/-- Such an end is carried to the end at the same marked point. -/
theorem tip_eq_of_end {s : M.EndIso Q o} (H : ∀ m, s.toFun m = j (r.toFun m)) (a : M.marks) :
    s.tip a = (F.arc (r.tip a).1, (r.tip a).2) := by
  refine end_injective Q (Eq.trans (s.apply_mark a).symm ((H a).trans
    ((congrArg j (r.apply_mark a)).trans (arc_eq_of_end F (H a ▸ s.mem_boundary a) ?_ ?_).symm)))
  · exact ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
  · norm_num

end Supplements.GraphHQFT
