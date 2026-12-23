/-
The map of graphs onto the graph in which an edge is collapsed.
-/
import Canon.Lemmas.Surface.FatGraph.Collapse.Slide
import Canon.Lemmas.Surface.FatGraph.Contract.Collapse

/-!
# The collapse of an edge as a map of graphs

* `Surface.FatGraph.IsCollapsibleEdge.exists_collapseWalk`: the collapsed graph is reached by an
  edge collapse, which keeps the other darts.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {e : G.Dart}

namespace IsCollapsibleEdge

variable (he : G.IsCollapsibleEdge e)

include he

/-- **The collapsed graph is reached by an edge collapse.** -/
theorem exists_collapseWalk : ∃ w : WalkMap G (G.collapseEdge he),
    w.IsEdgeCollapse e ∧
      (∀ d (hd : ¬ G.OnEdge e d), w.word d = [⟨d, hd⟩] ∧ w.base d = ⟨d, hd⟩) ∧
      (∀ d, G.OnEdge e d → w.word d = [] ∧ G.AtEnds e (w.base d).1) := by
  -- a dart which stays at one of the ends
  obtain ⟨o, ho⟩ : ∃ o : (G.collapseEdge he).Dart, G.AtEnds e o.1 := by
    rcases he.exists_other with h | h
    · exact ⟨⟨G.σ e, fun k => k.elim h (he.apply_ne e (Or.inl rfl))⟩,
        (atEnds_congr (sameVertex_σ e)).1 (atEnds_of_onEdge (Or.inl rfl))⟩
    · refine ⟨⟨G.σ (G.τ e), fun k => k.elim (fun k => ?_) h⟩,
        (atEnds_congr (sameVertex_σ (G.τ e))).1 (atEnds_of_onEdge (Or.inr rfl))⟩
      exact he.apply_ne (G.τ e) (Or.inr rfl) (k.trans (G.τ_τ e).symm)
  let b : G.Dart → (G.collapseEdge he).Dart := fun d => if h : G.OnEdge e d then o else ⟨d, h⟩
  let l : G.Dart → List (G.collapseEdge he).Dart := fun d =>
    if h : G.OnEdge e d then [] else [⟨d, h⟩]
  have hb : ∀ d (hd : ¬ G.OnEdge e d), b d = ⟨d, hd⟩ := fun d hd => dif_neg hd
  have hl : ∀ d (hd : ¬ G.OnEdge e d), l d = [⟨d, hd⟩] := fun d hd => dif_neg hd
  have hl₀ : ∀ d, G.OnEdge e d → l d = [] := fun d hd => dif_pos hd
  have hends : ∀ d, G.AtEnds e (b d).1 ↔ G.AtEnds e d := fun d => by
    by_cases hd : G.OnEdge e d
    · rw [show b d = o from dif_pos hd]
      exact iff_of_true ho (atEnds_of_onEdge hd)
    · rw [hb d hd]
  have hv : ∀ {c d}, G.SameVertex c d → (G.collapseEdge he).SameVertex (b c) (b d) := by
    intro c d h
    refine he.sameVertex_iff.2 ?_
    by_cases hc : G.AtEnds e c
    · exact Or.inr ⟨(hends c).2 hc, (hends d).2 ((atEnds_congr h).1 hc)⟩
    · have hd : ¬ G.AtEnds e d := fun k => hc ((atEnds_congr h).2 k)
      rw [hb c fun k => hc (atEnds_of_onEdge k), hb d fun k => hd (atEnds_of_onEdge k)]
      exact Or.inl h
  let w : WalkMap G (G.collapseEdge he) :=
    { base := b
      word := l
      base_σ := fun d => hv (sameVertex_σ d)
      word_τ := fun d => by
        by_cases hd : G.OnEdge e d
        · rw [hl₀ _ hd.τ, hl₀ _ hd]
          rfl
        · rw [hl _ hd, hl _ fun k => hd (onEdge_τ_iff.1 k)]
          rfl
      isWalk := fun d => by
        by_cases hd : G.OnEdge e d
        · rw [hl₀ _ hd]
          exact he.sameVertex_iff.2 (Or.inr ⟨(hends _).2 (atEnds_of_onEdge hd),
            (hends _).2 (atEnds_of_onEdge hd.τ)⟩)
        · rw [hl _ hd, hb _ hd, hb _ fun k => hd (onEdge_τ_iff.1 k)]
          exact isWalk_singleton (G := G.collapseEdge he) ⟨d, hd⟩ }
  have hkept : ∀ {d a'}, l d = [a'] → ¬ G.OnEdge e d ∧ d = a'.1 := fun {d a'} h => by
    have hd : ¬ G.OnEdge e d := fun k => by
      rw [hl₀ d k] at h
      cases h
    exact ⟨hd, congrArg Subtype.val (List.singleton_inj.1 ((hl d hd).symm.trans h))⟩
  refine ⟨w, ⟨he.not_loop, he.exists_other, fun d => ?_, fun d => ?_, fun y => ⟨y.1, hl _ y.2⟩,
    fun c d a' h h' => (hkept h).2.trans (hkept h').2.symm, WalkMap.next_eq_of_chain ?_⟩,
    fun d hd => ⟨hl d hd, hb d hd⟩,
    fun d hd => ⟨hl₀ d hd, (hends d).2 (atEnds_of_onEdge hd)⟩⟩
  · exact ⟨fun h => by_contra fun k => (List.cons_ne_nil _ _) ((hl d k).symm.trans h), hl₀ d⟩
  · show (l d).length ≤ 1
    by_cases hd : G.OnEdge e d
    · rw [hl₀ _ hd]
      exact Nat.zero_le _
    · rw [hl _ hd]
      exact le_rfl
  rintro x ⟨a', ha'⟩ hx
  obtain ⟨-, rfl⟩ := hkept hx
  have hnext : ((G.collapseEdge he).next ⟨x, ha'⟩).1 = skipEdge G e G.σ (G.τ x) := rfl
  have e₁ : G.next^[1] x = G.σ (G.τ x) := rfl
  have e₂ : G.next^[2] x = G.σ (G.τ (G.σ (G.τ x))) := rfl
  have e₃ : G.next^[3] x = G.σ (G.τ (G.σ (G.τ (G.σ (G.τ x))))) := rfl
  have hfin : ∀ {y : G.Dart}, y = skipEdge G e G.σ (G.τ x) →
      l y = [(G.collapseEdge he).next ⟨x, ha'⟩] := fun {y} h => by
    subst h
    exact hl _ ((G.collapseEdge he).next ⟨x, ha'⟩).2
  by_cases h₁ : G.OnEdge e (G.σ (G.τ x))
  · by_cases h₂ : G.OnEdge e (G.σ (G.τ (G.σ (G.τ x))))
    · refine ⟨3, by omega, fun i h0 hi => ?_, hfin ?_⟩
      · interval_cases i
        exacts [hl₀ _ h₁, hl₀ _ h₂]
      · rw [e₃, skipEdge, if_pos h₁, if_pos h₂]
    · refine ⟨2, by omega, fun i h0 hi => ?_, hfin ?_⟩
      · interval_cases i
        exact hl₀ _ h₁
      · rw [e₂, skipEdge, if_pos h₁, if_neg h₂]
  · refine ⟨1, Nat.one_pos, fun i h0 hi => by omega, hfin ?_⟩
    rw [e₁, skipEdge, if_neg h₁]

end IsCollapsibleEdge

end FatGraph

end Surface

end
