/-
Representatives with invariant monogons.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.CapHomotopy
import Canon.Lemmas.Surface.FatGraph.Contract.CapInduced
import Canon.Lemmas.Surface.FatGraph.Contract.Transfer
import Canon.Lemmas.Surface.FatGraph.CycleClass

/-!
# Shrinking invariant monogons of a representative

A representative winds round every invariant monogon, and the map without the letters of such
monogons represents the same class on the graph in which they are punctures.

* `Surface.FatGraph.Represents.isLoopInvariant`: representatives wind round invariant monogons.
* `Surface.FatGraph.Represents.capMap`: the map of the graph without the monogons represents the
  same class.
-/

noncomputable section

open scoped Manifold
open Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph} {L : Set G.Dart} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)} {g : FatMap G G}

/-- The level change along an edge path on a loop counts its two directions. -/
theorem sum_loopLevel_eq {c : G.Dart} (l : List G.Dart) :
    (l.map (G.loopLevel c)).sum = (l.count (G.τ c) : ℤ) - l.count c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hne : G.τ c ≠ c := G.τ_ne c
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, loopLevel, beq_iff_eq,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rcases eq_or_ne a c with rfl | h₁
    · rw [if_pos rfl, if_neg hne.symm, if_pos rfl]
      omega
    · rw [if_neg h₁, if_neg h₁]
      split_ifs <;> omega

/-- A representative winds round every invariant monogon. -/
theorem Represents.isLoopInvariant (h : Represents g f) (hL : G.IsMonogonSet L)
    (hmem : ∀ b ∈ L, ∀ e ∈ g.word b, G.OnLoop L e)
    (hoff : ∀ d, ¬ G.OnLoop L d → ∃ e ∈ g.word d, ¬ G.OnLoop L e) : g.IsLoopInvariant L where
  mem_loop := hmem
  exists_off := hoff
  level_ne b hb c hc hw h0 := by
    rw [FatMap.runLevel, List.take_length, sum_loopLevel_eq] at h0
    have hbal : G.IsBalanced (g.word b) := fun e => by
      by_cases he : e = c
      · subst he
        omega
      by_cases he' : e = G.τ c
      · subst he'
        rw [G.τ_τ]
        omega
      have z : ∀ a, a ≠ c → a ≠ G.τ c → (g.word b).count a = 0 := fun a h₁ h₂ =>
        List.count_eq_zero.2 fun ha => (hw a ha).elim h₁ h₂
      rw [z e he he', z (G.τ e) (fun k => he' (by rw [← k, G.τ_τ]))
        (fun k => he (by rw [← G.τ_τ e, k, G.τ_τ]))]
    have hone := h.isBalanced_of_wordImage (u := b) (l := [b])
      ⟨SameVertex.refl G b, (hL.sameVertex_τ hb).symm⟩
      (by rw [WalkMap.wordImage_cons, WalkMap.wordImage_nil, List.append_nil]; exact hbal) b
    simp [(G.τ_ne b).symm] at hone

/-- **Shrinking invariant monogons.**  The map of the graph without them represents the same
class. -/
theorem Represents.capMap (h : Represents g f) (hL : G.IsMonogonSet L)
    (hg : g.IsLoopInvariant L) : Represents (g.capMap hL hg) f := by
  obtain ⟨Φ, hΦ⟩ := hL.exists_isInducedBy
  refine h.of_intertwined hΦ fun P F F' hP hF hF' => ?_
  obtain ⟨gb, hgw, hgb, hF⟩ := hF
  obtain ⟨gb', hgw', hgb', hF'⟩ := hF'
  obtain ⟨M₁, hM₁⟩ := (gb.comp hL.capWalk).exists_isSpaceMap
  obtain ⟨M₂, hM₂⟩ := (hL.capWalk.comp gb').exists_isSpaceMap
  have e₁ : M₁.Homotopic (F.comp P) := WalkMap.homotopic_comp (fun _ => SameVertex.refl _ _)
    (fun _ => PathEquiv.refl _) hP hF hM₁
  have e₂ : M₂.Homotopic (P.comp F') := WalkMap.homotopic_comp (fun _ => SameVertex.refl _ _)
    (fun _ => PathEquiv.refl _) hF' hP hM₂
  exact e₂.symm.trans ((((FatMap.homotopic_capMap hL hg hgw hgb hgw' hgb').isSpaceMap hM₁
    hM₂).symm).trans e₁)

end FatGraph

end Surface

end
