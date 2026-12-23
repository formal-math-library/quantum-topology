/-
The state of the loop with a stick whose stick has colour zero.
-/
import Canon.Lemmas.Skein.StickGraph
import Canon.Lemmas.Skein.StripGraphExamples

/-!
# The loop with an uncoloured stick

An edge of colour zero counts for nothing: with the stick coloured zero and the loop coloured
one, the core circle of the annulus is the state of the loop with a stick, and the element of
the coloured graph is the class of the vertical band over it, as for the loop alone.

## Main results

* `Skein.StickGraph.exists_isColouredSkein`: the element of the loop with an uncoloured stick.
-/

open scoped Manifold ContDiff
open Set Skein.RingGraph

noncomputable section

namespace Skein.StickGraph

/-- The core circle does not meet the stick or the tip. -/
theorem disjoint_core : Disjoint core (stick '' rect ∪ tip) := by
  have h : ∀ τ σ : ℝ, 1 ≤ σ → half true (τ, σ) ∉ core := fun τ σ hσ hx => by
    have : radius σ = radius 0 := by
      rw [radius_zero, ← norm_halfPlane true (τ, σ)]; exact hx
    linarith [radius_strictMono.injective this]
  rw [disjoint_right]
  rintro _ (⟨q, hq, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact h _ _ (stickParam_mem hq).2.1.1
  · exact h _ _ (by linarith [hy.1])

/-- With the stick coloured zero and the loop coloured one, the core circle is a state. -/
theorem isState_core (D : ∀ e, TemperleyLiebB.Diagram (![1, 0] e) (![1, 0] e)) :
    graph.IsState ![1, 0] D core := by
  have hc : cableCentre 1 0 = 0 := by norm_num [cableCentre]
  obtain ⟨hsup, hend, hedge, hdisc⟩ := StripGraphExamples.isState_ring_core
  have hvp : graph.vertexPoints ![1, 0] 0 =
      StripGraphExamples.ring.vertexPoints (fun _ => 1) 0 := by
    ext x
    constructor
    · rintro ⟨⟨e, b⟩, -, k, rfl⟩
      rcases Fin.exists_fin_two.1 ⟨e, rfl⟩ with (rfl : e = 0) | (rfl : e = 1)
      · exact ⟨(0, b), by simp [StripGraph.halfEdges, StripGraphExamples.ring], k, rfl⟩
      · exact (show Fin 0 from k).elim0
    · rintro ⟨⟨e, b⟩, -, k, rfl⟩
      obtain rfl := Subsingleton.elim e 0
      exact ⟨(0, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, k, rfl⟩
  have hmem : ∀ b : Bool, ((0 : Fin 2), b) ∈ graph.halfEdges 0 := fun b =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  refine ⟨?_, Fin.forall_fin_two.2 ⟨fun b => hend 0 b, fun b => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun x hx => ?_, fun x hx => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · intro x hx
    rcases hsup hx with h | h
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨0, hv⟩)
    · obtain ⟨e, he⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨0, he⟩)
  · refine (eq_empty_of_forall_notMem fun x hx => ?_).trans
      (range_eq_empty_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))).symm
    obtain ⟨hx, s, hs, rfl⟩ := hx
    exact disjoint_left.1 disjoint_core hx
      (Or.inl ⟨(if b then 1 else 0, s), ⟨by cases b <;> simp, hs⟩, rfl⟩)
  · obtain ⟨a, ha⟩ := hedge 0 x hx
    have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
      Fintype.card_le_one_iff_subsingleton.1 (by decide)
    exact ⟨a, Subsingleton.elim (α := TemperleyLiebB.Diagram 1 1)
      (TemperleyLiebB.Diagram.id 1) (D 0) ▸ ha⟩
  · exact absurd (Or.inl hx.2) (disjoint_left.1 disjoint_core hx.1)
  · obtain ⟨⟨e, b⟩, -, ⟨e', b'⟩, -, hne, k, k', he⟩ := hdisc 0 x hx
    obtain rfl := Subsingleton.elim e 0
    obtain rfl := Subsingleton.elim e' 0
    refine ⟨(0, b), hmem b, (0, b'), hmem b', fun h => hne ?_, k, k', ?_⟩
    · cases h
      rfl
    · rw [hvp]
      exact he
  · exact absurd (Or.inr hx.2) (disjoint_left.1 disjoint_core hx.1)

/-- With the stick coloured zero and the loop coloured one, the element of the graph is the
class of the vertical band over the core circle, as for the loop alone. -/
theorem exists_isColouredSkein (o : Manifold.Orientation (𝓡 2) region) (A : ℂˣ) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (region × ℝ),
      (L : Set (region × ℝ)) = core ×ˢ Icc (-1) 1 ∧
      graph.IsColouredSkein o A ![1, 0] (SkeinModule.mk (thickenedOrientation o) ℂ A L) := by
  obtain ⟨L, hL⟩ := exists_framedLink_core
  have h1 : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  have h0 : Subsingleton (TemperleyLiebB.Diagram 0 0) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  have hsub : ∀ e, Subsingleton (TemperleyLiebB.Diagram (![1, 0] e) (![1, 0] e)) :=
    fun e => by fin_cases e <;> assumption
  refine ⟨L, hL, fun _ => L, fun D => ⟨core, isState_core D, hL⟩, ?_⟩
  rw [Fintype.sum_subsingleton _ (fun e => TemperleyLiebB.Diagram.id (![1, 0] e)),
    Finset.prod_eq_one fun e _ => ?_, one_smul]
  fin_cases e <;> exact Finsupp.single_eq_same

end Skein.StickGraph

end
