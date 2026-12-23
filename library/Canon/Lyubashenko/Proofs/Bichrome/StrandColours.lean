/-
The colours of the strands of graphs with loops added, and of their drawings.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Other.Proofs.Lemmas.Skein.RibbonDrawing.LoopColour

/-!
# Colours of drawn strands

A graph with loops added has the strands of the graph and the loops; if the loops have distinct
colours that the graph does not have, each of these is the colour of one loop and of nothing else,
in every isotopic graph.

## Main results

* `Lyubashenko.Bichrome.strandColour_withLoops`: the colours of a graph with loops.
* `Lyubashenko.Bichrome.exists_loop_of_isIsotopic_withLoops`: a fresh colour is that of one loop.
-/

open CategoryTheory MonoidalCategory Set
open Canon Canon.SlicedTangle Canon.Skein
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

section WithLoops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : RibbonLevel.ClosedGraph C} {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {c : Fin L.numComponents → C} {hd : Disjoint L.image G.1.image}

/-- A strand of a graph with loops is one of the loops or has the colour of a strand of the
graph. -/
theorem strand_withLoops_cases (e : (RibbonValue.withLoops G L c hd).1.Strand) :
    (∃ i, e = .inl (Fin.castAdd G.1.numLoops i) ∧
        (RibbonValue.withLoops G L c hd).1.strandColour e = c i) ∨
      ∃ e₀, (RibbonValue.withLoops G L c hd).1.strandColour e = G.1.strandColour e₀ := by
  rcases e with j | j
  · change Fin (L.numComponents + G.1.numLoops) at j
    induction j using Fin.addCases with
    | left i =>
      refine .inl ⟨i, rfl, ?_⟩
      show Fin.append c G.1.loopColour (Fin.castAdd _ i) = _
      erw [Fin.append_left]
    | right i =>
      refine .inr ⟨.inl i, ?_⟩
      show Fin.append c G.1.loopColour (Fin.natAdd L.numComponents i) = _
      erw [Fin.append_right]
      rfl
  · change Fin (0 + G.1.numEdges) at j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · exact j.elim0
    refine .inr ⟨.inr j, ?_⟩
    show Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
    erw [Equiv.symm_apply_apply]
    rfl

/-- The colour of every strand of a graph with loops is that of a loop or of a strand of the
graph. -/
theorem strandColour_withLoops (e : (RibbonValue.withLoops G L c hd).1.Strand) :
    (∃ i, (RibbonValue.withLoops G L c hd).1.strandColour e = c i) ∨
      ∃ e₀, (RibbonValue.withLoops G L c hd).1.strandColour e = G.1.strandColour e₀ :=
  (strand_withLoops_cases e).imp_left fun ⟨i, _, h⟩ => ⟨i, h⟩

/-- The colours of an isotopic graph are those of the loops and of the graph. -/
theorem strandColour_of_isIsotopic_withLoops {G₀ : RibbonLevel.ClosedGraph C}
    (h : (RibbonValue.withLoops G L c hd).IsIsotopic G₀) (e : G₀.1.Strand) :
    (∃ i, G₀.1.strandColour e = c i) ∨ ∃ e₀, G₀.1.strandColour e = G.1.strandColour e₀ := by
  obtain ⟨eL, eE, hcol⟩ := h.exists_strandEquiv
  obtain ⟨e, rfl⟩ := (Equiv.sumCongr eL eE).surjective e
  rw [hcol]
  exact strandColour_withLoops e

/-- The ends in a drawing of a graph isotopic to a graph with loops have the colours of the loops
and of the graph. -/
theorem colour_of_mem_slice_withLoops {G₀ : RibbonLevel.ClosedGraph C}
    (h : (RibbonValue.withLoops G L c hd).IsIsotopic G₀) {d : ClosedRibbonGraphDiagram C}
    (hdraw : IsDrawing (RibbonPicture.ofGraph G₀.1) d) {x : Slice C (CouponColour C)}
    (hx : x ∈ d.slices) {z : TangleEnd C} (hz : z ∈ x.src ++ x.tgt) :
    (∃ i, z.1 = c i) ∨ ∃ e₀, z.1 = G.1.strandColour e₀ := by
  obtain ⟨e, he⟩ := hdraw.exists_strandColour_eq hx hz
  rw [← he]
  exact strandColour_of_isIsotopic_withLoops h e

/-- **A fresh colour is that of one loop alone.**  If the loops have distinct colours that the
graph does not have, then in every isotopic graph the colour of a loop is that of one loop, of no
other strand and of no place at a coupon. -/
theorem exists_loop_of_isIsotopic_withLoops (hc : Function.Injective c)
    (hfresh : ∀ i e₀, G.1.strandColour e₀ ≠ c i) {G₀ : RibbonLevel.ClosedGraph C}
    (h : (RibbonValue.withLoops G L c hd).IsIsotopic G₀) (i : Fin L.numComponents) :
    ∃ j : Fin G₀.1.numLoops, G₀.1.loopColour j = c i ∧
      (∀ e, G₀.1.strandColour e = c i → e = Sum.inl j) ∧
      ∀ m, ∀ a ∈ (G₀.1.label m).bottom ++ (G₀.1.label m).top, a.1 ≠ c i := by
  obtain ⟨eL, eE, hcol⟩ := h.exists_strandEquiv
  have hi : (RibbonValue.withLoops G L c hd).1.strandColour
      (.inl (Fin.castAdd G.1.numLoops i)) = c i := by
    show Fin.append c G.1.loopColour (Fin.castAdd _ i) = _
    erw [Fin.append_left]
  have huniq : ∀ e, G₀.1.strandColour e = c i →
      e = Sum.inl (eL (Fin.castAdd G.1.numLoops i)) := fun e he => by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr eL eE).surjective e
    rw [hcol] at he
    rcases strand_withLoops_cases e with ⟨i', rfl, h'⟩ | ⟨e₀, h'⟩
    · rw [hc (h'.symm.trans he)]
      rfl
    · exact absurd (h'.symm.trans he) (hfresh i e₀)
  refine ⟨eL (Fin.castAdd G.1.numLoops i), (hcol _).trans hi, huniq, fun m a ha hai => ?_⟩
  obtain ⟨b, hb⟩ := G₀.1.exists_edgeColour_eq m ha
  exact Sum.inr_ne_inl (huniq (.inr b) (hb.trans hai))

end WithLoops

end Lyubashenko.Bichrome

end
