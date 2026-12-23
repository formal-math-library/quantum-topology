import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.InnerColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamDiscs
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StackValues

/-!
# Stacks into a small circle

Colour by the inside of a triangle. A surface that joins the points off the inside, put on a stack
that is spanned from below, has values at two colourings of an oriented end at most: that by the
inside and the false one. The small circle is a disc there, so the first value is `i` times the
second.

## Main results

* `ClarkMorrisonWalker.IsFramedEnd.exists_innerCircle`;
* `ClarkMorrisonWalker.IsFramedPair.seamedColour_stack_inner`,
  `ClarkMorrisonWalker.IsFramedPair.sum_seamedColour_stack_inner`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Sum DisorientedSurface

variable {D₀ D D' : LinkDiagram} {O : Finset (Fin D₀.numCrossings)}
  {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair}
  {h : Bool} {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

/-- At an oriented state the inside is one circle. -/
theorem IsFramedEnd.exists_innerCircle (hE : IsFramedEnd D B F π h v base)
    (hF : ∀ k, F.forward k = F.forward 0) (hor : ∀ z, ¬IsDisorientedAt D B z) :
    ∃ s, stateColour (innerColour F v base) B (inl s) = true ∧
      ∀ t, stateColour (innerColour F v base) B (inl t) = true → t = s := by
  obtain ⟨a, hz⟩ := exists_liesOn B (inl (cornerSlot F.clockwise v base (0, 0)))
  rcases a with s | m
  swap
  · exact absurd m.1.1.2 (hor _)
  have hs : stateColour (innerColour F v base) B (inl s) = true :=
    (stateColour_eq (hE.isColoured_innerColour hF) hz).trans
      ((innerColour_cornerSlot _).trans rfl)
  exact ⟨s, hs, fun t ht => hE.eq_of_stateColour_innerColour hF (fun j => hor _) ht hs⟩

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  {φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles}
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  {hm : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate}
  {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')
  (hF : ∀ k, F.forward k = F.forward 0) [IsEmpty (StateMark D₀ O)] [IsEmpty (StateMark D' B')]
  (hor : ∀ z, ¬IsDisorientedAt D' B' z)
  {L : DisorientedSurface (disorientedSmoothing D₀ O) (disorientedSmoothing D B)}
  {k₀ : PointColouring D₀}
  (hL : L.IsColouredBy (stateColour k₀ O) (stateColour (innerColour F v base) B))
  (hLs : L.SpansFromBelow)

include hjoin hF hor

/-- **The small circle is a disc**, so its colour turns the value by `i`. -/
theorem seamedColour_stack_inner (x : (disorientedSmoothing D₀ O).Circle → Bool) :
    haveI : IsEmpty (disorientedSmoothing D₀ O).Mark := ‹IsEmpty (StateMark D₀ O)›
    haveI : IsEmpty (disorientedSmoothing D' B').Mark := ‹IsEmpty (StateMark D' B')›
    (L.stack (stateSurface hm join)).seamedColour x
        (fun s => stateColour (innerColour F v' base') B' (inl s)) =
      Complex.I * (L.stack (stateSurface hm join)).seamedColour x fun _ => false := by
  have : IsEmpty (disorientedSmoothing D₀ O).Mark := ‹IsEmpty (StateMark D₀ O)›
  have : IsEmpty (disorientedSmoothing D' B').Mark := ‹IsEmpty (StateMark D' B')›
  obtain ⟨s₀, hs₀, hu⟩ := hP.upper.exists_innerCircle hF hor
  set x' := fun s => stateColour (innerColour F v' base') B' (inl s)
  have hd := seamedColour_stack_update L (g := stateSurface hm join) (u := s₀)
    (disc_mem_regions_stateSurface fun p q hpq => ?_) x x'
  · have h₁ : Function.update x' s₀ true = x' := by
      rw [← hs₀]; exact Function.update_eq_self _ _
    have h₂ : Function.update x' s₀ false = fun _ => false := by
      funext t
      by_cases ht : t = s₀
      · subst ht; rw [Function.update_self]
      · rw [Function.update_of_ne ht]
        exact Bool.eq_false_iff.2 fun e => ht (hu t e)
    rwa [h₁, h₂] at hd
  obtain ⟨P, hj, rfl, rfl⟩ := (hjoin _ _).1 hpq
  exact ⟨id, fun hl => Bool.false_ne_true ((hP.innerColour_map φ hj).symm.trans
    ((stateColour_eq (hP.upper.isColoured_innerColour hF) hl).symm.trans hs₀))⟩

include hL hLs

/-- **Two colourings above at most.** A sum over the colourings of the oriented end has the
term of the inside and that of the false colours alone. -/
theorem sum_seamedColour_stack_inner
    (V : ((disorientedSmoothing D' B').Circle → Bool) → ℂ) :
    haveI : IsEmpty (disorientedSmoothing D₀ O).Mark := ‹IsEmpty (StateMark D₀ O)›
    haveI : IsEmpty (disorientedSmoothing D' B').Mark := ‹IsEmpty (StateMark D' B')›
    ∑ y, (L.stack (stateSurface hm join)).seamedColour (fun s => stateColour k₀ O (inl s)) y *
        V y =
      (L.stack (stateSurface hm join)).seamedColour (fun s => stateColour k₀ O (inl s))
          (fun s => stateColour (innerColour F v' base') B' (inl s)) *
          V (fun s => stateColour (innerColour F v' base') B' (inl s)) +
        (L.stack (stateSurface hm join)).seamedColour (fun s => stateColour k₀ O (inl s))
          (fun _ => false) * V fun _ => false := by
  have : IsEmpty (disorientedSmoothing D₀ O).Mark := ‹IsEmpty (StateMark D₀ O)›
  have : IsEmpty (disorientedSmoothing D' B').Mark := ‹IsEmpty (StateMark D' B')›
  obtain ⟨s₀, hs₀, hu⟩ := hP.upper.exists_innerCircle hF hor
  refine Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _)
    (fun e => Bool.false_ne_true ((congrFun e s₀).symm.trans hs₀)) fun y _ hy =>
      mul_eq_zero_of_left ?_ _
  by_contra h₀
  obtain ⟨cM, h₁, h₂⟩ := exists_isColouredBy_of_ne_zero h₀
  replace h₁ : L.IsColouredBy (stateColour k₀ O) cM := by rw [stateColour_eq_elim k₀]; exact h₁
  obtain rfl := hLs.eq_upper hL h₁
  have hk := hP.lower.isColoured_innerColour hF
  have hk' := hP.upper.isColoured_innerColour hF
  have hoff : ∀ t, stateColour (innerColour F v' base') B' (inl t) = false → y t = false := by
    intro t ht
    obtain ⟨Q, hQ⟩ := exists_point (inl t : _ ⊕ StateMark D' B' × Bool)
    obtain ⟨P, rfl⟩ : ∃ P, Sum.map G φ P = Q :=
      ⟨Sum.map G.symm φ.symm Q, by cases Q <;> simp⟩
    have hP' : innerColour F v base P = false := (hP.innerColour_map_eq φ P).symm.trans
      ((stateColour_eq hk' hQ).symm.trans ht)
    obtain ⟨b, hb⟩ := exists_liesOn B P
    refine (h₂.eq_of_join (p := inl P) (q := inr _) (a := inl b) (b := inr (inl t))
      ((hjoin _ _).2 ⟨P, isJoinedPoint_of_innerColour hP', rfl, rfl⟩) hb hQ).symm.trans ?_
    exact (stateColour_eq hk hb).trans hP'
  cases hy₀ : y s₀
  · refine hy.2 (funext fun t => ?_)
    cases ht : stateColour (innerColour F v' base') B' (inl t)
    · exact hoff t ht
    · rw [hu t ht]; exact hy₀
  · refine hy.1 (funext fun t => ?_)
    cases ht : stateColour (innerColour F v' base') B' (inl t)
    · exact hoff t ht
    · rw [hu t ht]; exact hy₀

end IsFramedPair

end Canon.ClarkMorrisonWalker

end
