/-
The smoothings of a code with virtual crossings, as splices with cusp weights.
-/
import Canon.Lemmas.Virtual.Arrow.StateBound

/-!
# Smoothings as weighted splices

A smoothing of a crossing of an oriented code either follows the orientation or joins two darts of
one direction; the latter is read off from the directions of the two darts that it joins.  So the
smoothings of a state, straight at the virtual crossings, with the cusp weight wherever they join
two darts of one direction, satisfy the hypotheses of the bound by the virtual crossings.

## Main results

* `Virtual.Arrow.smoothWeight`: the weights of a pairing of the darts.
* `Virtual.Arrow.stateSplice_smooth`: the hypotheses of `Virtual.Arrow.StateSplice`.
-/

open Diagram Finset

namespace Virtual.Arrow

variable {D : PD}

/-- The weights of a pairing `δ` of the darts at the crossings: the cusp weight where it joins two
darts of one direction, zero where it follows the orientation. -/
def smoothWeight (D : PD) (o : D.Orientation) (δ : Equiv.Perm D.Dart) (d : D.Dart) : ℤ :=
  if o.out (δ d) = o.out d then cuspWeight D o d else 0

set_option synthInstance.maxSize 4000 in
/-- At one crossing each smoothing joins either only darts of one direction or only darts of two
directions, and never opposite darts. -/
private theorem smooth_cases : ∀ out ov : ZMod 4 → Bool, ∀ s : Bool,
    out 2 = (!out 0) → out 3 = (!out 1) → (∀ i, ov (i + 1) = !ov i) →
      ∀ i, (if ov i = s then i + 1 else i - 1) ≠ i ∧ (if ov i = s then i + 1 else i - 1) ≠ i + 2 ∧
        ∀ j, ((out (if ov i = s then i + 1 else i - 1) = out i) ↔
          (out (if ov j = s then j + 1 else j - 1) = out j)) := by
  decide

/-- **The smoothings of a state are weighted splices.**  Let `δ` go straight on at the crossings in
`V` and be the smoothing of `s` at every other crossing; with the weights read off from the
orientation it satisfies the hypotheses of the bound by `V`. -/
theorem stateSplice_smooth (o : D.Orientation) (V : Finset D.Crossing) (s : D.State)
    (δ : Equiv.Perm D.Dart) (hinv : ∀ d, δ (δ d) = d)
    (hV : ∀ d : D.Dart, d.1 ∈ V → δ d = D.opp d)
    (hs : ∀ d : D.Dart, d.1 ∉ V → δ d = D.smooth s d) :
    StateSplice o V δ (smoothWeight D o δ) := by
  have hsm : ∀ c i, D.smooth s (c, i) = (c, if D.isOver (c, i) = s c then i + 1 else i - 1) :=
    fun c i => by unfold PD.smooth; split <;> rfl
  refine ⟨hinv, fun d => ?_, fun d hd => ⟨hV d hd, ?_⟩, fun c hc => ?_⟩
  · by_cases hd : d.1 ∈ V
    · rw [hV d hd]
      rfl
    · obtain ⟨c, i⟩ := d
      rw [hs _ hd, hsm]
  · rw [smoothWeight, hV d hd, o.out_opp, if_neg]
    exact Bool.not_ne_self _
  · have h0 := o.out_opp (c, 0)
    have h1 := o.out_opp (c, 1)
    simp only [PD.opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at h0 h1
    have key := smooth_cases (fun i => o.out (c, i)) (fun i => D.isOver (c, i)) (s c) h0 h1
      (D.isOver_rot c)
    have hδ : ∀ i, δ (c, i) = (c, if D.isOver (c, i) = s c then i + 1 else i - 1) := fun i => by
      rw [hs _ hc, hsm]
    by_cases hdis : o.out (δ (c, 0)) = o.out (c, 0)
    · refine Or.inr fun i => ?_
      have hi : o.out (δ (c, i)) = o.out (c, i) := by
        rw [hδ i]
        exact ((key i).2.2 0).2 (by rw [hδ 0] at hdis; exact hdis)
      refine ⟨hi, fun e => (key i).1 ?_, by rw [smoothWeight, if_pos hi]⟩
      rw [hδ i] at e
      exact congrArg Prod.snd e
    · refine Or.inl fun i => ?_
      have hi : ¬o.out (δ (c, i)) = o.out (c, i) := fun e => by
        rw [hδ i] at e
        rw [hδ 0] at hdis
        exact hdis (((key i).2.2 0).1 e)
      refine ⟨by revert hi; cases o.out (δ (c, i)) <;> cases o.out (c, i) <;> simp, fun e => ?_,
        by rw [smoothWeight, if_neg hi]⟩
      rw [hδ i] at e
      exact (key i).2.1 (congrArg Prod.snd e)

end Virtual.Arrow
