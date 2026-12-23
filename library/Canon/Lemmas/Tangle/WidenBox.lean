/-
The width of the box of a tangle is immaterial for isotopy of plane diagrams: a tangle read in a
wider box has the same diagram, and isotopies of diagrams correspond.
-/
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.RescaleDiagram
import Canon.Lemmas.Tangle.CircleShift
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# Diagrams in wider boxes and in rescaled boxes

* `TangleB.widen`: a tangle read in a box of the same height and a larger width.
* `TangleB.DiagramIsotopic.rescale`: a rescaling of the box carries isotopic diagrams to isotopic
  diagrams.
* `TangleB.diagramIsotopic_widen_iff`: two diagrams are isotopic in a wider box exactly when they
  are isotopic in their own box.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The same curves, read in the box of width `w`, at least the width of the tangle, and of the
height of the tangle. -/
noncomputable def widen (T : TangleB a c) (w : ℝ) (hw : T.width ≤ w) : TangleB a c where
  width := w
  height := T.height
  width_pos := T.width_pos.trans_le hw
  height_pos := T.height_pos
  arc := T.arc
  circle := T.circle
  arc_contDiff := T.arc_contDiff
  circle_contDiff := T.circle_contDiff
  circle_periodic := T.circle_periodic
  arc_deriv_ne_zero := T.arc_deriv_ne_zero
  circle_deriv_ne_zero := T.circle_deriv_ne_zero
  arc_injective := T.arc_injective
  circle_injective := T.circle_injective
  arc_ne_circle := T.arc_ne_circle
  arc_mem_openBox i t ht := by
    obtain ⟨h1, h2, h3⟩ := T.arc_mem_openBox i t ht
    exact ⟨h1, h2.trans_le hw, h3⟩
  circle_mem_openBox j t := by
    obtain ⟨h1, h2, h3⟩ := T.circle_mem_openBox j t
    exact ⟨h1, h2.trans_le hw, h3⟩
  arc_zero_mem i := by
    obtain ⟨h1, h2, h3⟩ := T.arc_zero_mem i
    exact ⟨h1, h2.trans_le hw, h3⟩
  arc_one_mem i := by
    obtain ⟨h1, h2, h3⟩ := T.arc_one_mem i
    exact ⟨h1, h2.trans_le hw, h3⟩

/-- The image of a rescaled tangle is the image of the tangle under the rescaling of space. -/
theorem image_carrier_rescale (T : TangleB a c) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).carrier =
      (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2)) '' T.carrier := by
  simp only [carrier, rescale, image_union, image_iUnion, image_image, ← range_comp]
  rfl

/-- A rescaling of the box carries tangles with isotopic plane diagrams to tangles with isotopic
plane diagrams: the rescaled members of the family are in generic position. -/
theorem DiagramIsotopic.rescale {T T' : TangleB a c} (h : T.DiagramIsotopic T') {f g : ℝ → ℝ}
    (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).DiagramIsotopic (T'.rescale f g hf hg hf0 hg0) := by
  obtain ⟨hw, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩ := h
  refine ⟨congrArg f hw, congrArg g hh, fun s => (F s).rescale f g hf hg hf0 hg0,
    ⟨fun s => congrArg f (hF.1 s), fun s => congrArg g (hF.2.1 s),
      fun i => contDiff_scale hf hg (hF.2.2.1 i), fun j => contDiff_scale hf hg (hF.2.2.2 j)⟩,
    fun s i => ?_, fun s => hasGenericProjection_rescale (hgen s) hf hg hf0 hg0,
    congrArg f hw0, congrArg g hh0, ?_, ?_⟩
  · constructor
    · show ((f ((F s).arc i 0).1, _, _) : ℝ × ℝ × ℝ) = (f ((F 0).arc i 0).1, _, _)
      rw [(hE s i).1]
    · show ((f ((F s).arc i 1).1, _, _) : ℝ × ℝ × ℝ) = (f ((F 0).arc i 1).1, _, _)
      rw [(hE s i).2]
  · rw [image_carrier_rescale, image_carrier_rescale, hc0]
  · rw [image_carrier_rescale, image_carrier_rescale, hc1]

/-- Two tangles in one box have isotopic plane diagrams exactly when they have them in a wider
box.  An isotopy in the wider box is carried back by a rescaling of the width that is the identity
on the abscissae of both tangles. -/
theorem diagramIsotopic_widen_iff {T T' : TangleB a c} (hT : T.width = T'.width) {w : ℝ}
    (hw : T.width ≤ w) :
    (T.widen w hw).DiagramIsotopic (T'.widen w (hT.symm.trans_le hw)) ↔ T.DiagramIsotopic T' := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hδw, hm⟩ := T.exists_margin
    obtain ⟨δ', hδ', hδw', hm'⟩ := T'.exists_margin
    rcases hw.eq_or_lt with rfl | hlt
    · obtain ⟨-, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩ := h
      exact ⟨hT, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩
    -- a rescaling fixing the abscissae of both tangles and carrying `w` to `T.width`
    have hμ : 0 < min δ δ' := lt_min hδ hδ'
    obtain ⟨f, hf, hfa, hfb⟩ := IsIncrDiffeo.exists_glue isIncrDiffeo_id
      (isIncrDiffeo_add_const (T.width - w)) (a := T.width - min δ δ')
      (b := w - min δ δ' / 2) (by linarith)
      (show T.width - min δ δ' < w - min δ δ' / 2 + (T.width - w) by linarith)
    have hδle : min δ δ' ≤ T.width := (min_le_left _ _).trans hδw
    have hf0 : f 0 = 0 := hfa 0 (by linarith)
    have hfw : f w = T.width := by
      rw [hfb w (by linarith)]
      ring
    have h' := h.rescale (f := f) (g := fun t => t) hf isIncrDiffeo_id hf0 rfl
    have hfix : ∀ p ∈ T.carrier ∪ T'.carrier, (f p.1, p.2.1, p.2.2) = p := by
      intro p hp
      have hp1 : p.1 ≤ T.width - min δ δ' := by
        rcases hp with hp | hp
        · linarith [(hm p hp).2, min_le_left δ δ']
        · linarith [(hm' p hp).2, min_le_right δ δ']
      rw [hfa _ hp1]
    have e : ∀ (S : TangleB a c) (hS : S.width ≤ w), S.carrier ⊆ T.carrier ∪ T'.carrier →
        ((S.widen w hS).rescale f (fun t => t) hf isIncrDiffeo_id hf0 rfl).carrier =
          S.carrier := by
      intro S hS hsub
      rw [image_carrier_rescale]
      show (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, p.2.2)) '' S.carrier = S.carrier
      exact (EqOn.image_eq fun p hp => hfix p (hsub hp)).trans (image_id _)
    obtain ⟨-, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩ := h'
    refine ⟨hT, hh, F, hF, hE, hgen, hw0.trans hfw, hh0, ?_, ?_⟩
    · rw [hc0, e T hw subset_union_left]
    · rw [hc1, e T' (hT.symm.trans_le hw) subset_union_right]
  · rintro ⟨-, hh, F, hF, hE, hgen, hw0, hh0, hc0, hc1⟩
    have hFw : ∀ s, (F s).width ≤ w := fun s => ((hF.1 s).trans hw0).trans_le hw
    exact ⟨rfl, hh, fun s => (F s).widen w (hFw s), ⟨fun _ => rfl, hF.2.1, hF.2.2.1, hF.2.2.2⟩,
      hE, hgen, rfl, hh0, hc0, hc1⟩

end TangleB
