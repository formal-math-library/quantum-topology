/-
Erasing a mark at a chord does not change the value of a diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordBridged
import Canon.Lemmas.RibbonGraph.EvalLaws.CutCutting
import Canon.Lemmas.RibbonGraph.EvalLaws.CutMarkJoin
import Canon.Lemmas.RibbonGraph.EvalLaws.CutTransportFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureDiamond
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureSubset
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureVal
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponMark

/-!
# Erasing a mark at a chord does not change the value

Let `x` be a cut of a ribbon diagram `D` along a chord of a square, and `x.diagram` the diagram
with a coupon, the mark, inserted at the cut: its square is the square of the cut, it has one
leg on each base, and it is coloured by an identity. The value of a cutting of `x.diagram` is
the value of a cutting of a diagram with the figure of `D`.

The proof compares three diagrams without coupons over the bottom of the restricted cutting of
`Canon.Lemmas.RibbonGraph.EvalLaws.CutCutting`, for one small width `δ` of the splices:

* the diagram `Y` in which the two ribbons of the mark are joined by the bridge across its
  square (`RibbonGraphB.Diagram.IsMark.exists_joined_of_order`): the value of the cutting is the
  value of `Y` after the plugs of the old coupons;
* the diagram `E` cut along the restricted tails, in which the ribbon of the cut runs along its
  arc;
* the diagram `F` with the tangle of `E` in which the arc is replaced by the bridge
  (`RibbonGraphB.Diagram.Cut.exists_bridged`).

The figure of `Y` lies in the figure of `F` (`RibbonGraphB.Diagram.Cut.figure_cut_subset`), so
the two figures are equal (`RibbonGraphB.Diagram.figure_fst_eq_of_subset`) and `Y`, `F`, `E`
have one value.

## Main results

* `RibbonGraphB.Diagram.Cut.exists_cutting_val_eq`: every cutting of the diagram with the mark
  whose bands, below their attaching edges, meet no square has the value of a cutting of a
  diagram with the figure of `D`.
* `RibbonGraphB.Diagram.ErasesIn.val_eq`: erasing a mark does not change the value of a diagram
  without annular ribbons. A diagram with a mark has the figure of the diagram without the mark
  with a coupon inserted at a cut along the chord of the square of the mark, which reduces the
  statement to the first one.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-- **Erasing the mark at a chord, for a cutting.** Let `x` be a cut along a chord of a diagram
`D` without annular ribbons between centred boundaries, such that the diagram with the mark
inserted at `x` has no annular ribbons. For every cutting of the diagram with the mark whose
bands, below their attaching edges, meet no square, some diagram with the figure of `D` has a
cutting with the same value. -/
theorem exists_cutting_val_eq (hx : x.IsChord) (hD : ∀ r, D.graph.annular r = false)
    (hW : ∀ r, x.diagram.graph.annular r = false) (X : x.diagram.Cutting)
    (hoff : ∀ c c' (q : ℝ × ℝ), q ∈ (X.tails c).band → q.2 < 0 →
      (X.tails c).chart q ∉ x.diagram.plaque c' '' unitSquare)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (Y' : Diagram A B) (X' : Y'.Cutting), Y'.figure = D.figure ∧
      X.val hθ (x.diagram.plug θ) hA hB = X'.val hθ (Y'.plug θ) hA hB := by
  obtain ⟨X', hX't, hX'o⟩ := x.exists_cutting X fun c q hq hq2 => hoff c x.coupon q hq hq2
  obtain ⟨σ₁, σ₂, hσ, hold⟩ := x.exists_order_eq X.isFootOrder
  refine ⟨x.reparam.diagram, X', x.figure_reparam, ?_⟩
  have hA' := X'.isCut.isCentred hA
  -- the widths
  obtain ⟨δ₁, hδ₁, hP1⟩ := x.isMark_diagram.exists_joined_of_order hθ hW
    (fun b t hb ht => x.fst_ne_of_legs_coupon (hD x.r) hb ht) X hoff hσ x.legBot.idx
    x.legTop.idx hA hB
  obtain ⟨δ₂, hδ₂, hT⟩ := x.figure_cut_subset hD hW X.tails
  obtain ⟨δ₃, hδ₃, hP2⟩ := x.exists_bridged hx hD X.tails X.isClear hoff hB
  obtain ⟨δ₄, hδ₄, hG⟩ := X.isCut.exists_forall_isCut
  obtain ⟨δ₅, hδ₅, hE⟩ := X'.isCut.exists_forall_isCut
  have hs₀ : 0 < X.tails.legSpeed x.legBot := X.tails.legSpeed_pos _
  have hs₁ : 0 < X.tails.legSpeed x.legTop := X.tails.legSpeed_pos _
  set s₀ := X.tails.legSpeed x.legBot
  set s₁ := X.tails.legSpeed x.legTop
  have hδ₆ : (0 : ℝ) < 1 / (2 * (s₀ + s₁)) := by positivity
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > (0 : ℝ), δ < δ₁ ∧ δ < δ₂ ∧ δ < δ₃ ∧ δ < δ₄ ∧ δ < δ₅ ∧
      δ < 1 / (2 * (s₀ + s₁)) := by
    refine ⟨min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min δ₅ (1 / (2 * (s₀ + s₁)))) / 2,
      half_pos (lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)) (lt_min hδ₅ hδ₆)), ?_⟩
    have h := half_lt_self (lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)) (lt_min hδ₅ hδ₆))
    simp only [lt_min_iff] at h ⊢
    tauto
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hδ
  have hδs : δ * (2 * (s₀ + s₁)) < 1 := (lt_div_iff₀ (by positivity)).1 h6
  -- the cut diagrams with the width `δ`
  obtain ⟨G, hGs⟩ := (hG δ ⟨hδ0, h4⟩).1
  obtain ⟨E, hEs⟩ := (hE δ ⟨hδ0, h5⟩).1
  have hEcut : X'.tails.IsCut E := (hE δ ⟨hδ0, h5⟩).2 E hEs
  have hEpts := X'.isCut.pts_eq
  rw [hX't] at hEs hEpts
  -- the joined diagram and the bridged diagram
  obtain ⟨Y, hY0, hYval, -, hYfig⟩ := hP1 δ ⟨hδ0, h1⟩ G hGs hA'
    (x.mem_pts_bottom_iff X X' hX't) (x.colWord_bottom_map_old X X' hX'o hold)
  obtain ⟨F, hF0, hFclass, hFann, hFfar, hFbridge⟩ :=
    hP2 δ ⟨hδ0, h3⟩ hA' hEpts E hEcut.coupons_eq_zero hEs
  have hsub : Y.figure.1 ⊆ F.figure.1 := by
    intro z hz
    rcases hYfig z hz with ⟨hzG, hz0, hz1⟩ | ⟨η, hη, hzη⟩
    swap
    · have hη' : η ∈ Icc (2 * δ * s₀) (1 - 2 * δ * s₁) := hη
      exact hFbridge η ⟨by nlinarith [hη'.1, mul_pos hδ0 hs₀],
        by nlinarith [hη'.2, mul_pos hδ0 hs₁]⟩ hzη
    · rcases hT δ ⟨hδ0, h2⟩ G E X.isCut.pts_eq hEpts hGs hEs z hzG hz0 hz1 with
        ⟨hzE, hzarc⟩ | ⟨η, hη, hzη⟩
      · exact hFfar z hzE hzarc
      · refine hFbridge η ?_ hzη
        rcases hη with hη | hη
        · exact ⟨hη.1, by nlinarith [hη.2, mul_pos hδ0 hs₀, mul_pos hδ0 hs₁]⟩
        · exact ⟨by nlinarith [hη.1, mul_pos hδ0 hs₀, mul_pos hδ0 hs₁], hη.2⟩
  have hfig : Y.figure.1 = F.figure.1 := figure_fst_eq_of_subset hY0 hF0 hFann hsub
  refine x.val_eq_of_freeVal_eq hθ X X' hX'o hold hA hB Y hY0 hYval ?_
  calc Y.freeVal hθ hY0 hA' hB = F.freeVal hθ hF0 hA' hB :=
        freeVal_eq_of_figure_eq hθ hY0 hA' hB hfig hF0
    _ = E.freeVal hθ hEcut.coupons_eq_zero hA' hB := by rw [freeVal, freeVal, hFclass]
    _ = X'.diagram.freeVal hθ X'.isCut.coupons_eq_zero hA' hB :=
        hEcut.freeVal_eq hθ X'.isCut hA' hB

end Cut

/-- **Erasing a mark does not change the value.** A diagram without annular ribbons between
two centred boundaries has the value of every diagram without annular ribbons obtained from it
by erasing a mark. -/
theorem ErasesIn.val_eq {W Y : Diagram A B} (h : ErasesIn univ W Y) (hA : A.IsCentred)
    (hB : B.IsCentred) (hW : ∀ r, W.graph.annular r = false)
    (hY : ∀ r, Y.graph.annular r = false) : W.val hθ hA hB = Y.val hθ hA hB := by
  obtain ⟨c, x₀, x₁, hE, -⟩ := h
  obtain ⟨x, hx, hfig, -⟩ := hE.exists_cut fun r hr => absurd hr (by simp [hY r])
  have hxann : ∀ r, x.diagram.graph.annular r = false :=
    W.annular_eq_false_of_figure_subset x.diagram (by rw [hfig]) hW
  obtain ⟨M, hM0, hM1, hM⟩ := A.exists_forall_snd_lt
  obtain ⟨X, -, hoff⟩ := x.diagram.exists_cutting_off_squares hM
    (show M < (M + 1) / 2 by linarith) (by linarith) (by linarith)
  obtain ⟨Y', X', hfig', hXX'⟩ := x.exists_cutting_val_eq hθ hx hY hxann X hoff hA hB
  have hY'ann : ∀ r, Y'.graph.annular r = false :=
    Y.annular_eq_false_of_figure_subset Y' (by rw [hfig']) hY
  calc W.val hθ hA hB = x.diagram.val hθ hA hB := val_eq_of_figure_eq hθ hfig.symm hW hA hB
    _ = X.val hθ (x.diagram.plug θ) hA hB := val_eq_cutting_val hθ hxann hA hB X
    _ = X'.val hθ (Y'.plug θ) hA hB := hXX'
    _ = Y'.val hθ hA hB := (val_eq_cutting_val hθ hY'ann hA hB X').symm
    _ = Y.val hθ hA hB := val_eq_of_figure_eq hθ hfig' hY'ann hA hB

end Diagram

end RibbonGraphB

end
