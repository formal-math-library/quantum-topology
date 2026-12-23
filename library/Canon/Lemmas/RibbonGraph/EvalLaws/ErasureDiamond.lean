/-
Two marks of a ribbon diagram with disjoint squares can be erased in either order.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureChain
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFigure

/-!
# Erasing two marks in either order

After the erasure of a mark the diagram has the chord of the square of the mark, so the mark can
be put back; and a mark can be put on a chord of a diagram before or after another mark is
erased, as long as the two squares are disjoint.

* `RibbonGraphB.Diagram.IsErasure.hasChord`: the diagram without the mark has the chord of its
  square.
* `RibbonGraphB.Diagram.IsErasure.exists_cut`: the diagram with the mark has the figure of the
  diagram with a coupon inserted at a cut along that chord.
* `RibbonGraphB.Diagram.exists_erasesIn_of_disjoint`: if a diagram is obtained from two
  diagrams by the erasure of marks with disjoint squares, then both are obtained from one
  diagram with the two marks, each by the erasure of the mark of the other.
-/

open CategoryTheory MonoidalCategory Set
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

namespace IsErasure

variable {W Y : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}

/-- After the erasure of a mark, the diagram has the chord of the square of the mark, and the
mark is coloured by the identity of the colour of the ribbon of the chord, or of its dual if
the ribbon is directed downwards through the square. -/
theorem hasChord (h : W.IsErasure c x₀ x₁ Y) :
    ∃ (X : C) (up : Bool), Y.HasChord (W.plaque c) x₀ x₁ X up ∧
      Arrow.mk (W.colouring.coupon c) = Arrow.mk (𝟙 (if up then X else Xᘁ)) := by
  obtain ⟨X, up, harr, ⟨z₀, hz₀, hp₀⟩, ⟨z₁, hz₁, hp₁⟩, hfig⟩ := h.mark.exists_figure
  have hm₀ := h.mark.mem₀
  have hm₁ := h.mark.mem₁
  have hc0 : chord x₀ x₁ 0 = (x₀, 0) := by simp [chord]
  have hc1 : chord x₀ x₁ 1 = (x₁, 1) := by simp [chord]
  have hinj : InjOn (W.plaque c) unitSquare := fun q hq q' hq' e =>
    (W.plaque_injective c c q q' hq hq' e).2
  -- an element of the figure of `Y` at an end of the chord is an element of the figure of `W`
  have hend : ∀ z ∈ Y.figure.1, ∀ top : Bool,
      z.1 = W.plaque c (chord x₀ x₁ (level top)) → z ∈ W.figure.1 := by
    intro z hz top e
    rw [h.ribbons]
    refine ⟨hz, ?_⟩
    rintro ⟨u, hu, e'⟩
    have e'' : W.plaque c (chord x₀ x₁ u) = W.plaque c (chord x₀ x₁ (level top)) := e'.trans e
    have h2 : u = level top := congrArg Prod.snd
      (hinj (Cut.chord_mem_unitSquare hm₀ hm₁ ⟨hu.1.le, hu.2.le⟩)
        (Cut.chord_mem_unitSquare hm₀ hm₁ (level_mem_Icc top)) e'')
    cases top <;> simp only [level] at h2 <;> simp [h2] at hu
  refine ⟨X, up, ⟨W.plaque_contDiff c, W.plaque_upward c, W.plaque_immersion c, hinj,
    W.plaque_mem_openCube c, ?_, hm₀, hm₁, ?_, ?_, h.front, ?_⟩, harr⟩
  · intro q hq d q' hq' e
    exact Set.disjoint_left.1 h.disjoint_squares ⟨q, hq, rfl⟩ (mem_iUnion.2 ⟨d, q', hq', e.symm⟩)
  · intro z hz q hq e
    by_cases hc : z.1 ∈ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1
    · obtain ⟨u, hu, e'⟩ := hc
      exact ⟨u, ⟨hu.1.le, hu.2.le⟩,
        hinj (Cut.chord_mem_unitSquare hm₀ hm₁ ⟨hu.1.le, hu.2.le⟩) hq (e'.trans e)⟩
    · have hzW : z ∈ W.figure.1 := by
        rw [h.ribbons]
        exact ⟨hz, hc⟩
      obtain ⟨r, s, hs, a, -, b, -, c', rfl⟩ := hzW
      rcases h.mark.eq_of_strand_eq_plaque hs hq e with rfl | rfl
      · exact ⟨0, left_mem_Icc.2 zero_le_one, hc0⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, hc1⟩
  · intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | h0
    · exact ⟨z₀, h.figure_subset hz₀, by rw [hc0]; exact hp₀⟩
    rcases eq_or_lt_of_le hq.2 with rfl | h1
    · exact ⟨z₁, h.figure_subset hz₁, by rw [hc1]; exact hp₁⟩
    exact h.chord_mem q ⟨h0, h1⟩
  · intro z hz top e
    have hzW := hend z hz top e
    rw [chord_level] at e ⊢
    obtain ⟨h1, h2, -⟩ := hfig z hzW top e
    exact ⟨h1, h2⟩

/-- A diagram with a mark has the figure of the diagram with a coupon inserted at a cut of the
diagram without the mark: the square of the cut is the square of the mark and its arc is the
chord. Here no annulus of the diagram without the mark starts on the square. -/
theorem exists_cut (h : W.IsErasure c x₀ x₁ Y)
    (hseam : ∀ r, Y.graph.annular r = true → Y.strand r 0 ∉ W.plaque c '' unitSquare) :
    ∃ x : Y.Cut, x.IsChord ∧ x.diagram.figure = W.figure ∧ x.square = W.plaque c ∧
      x.xbot = x₀ ∧ x.xtop = x₁ := by
  obtain ⟨X, up, hch, harr⟩ := h.hasChord
  obtain ⟨x, hx1, hbot, htop, hchord, hobj⟩ := hch.exists_cut_of_seam hseam
  refine ⟨x, hchord, Prod.ext ?_ ?_, hx1, hbot, htop⟩
  · rw [x.figure_diagram_fst, hchord.arc_eq, hbot, htop, hx1]
    exact h.ribbons.symm
  · rw [x.figure_diagram_snd, hobj, hx1, ← harr, h.coupons]
    exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem ⟨c, rfl⟩)

end IsErasure

/-- **Two marks with disjoint squares can be erased in either order.** If the diagram `Y` is
the diagram `W` with a mark erased and also the diagram `Y'` with a mark erased, and the squares
of the two marks lie in disjoint sets, then there is a diagram `Z` with both marks: `W` is `Z`
with the second mark erased, and `Y'` is `Z` with the first mark erased. -/
theorem exists_erasesIn_of_disjoint {K K' : Set (ℝ × ℝ × ℝ)} (hK : Disjoint K K')
    {W Y Y' : Diagram A B} (h : ErasesIn K W Y) (h' : ErasesIn K' Y' Y) :
    ∃ Z : Diagram A B, ErasesIn K' Z W ∧ ErasesIn K Z Y' := by
  obtain ⟨c, x₀, x₁, her, hsq⟩ := h
  obtain ⟨c', x₀', x₁', her', hsq'⟩ := h'
  obtain ⟨X', up', hch', harr'⟩ := her'.hasChord
  have hoff : ∀ p ∈ W.plaque c '' unitSquare, p ∉ Y'.plaque c' '' unitSquare := fun p hp hp' =>
    Set.disjoint_left.1 hK (hsq hp) (hsq' hp')
  have hm₀ := her.mark.mem₀
  have hm₁ := her.mark.mem₁
  have hm₀' := her'.mark.mem₀
  have hm₁' := her'.mark.mem₁
  have hch_sub : (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1 ⊆ W.plaque c '' unitSquare := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, Cut.chord_mem_unitSquare hm₀ hm₁ ⟨hu.1.le, hu.2.le⟩, rfl⟩
  have hch_sub' : (fun q => Y'.plaque c' (chord x₀' x₁' q)) '' Ioo 0 1 ⊆
      Y'.plaque c' '' unitSquare := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, Cut.chord_mem_unitSquare hm₀' hm₁' ⟨hu.1.le, hu.2.le⟩, rfl⟩
  -- the chord of the second square in the diagram `W`
  have hchW : W.HasChord (Y'.plaque c') x₀' x₁' X' up' := by
    refine hch'.congr ?_ ?_
    · intro q hq e q' hq' heq
      by_cases hec : (unitSquare.domRestrict (W.plaque e), Arrow.mk (W.colouring.coupon e)) =
          (unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c))
      · have h1 : W.plaque e q' = W.plaque c q' := congrFun (congrArg Prod.fst hec) ⟨q', hq'⟩
        exact hoff _ ⟨q', hq', rfl⟩ ⟨q, hq, heq.trans h1⟩
      · have h1 : (unitSquare.domRestrict (W.plaque e), Arrow.mk (W.colouring.coupon e)) ∈
            Y.figure.2 := by
          rw [her.coupons]
          exact ⟨⟨e, rfl⟩, hec⟩
        obtain ⟨d, hd⟩ := h1
        have h2 : Y.plaque d q' = W.plaque e q' := congrFun (congrArg Prod.fst hd) ⟨q', hq'⟩
        exact hch'.ne_plaque q hq d q' hq' (heq.trans h2.symm)
    · intro z hz
      rw [her.ribbons]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hoff _ (hch_sub hc) hz⟩⟩
  obtain ⟨Z, d', herZ, hplZ, harrZ⟩ := hchW.exists_isErasure
  have hpl' : ∀ q ∈ unitSquare, Z.plaque d' q = Y'.plaque c' q := fun q hq =>
    congrFun hplZ ⟨q, hq⟩
  have himg' : Z.plaque d' '' unitSquare = Y'.plaque c' '' unitSquare := image_congr hpl'
  -- the first mark in the diagram `Z`
  obtain ⟨d, -, hpld, harrd⟩ := herZ.exists_plaque_eq c
  have hpl : ∀ q ∈ unitSquare, Z.plaque d q = W.plaque c q := fun q hq => congrFun hpld ⟨q, hq⟩
  have himg : Z.plaque d '' unitSquare = W.plaque c '' unitSquare := image_congr hpl
  have hchd : (fun q => Z.plaque d (chord x₀ x₁ q)) '' Ioo 0 1 =
      (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1 :=
    image_congr fun u hu => hpl _ (Cut.chord_mem_unitSquare hm₀ hm₁ ⟨hu.1.le, hu.2.le⟩)
  have hchd' : (fun q => Z.plaque d' (chord x₀' x₁' q)) '' Ioo 0 1 =
      (fun q => Y'.plaque c' (chord x₀' x₁' q)) '' Ioo 0 1 :=
    image_congr fun u hu => hpl' _ (Cut.chord_mem_unitSquare hm₀' hm₁' ⟨hu.1.le, hu.2.le⟩)
  have hZ1 : ∀ z, z ∈ Z.figure.1 ↔
      z ∈ W.figure.1 ∧ z.1 ∉ (fun q => Y'.plaque c' (chord x₀' x₁' q)) '' Ioo 0 1 := by
    intro z
    rw [← hchd']
    exact Set.ext_iff.1 herZ.ribbons z
  have hW1 : ∀ z, z ∈ W.figure.1 ↔
      z ∈ Y.figure.1 ∧ z.1 ∉ (fun q => W.plaque c (chord x₀ x₁ q)) '' Ioo 0 1 :=
    fun z => Set.ext_iff.1 her.ribbons z
  have hY1 : ∀ z, z ∈ Y'.figure.1 ↔
      z ∈ Y.figure.1 ∧ z.1 ∉ (fun q => Y'.plaque c' (chord x₀' x₁' q)) '' Ioo 0 1 :=
    fun z => Set.ext_iff.1 her'.ribbons z
  refine ⟨Z, ⟨d', x₀', x₁', herZ, himg' ▸ hsq'⟩, d, x₀, x₁, ⟨?_, ?_, ?_, ?_, ?_⟩, himg ▸ hsq⟩
  · -- the first mark is a mark of `Z`
    refine her.mark.congr hpld harrd fun z hz => ?_
    rw [hZ1]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hoff _ hz (hch_sub' hc)⟩⟩
  · -- the coupons
    set a : (unitSquare → ℝ × ℝ × ℝ) × Arrow C :=
      (unitSquare.domRestrict (W.plaque c), Arrow.mk (W.colouring.coupon c)) with ha
    set b : (unitSquare → ℝ × ℝ × ℝ) × Arrow C :=
      (unitSquare.domRestrict (Y'.plaque c'), Arrow.mk (Y'.colouring.coupon c')) with hb
    have hda : (unitSquare.domRestrict (Z.plaque d), Arrow.mk (Z.colouring.coupon d)) = a :=
      Prod.ext hpld harrd
    have hdb : (unitSquare.domRestrict (Z.plaque d'), Arrow.mk (Z.colouring.coupon d')) = b :=
      Prod.ext hplZ (harrZ.trans harr'.symm)
    have hab : a ≠ b := by
      intro e
      have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
      have h1 : W.plaque c (0, 0) = Y'.plaque c' (0, 0) :=
        congrFun (congrArg Prod.fst e) ⟨(0, 0), h0⟩
      exact hoff _ ⟨_, h0, rfl⟩ ⟨_, h0, h1.symm⟩
    have hbY' : b ∈ Y'.figure.2 := ⟨c', rfl⟩
    have hbZ : b ∈ Z.figure.2 := ⟨d', hdb⟩
    have hY2 : Y.figure.2 = W.figure.2 \ {a} := her.coupons
    have hY2' : Y.figure.2 = Y'.figure.2 \ {b} := her'.coupons
    have hW2 : W.figure.2 = Z.figure.2 \ {b} := by
      rw [← hdb]
      exact herZ.coupons
    rw [hda]
    ext w
    constructor
    · intro hw
      by_cases hwb : w = b
      · subst hwb
        exact ⟨hbZ, fun e => hab e.symm⟩
      · have h1 : w ∈ Y.figure.2 := by
          rw [hY2']
          exact ⟨hw, hwb⟩
        rw [hY2] at h1
        have h2 := h1.1
        rw [hW2] at h2
        exact ⟨h2.1, h1.2⟩
    · rintro ⟨hw, hwa⟩
      by_cases hwb : w = b
      · subst hwb
        exact hbY'
      · have h1 : w ∈ W.figure.2 := by
          rw [hW2]
          exact ⟨hw, hwb⟩
        have h2 : w ∈ Y.figure.2 := by
          rw [hY2]
          exact ⟨h1, hwa⟩
        rw [hY2'] at h2
        exact h2.1
  · -- the ribbons
    rw [hchd]
    ext z
    rw [hZ1, hW1]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(hY1 z).2 ⟨h1, h3⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨((hY1 z).1 h1).1, h2⟩, ((hY1 z).1 h1).2⟩
  · -- the chord
    intro q hq
    obtain ⟨z, hz, e⟩ := her.chord_mem q hq
    have hqm := Cut.chord_mem_unitSquare hm₀ hm₁ ⟨hq.1.le, hq.2.le⟩
    refine ⟨z, (hY1 z).2 ⟨hz, fun hc => hoff z.1 ?_ (hch_sub' hc)⟩, e.trans (hpl _ hqm).symm⟩
    rw [e]
    exact ⟨_, hqm, rfl⟩
  · -- the framing
    intro z hz q hq e
    have hqm := Cut.chord_mem_unitSquare hm₀ hm₁ hq
    have h1 : fderiv ℝ (Z.plaque d) (chord x₀ x₁ q) = fderiv ℝ (W.plaque c) (chord x₀ x₁ q) := by
      have h2 := fderiv_eq_comp_of_eqOn_unitSquare (f := id) hqm
        ((W.plaque_contDiff c).differentiable (by simp)).differentiableAt
        ((Z.plaque_contDiff d).differentiable (by simp)).differentiableAt differentiableAt_id hpl
      rw [h2, fderiv_id]
      exact ContinuousLinearMap.id_comp _
    rw [h1]
    exact her.front z ((hY1 z).1 hz).1 q hq (e.trans (hpl _ hqm))

end Diagram

end RibbonGraphB

end
