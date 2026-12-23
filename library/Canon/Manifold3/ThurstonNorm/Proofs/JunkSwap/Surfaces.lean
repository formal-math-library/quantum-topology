/-
The sheet, the part of the double sum and the swapped sheet are made of pieces and arcs.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Arcs
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.SwapMap

/-!
# The three surfaces of the swap

Each open and closed part of the sheet, of a part `T` of the double sum and of the swapped sheet
has twice the Euler characteristic that is the sum of the weights of its pieces.  The swapped
sheet has the pieces of the sheet outside `T` and the pieces of the first one inside.

## Main results

* `Manifold3.JunkSwap.exists_weights_level`, `Manifold3.JunkSwap.IsPart.exists_weights_part`
* `Manifold3.JunkSwap.IsPart.exists_weights_swap`
* `Manifold3.JunkSwap.IsPart.sidePiece_symm_swap`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet)

namespace Manifold3.JunkSwap

open Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ} {D : CrossingFlows f g r} {T : Set N}

/-- The arcs of the double sum on the square are closed. -/
theorem isClosed_sumCurve (j : Bool) : IsClosed (sumCurve w j) :=
  isClosed_eq ((contDiff_riseWindow.continuous.comp continuous_fst).add
    (contDiff_riseWindow.continuous.comp continuous_snd)) continuous_const

/-- The level curves of the swap on the square are closed. -/
theorem isClosed_swapCurve (i j : Bool) : IsClosed (swapCurve w i j) := by
  cases i <;> cases j
  exacts [isClosed_eq continuous_snd continuous_const,
    isClosed_eq ((contDiff_riseWindow.continuous.comp continuous_snd).sub
      (contDiff_riseWindow.continuous.comp continuous_fst)) continuous_const,
    isClosed_eq ((contDiff_riseWindow.continuous.comp continuous_fst).sub
      (contDiff_riseWindow.continuous.comp continuous_snd)) continuous_const,
    isClosed_eq continuous_fst continuous_const]

/-- Every level curve of the swap meets each disc larger than the window. -/
theorem swapCurve_inter_ball_nonempty (hw : 0 < w) {R : ℝ} (hR : w < R) (i j : Bool) :
    (swapCurve w i j ∩ ball (0 : ℝ × ℝ) R).Nonempty := by
  have hmem : ∀ t : ℝ, |t| ≤ w → ((t, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) R := fun t ht => by
    rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, norm_zero,
      max_eq_left (abs_nonneg _)]
    linarith
  have h0 := hmem 0 (by rw [abs_zero]; exact hw.le)
  cases i <;> cases j
  · exact ⟨(0, 0), rfl, h0⟩
  · refine ⟨(-w, 0), ?_, hmem _ (by rw [abs_neg, abs_of_pos hw])⟩
    show riseWindow w 0 - riseWindow w (-w) = 1 / 2
    rw [riseWindow_zero, riseWindow_of_le hw le_rfl, sub_zero]
  · refine ⟨(w, 0), ?_, hmem _ (abs_of_pos hw).le⟩
    show riseWindow w w - riseWindow w 0 = 1 / 2
    rw [riseWindow_zero, riseWindow_of_ge hw le_rfl]
    norm_num
  · exact ⟨(0, 0), rfl, h0⟩

/-- Every arc of the double sum meets each disc larger than the window. -/
theorem sumCurve_inter_ball_nonempty (hw : 0 < w) {R : ℝ} (hR : w < R) (j : Bool) :
    (sumCurve w j ∩ ball (0 : ℝ × ℝ) R).Nonempty := by
  refine ⟨(if j then w else -w, 0), ?_, ?_⟩
  · show riseWindow w _ + riseWindow w 0 = _
    cases j
    · rw [riseWindow_zero, if_neg Bool.false_ne_true, riseWindow_of_le hw le_rfl]
      simp
    · rw [riseWindow_zero, if_pos rfl, riseWindow_of_ge hw le_rfl]
      norm_num
  · rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, norm_zero]
    cases j <;> simp [abs_of_pos hw, hR, hw.trans hR]

/-- Pushing a point of the first sheet by the shift does not change its projection. -/
theorem side_shiftMap (hδ : |δ| < r) {y : N} (hy : f y = 1) :
    D.symm.side (shiftMap D δ y) = D.symm.side y := by
  have e : phase f (shiftMap D δ y) = δ := (phase_shiftMap D hδ hy).1
  have e0 : phase f y = 0 := Circle.phase_eq_zero_iff.2 hy
  show D.right.flow (Circle.CrossingFlows.outward r (phase g (D.left.flow
      (-phase f (shiftMap D δ y)) (shiftMap D δ y))))
      (D.left.flow (-phase f (shiftMap D δ y)) (shiftMap D δ y)) = _
  rw [e, show D.left.flow (-δ) (shiftMap D δ y) = y from (shiftMap D δ).symm_apply_apply y]
  show _ = D.right.flow (Circle.CrossingFlows.outward r (phase g (D.left.flow (-phase f y) y)))
    (D.left.flow (-phase f y) y)
  rw [e0, neg_zero, D.left.flow_zero]

/-- The projection off the crossing is on the far part of the sheet. -/
theorem side_far (D : CrossingFlows f g r) {x : N} (hg : g x = 1) (hne : phase f x ≠ 0) :
    g (D.side x) = 1 ∧ r / 2 ≤ |phase f (D.side x)| ∧ D.side (D.side x) = D.side x := by
  obtain ⟨h1, h2, -⟩ := D.phase_side
    (by rw [Circle.phase_eq_zero_iff.2 hg, abs_zero]; exact D.pos) hne
  exact ⟨h1, h2, D.side_of_level h1 h2⟩

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
/-- Off the window about the shift the phase is nonzero. -/
theorem phase_ne_zero_of_off (hδ : |δ| < w) {x : N} (hu : w < |phase f x - δ|) :
    phase f x ≠ 0 := fun h0 => by
  rw [h0, zero_sub, abs_neg] at hu
  linarith

/-- The side label is true exactly when the projected piece runs in the part. -/
theorem sideLabel_eq_true_iff {x : N} : sideLabel D T x = true ↔ D.side x ∈ T := by
  simp [sideLabel]

/-- The side label is false exactly when the projected piece does not run in the part. -/
theorem sideLabel_eq_false_iff {x : N} : sideLabel D T x = false ↔ D.side x ∉ T := by
  simp [sideLabel]

namespace IsPart

variable (h : IsPart D T w δ)

include h

/-- The numbers of a part are small. -/
theorem isSmall : IsSmall r w δ :=
  ⟨h.pos, h.lt_quarter, by linarith [h.abs_shift, h.pos]⟩

/-- The shift of a part is smaller than the radius of the flows. -/
theorem abs_shift_lt : |δ| < r := by linarith [h.abs_shift, h.lt, h.pos, D.pos]

/-- Off the square the swapped sheet is on the second sheet where the label is off. -/
theorem swapMap_eq_one_iff_level {x : N} (hg : g x = 1) (hu : w < |phase f x - δ|) :
    swapMap D T w δ x = 1 ↔ sideLabel D T x = false := by
  have hv : phase g x = 0 := Circle.phase_eq_zero_iff.2 hg
  have hd := h.abs_shift
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd.le
  by_cases hb : x ∈ shiftBox f g r δ
  · have hne := phase_ne_zero_of_off h.isSmall.shift hu
    rw [swapMap, pick, if_pos hb]
    show Circle.exp _ = 1 ↔ _
    rw [exp_swapExponent_of_fst_off h.pos _ _ hu.le,
      sideLabel_eq_arcLabel h.isClopen h.pos h.lt_quarter (h.shiftBox_subset hb) hne]
    have hsgn : phase f x - δ < 0 ↔ ¬ 0 < phase f x := by
      have := h.pos
      rcases lt_abs.1 hu with h1 | h1
      · exact iff_of_false (by linarith) (not_not.2 (by linarith))
      · exact iff_of_true (by linarith) (by linarith)
    have h1 : Circle.exp (2 * π * (smoothTransition (riseWindow w (phase g x)) - 1 / 2)) = 1 :=
      (exp_swapExponent_eq_one_iff h.pos false false ((0 : ℝ), phase g x)).2 hv
    simp only [hsgn]
    by_cases hp : 0 < phase f x <;> simp only [hp, not_true, not_false_eq_true, if_false, if_true,
      decide_true, decide_false] <;>
      (split_ifs with hl <;> simp_all [Circle.exp_pi_ne_one])
  · refine (h.swapMap_eq_one_iff_fst ?_).trans ⟨fun h' => h'.2, fun h' => ⟨hg, h'⟩⟩
    by_contra hle
    refine hb ⟨?_, by rw [hv, abs_zero]; linarith [D.pos]⟩
    linarith [abs_sub (phase f x) δ, h.lt, h.pos, not_lt.1 hle]

/-- Off the square the swapped sheet is on the shifted first sheet where the label is on. -/
theorem swapMap_eq_one_iff_shifted {x : N} (hu : phase f x = δ) (hv : w < |phase g x|) :
    swapMap D T w δ x = 1 ↔ sideLabel D.symm T x = true := by
  by_cases hb : x ∈ shiftBox f g r δ
  · have hne : phase g x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hv; linarith [h.pos]
    rw [swapMap, pick, if_pos hb]
    show Circle.exp _ = 1 ↔ _
    rw [exp_swapExponent_of_snd_off h.pos _ _ hv.le,
      sideLabel_symm_eq_arcLabel h.isClopen h.pos h.lt_quarter (h.shiftBox_subset hb) hne]
    have h1 : Circle.exp (2 * π *
        (-1 / 2 - smoothTransition (riseWindow w (phase f x - δ)))) = 1 :=
      (exp_swapExponent_eq_one_iff h.pos true true (phase f x - δ, (0 : ℝ))).2
        (show phase f x - δ = 0 by rw [hu, sub_self])
    rcases lt_or_gt_of_ne hne with hp | hp
    · simp only [hp, if_true, decide_eq_false (not_lt.2 hp.le)]
      split_ifs with hl <;> simp_all [Circle.exp_pi_ne_one]
    · simp only [hp.not_gt, if_false, decide_eq_true hp]
      split_ifs with hl <;> simp_all [Circle.exp_pi_ne_one]
  · refine (h.swapMap_eq_one_iff_snd ?_).trans ⟨fun h' => h'.2, fun h' => ⟨hu, h'⟩⟩
    by_contra hle
    refine hb ⟨?_, by linarith [h.lt, h.pos, D.pos]⟩
    rw [hu, sub_self, abs_zero]
    linarith [D.pos]

/-- Off the square the swapped sheet is on one of the two sheets. -/
theorem swapMap_subset {x : N} (hx : swapMap D T w δ x = 1) (hh : x ∈ hole f g δ w) :
    g x = 1 ∨ phase f x = δ := by
  rcases h.swapMap_eq_one_cases hx with hb | ⟨-, -, hg, -⟩ | ⟨-, -, hu, -⟩
  · have hb' := (h.swapMap_eq_one_iff_box hb).1 hx
    rw [← exp_swapExponent_eq_one_iff h.pos] at hb'
    rcases not_and_or.1 hh with h1 | h1
    · left
      rw [exp_swapExponent_of_fst_off h.pos _ _ (not_le.1 h1).le] at hb'
      generalize (if (phase f x - δ, phase g x).1 < 0 then arcLabel D T false (D.foot x)
        else arcLabel D T true (D.foot x)) = l at hb'
      cases l
      · exact Circle.phase_eq_zero_iff.1
          ((exp_swapExponent_eq_one_iff h.pos false false ((0 : ℝ), phase g x)).1 hb')
      · exact absurd hb' Circle.exp_pi_ne_one
    · right
      rw [exp_swapExponent_of_snd_off h.pos _ _ (not_le.1 h1).le] at hb'
      generalize (if (phase f x - δ, phase g x).2 < 0 then arcLabel D T false (D.foot x)
        else arcLabel D T true (D.foot x)) = l at hb'
      cases l
      · exact absurd hb' Circle.exp_pi_ne_one
      · exact sub_eq_zero.1
          ((exp_swapExponent_eq_one_iff h.pos true true (phase f x - δ, (0 : ℝ))).1 hb')
  · exact Or.inl hg
  · exact Or.inr hu

/-- Away from the second sheet a part is open and closed in the first sheet. -/
theorem isClopen_far :
    IsClopen (Subtype.val ⁻¹' T : Set {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|}) := by
  have hsub : {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|} ⊆ doubleSum w f g := fun x hx =>
    (mem_doubleSum_iff_of_fst_off h.pos h.lt_half
      (by linarith [hx.2, h.lt, h.pos, D.pos])).2 hx.1
  exact h.isClopen.preimage (continuous_inclusion hsub)

/-- Away from the first sheet a part is open and closed in the second sheet. -/
theorem isClopen_far_symm :
    IsClopen (Subtype.val ⁻¹' T : Set {x : N | f x = 1 ∧ r / 2 ≤ |phase g x|}) := by
  have hsub : {x : N | f x = 1 ∧ r / 2 ≤ |phase g x|} ⊆ doubleSum w g f := fun x hx =>
    (mem_doubleSum_iff_of_fst_off h.pos h.lt_half
      (by linarith [hx.2, h.lt, h.pos, D.pos])).2 hx.1
  exact h.isClopen_symm.preimage (continuous_inclusion hsub)

/-- A part is sheeted without shift. -/
theorem isSheeted_part : IsSheeted D 0 w T := by
  refine ⟨fun x hx hh => ?_, ⟨fun x hg hu => ?_, h.isClopen_far⟩, ?_⟩
  · simp only [hole, mem_ofPred_eq, sub_zero, not_and_or, not_le] at hh
    rcases hh with h1 | h1
    · exact Or.inl ((mem_doubleSum_iff_of_fst_off h.pos h.lt_half h1.le).1 (h.subset hx))
    · exact Or.inr (Circle.phase_eq_zero_iff.2
        ((mem_doubleSum_iff_of_snd_off h.pos h.lt_half h1.le).1 (h.subset hx)))
  · rw [sub_zero] at hu
    exact (mem_iff_sideLabel h.isClopen h.pos h.lt_quarter hg hu).trans sideLabel_eq_true_iff
  · rw [show shiftMap D 0 ⁻¹' T = T from Set.ext fun x => by
      rw [mem_preimage, shiftMap_zero]]
    refine ⟨fun y hy hv => ?_, h.isClopen_far_symm⟩
    rw [sub_zero] at hv
    exact (mem_iff_sideLabel (D := D.symm) h.isClopen_symm h.pos h.lt_quarter hy hv).trans
      sideLabel_eq_true_iff

/-- The swapped sheet is sheeted with the shift. -/
theorem isSheeted_swap : IsSheeted D δ w {x | swapMap D T w δ x = 1} := by
  have hdr := h.abs_shift_lt
  have hfar : ∀ {u : ℝ}, r / 2 ≤ |u| → w < |u - δ| ∧ w < |u| := fun {u} hu =>
    ⟨by linarith [abs_sub_abs_le_abs_sub u δ, h.abs_shift, h.lt, h.pos],
      by linarith [h.lt, h.pos]⟩
  have hshift : ∀ {y : N}, f y = 1 → w < |phase g y| →
      (shiftMap D δ y ∈ {x | swapMap D T w δ x = 1} ↔ D.symm.side y ∈ T) := fun {y} hy hv => by
    have hv' : w < |phase g (shiftMap D δ y)| := by
      obtain ⟨-, e2, e3⟩ := phase_shiftMap D hdr hy
      rcases lt_or_ge |phase g y| r with h' | h'
      · rwa [e3 h']
      · linarith [not_lt.1 fun hh => h'.not_gt (e2.1 hh), h.lt, h.pos]
    refine (h.swapMap_eq_one_iff_shifted (phase_shiftMap D hdr hy).1 hv').trans ?_
    rw [sideLabel_eq_true_iff, side_shiftMap hdr hy]
  refine ⟨fun x hx hh => h.swapMap_subset hx hh, ⟨fun x hg hu => ?_, ?_⟩, fun y hy hv => ?_, ?_⟩
  · obtain ⟨hg', hu', hss⟩ := side_far D hg (phase_ne_zero_of_off h.isSmall.shift hu)
    show swapMap D T w δ x = 1 ↔ swapMap D T w δ (D.side x) = 1
    rw [h.swapMap_eq_one_iff_level hg hu, h.swapMap_eq_one_iff_level hg' (hfar hu').1,
      sideLabel_eq_false_iff, sideLabel_eq_false_iff, hss]
  · rw [show (Subtype.val ⁻¹' {x | swapMap D T w δ x = 1} :
        Set {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|}) = (Subtype.val ⁻¹' T)ᶜ from
      Set.ext fun x => by
        refine (h.swapMap_eq_one_iff_level x.2.1 (hfar x.2.2).1).trans ?_
        rw [sideLabel_eq_false_iff, D.side_of_level x.2.1 x.2.2]
        rfl]
    exact h.isClopen_far.compl
  · rw [sub_zero] at hv
    obtain ⟨hy', hv', hss⟩ := side_far D.symm hy fun h0 => by
      rw [h0, abs_zero] at hv
      linarith [h.pos]
    refine (hshift hy hv).trans (Iff.trans ?_ (hshift hy' (hfar hv').2).symm)
    rw [hss]
  · rw [show (Subtype.val ⁻¹' (shiftMap D δ ⁻¹' {x | swapMap D T w δ x = 1}) :
        Set {x : N | f x = 1 ∧ r / 2 ≤ |phase g x|}) = Subtype.val ⁻¹' T from
      Set.ext fun x => by
        refine (hshift x.2.1 (hfar x.2.2).2).trans ?_
        rw [D.symm.side_of_level x.2.1 x.2.2]
        rfl]
    exact h.isClopen_far_symm

/-- The pieces of the first sheet in the swapped sheet are those in the part. -/
theorem sidePiece_symm_swap :
    sidePiece D.symm (shiftMap D δ ⁻¹' {x | swapMap D T w δ x = 1}) = sidePiece D.symm T := by
  ext y
  refine and_congr_right fun hy => ?_
  obtain ⟨hy', hv', hss⟩ := side_far D.symm hy.1 fun h0 => hy.2 (Circle.phase_eq_zero_iff.1 h0)
  have hdr := h.abs_shift_lt
  refine (h.swapMap_eq_one_iff_shifted (phase_shiftMap D hdr hy').1 ?_).trans ?_
  · obtain ⟨-, e2, e3⟩ := phase_shiftMap D hdr hy'
    rcases lt_or_ge |phase g (D.symm.side y)| r with h' | h'
    · rw [e3 h']; linarith [h.lt, h.pos]
    · linarith [not_lt.1 fun hh => h'.not_gt (e2.1 hh), h.lt, h.pos]
  · rw [sideLabel_eq_true_iff, side_shiftMap hdr hy', hss]

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
  (hfg : Circle.IsTransversePair f g) (o : Manifold.Orientation (𝓡∂ 3) N)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- The crossing points at which an arc runs in the part form a part of the crossing set. -/
theorem isCrossingPart_arcLabel (k : Bool) :
    IsCrossingPart f g {c | c ∈ crossingSet f g ∧ arcLabel D T k c = true} := by
  refine ⟨fun c hc => hc.1, ?_⟩
  have hloc : IsLocallyConstant fun c : crossingSet f g => arcLabel D T k c := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun c => ?_
    have hev := eventually_arcLabel (D := D) h.isClopen h.pos h.lt_quarter k c.2
    rw [nhdsWithin_eq_map_subtype_coe c.2, eventually_map] at hev
    exact hev
  rw [show (Subtype.val ⁻¹' {c | c ∈ crossingSet f g ∧ arcLabel D T k c = true} :
      Set (crossingSet f g)) = {c : crossingSet f g | arcLabel D T k (c : N) = true} from
    Set.ext fun c => ⟨fun hc => hc.2, fun hc => ⟨c.2, hc⟩⟩]
  exact hloc.isClopen_fiber true

include hfg o in
/-- A part of the part of the double sum. -/
theorem exists_weights_part {P : Set N} (hP : P ⊆ T)
    (hcl : IsClopen (Subtype.val ⁻¹' P : Set T)) :
    ∃ p mX mY, HasEulerChar P p ∧ HasPieceWeight D (sidePiece D P) mX ∧
      HasPieceWeight D.symm (sidePiece D.symm P) mY ∧ 2 * p = mX + mY := by
  have hs : IsSmall r w 0 := h.isSmall.zero
  obtain ⟨c, hc1, hc2⟩ := exists_hasEulerChar_arcs (w := w) D hfg (δ := 0)
    (by rw [abs_zero]; linarith [D.pos]) hP hcl
    (fun k => {c | c ∈ crossingSet f g ∧ arcLabel D T k c = true}) (sumCurve w)
    h.isCrossingPart_arcLabel
    (fun k => isArc_sumCurve h.pos (by linarith [h.lt, h.pos]) k) isClosed_sumCurve
    (sumCurve_inter_ball_nonempty h.pos (by linarith [h.lt, h.pos]))
    (fun k l hkl => disjoint_left.2 fun x hx hx' => by
      have e1 : riseWindow w (phase f x - 0) + riseWindow w (phase g x) = _ := hx.2.2
      have e2 : riseWindow w (phase f x - 0) + riseWindow w (phase g x) = _ := hx'.2.2
      rw [e1] at e2
      cases k <;> cases l <;> first | exact hkl rfl | norm_num at e2) (by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hx, hxB⟩
      have hb := mem_crossingBox_of_shiftBox D (δ := 0) (by rw [abs_zero]; linarith [D.pos]) hxB
      obtain ⟨k, hk⟩ := (mem_doubleSum_iff h.pos (D.abs_lt_half hb.1)
        (D.abs_lt_half hb.2)).1 (h.subset hx)
      exact ⟨k, hxB, ⟨D.foot_mem hb,
        (mem_iff_arcLabel h.isClopen h.pos h.lt_quarter hb hk).1 hx⟩,
        by rw [sub_zero]; exact hk⟩
    · rintro ⟨k, hxB, ⟨-, hl⟩, hk⟩
      rw [sub_zero] at hk
      exact ⟨(mem_iff_arcLabel h.isClopen h.pos h.lt_quarter
        (mem_crossingBox_of_shiftBox D (δ := 0) (by rw [abs_zero]; linarith [D.pos]) hxB) hk).2 hl,
        hxB⟩)
  obtain ⟨p, mX, mY, h1, h2, h3, h4⟩ :=
    (h.isSheeted_part.of_isClopen hs hP hcl).two_mul_euler hfg o hs hc1 hc2
  rw [show shiftMap D 0 ⁻¹' P = P from Set.ext fun x => by rw [mem_preimage, shiftMap_zero]] at h3
  exact ⟨p, mX, mY, h1, h2, h3, h4⟩

include hfg o in
/-- A part of the swapped sheet. -/
theorem exists_weights_swap {P : Set N} (hP : P ⊆ {x | swapMap D T w δ x = 1})
    (hcl : IsClopen (Subtype.val ⁻¹' P : Set {x | swapMap D T w δ x = 1})) :
    ∃ p mX mY, HasEulerChar P p ∧ HasPieceWeight D (sidePiece D P) mX ∧
      HasPieceWeight D.symm (sidePiece D.symm (shiftMap D δ ⁻¹' P)) mY ∧ 2 * p = mX + mY := by
  have hs := h.isSmall
  have hδ : |δ| ≤ r / 2 := by linarith [h.abs_shift, h.lt, h.pos]
  let K : Bool × Bool → Set N := fun k => {c | c ∈ crossingSet f g ∧
    arcLabel D T false c = k.1 ∧ arcLabel D T true c = k.2}
  have hK : ∀ k, IsCrossingPart f g (K k) := fun k => by
    refine ⟨fun c hc => hc.1, ?_⟩
    have h1 := (h.isCrossingPart_arcLabel false).isClopen
    have h2 := (h.isCrossingPart_arcLabel true).isClopen
    have e : (Subtype.val ⁻¹' K k : Set (crossingSet f g)) =
        (if k.1 then id else compl) (Subtype.val ⁻¹'
          {c | c ∈ crossingSet f g ∧ arcLabel D T false c = true}) ∩
        (if k.2 then id else compl) (Subtype.val ⁻¹'
          {c | c ∈ crossingSet f g ∧ arcLabel D T true c = true}) := by
      obtain ⟨i, j⟩ := k
      ext c
      cases i <;> cases j <;> simp [K]
    rw [e]
    refine IsClopen.inter ?_ ?_ <;> split_ifs <;>
      first | exact h1 | exact h1.compl | exact h2 | exact h2.compl
  obtain ⟨c, hc1, hc2⟩ := exists_hasEulerChar_arcs (w := w) D hfg hδ hP hcl K
    (fun k => swapCurve w k.1 k.2) hK
    (fun k => isArc_swapCurve h.pos (by linarith [h.lt, h.pos]) k.1 k.2)
    (fun k => isClosed_swapCurve k.1 k.2)
    (fun k => swapCurve_inter_ball_nonempty h.pos (by linarith [h.lt, h.pos]) k.1 k.2)
    (fun k l hkl => disjoint_left.2 fun x hx hx' =>
      hkl (Prod.ext (hx.2.1.2.1.symm.trans hx'.2.1.2.1) (hx.2.1.2.2.symm.trans hx'.2.1.2.2))) (by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨(_, _), hxB, ⟨D.foot_mem (h.shiftBox_subset hxB), rfl, rfl⟩,
        (h.swapMap_eq_one_iff_box hxB).1 hx⟩
    · rintro ⟨k, hxB, ⟨-, hi, hj⟩, hk⟩
      refine ⟨(h.swapMap_eq_one_iff_box hxB).2 ?_, hxB⟩
      rw [hi, hj]
      exact hk)
  exact (h.isSheeted_swap.of_isClopen hs hP hcl).two_mul_euler hfg o hs hc1 hc2

end IsPart

/-- A part of the sheet. -/
theorem exists_weights_level [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
    (D : CrossingFlows f g r) (hfg : Circle.IsTransversePair f g)
    (o : Manifold.Orientation (𝓡∂ 3) N) {P : Set N} (hP : P ⊆ g ⁻¹' {1})
    (hcl : IsClopen (Subtype.val ⁻¹' P : Set (g ⁻¹' {1}))) :
    ∃ p mX, HasEulerChar P p ∧ HasPieceWeight D (sidePiece D P) mX ∧ 2 * p = mX := by
  have hr := D.pos
  have hs : IsSmall r (r / 8) 0 := ⟨by linarith, by linarith, by rw [abs_zero]; linarith⟩
  have hnot : ∀ {x : N}, r / 8 < |phase g x| → x ∉ g ⁻¹' {1} := fun {x} hx hg => by
    rw [Circle.phase_eq_zero_iff.2 (show g x = 1 from hg), abs_zero] at hx
    linarith
  have hpre : shiftMap D 0 ⁻¹' (g ⁻¹' {1}) = g ⁻¹' {1} :=
    Set.ext fun x => by rw [mem_preimage, shiftMap_zero]
  have hZ : IsSheeted D 0 (r / 8) (g ⁻¹' {1}) := by
    refine ⟨fun x hx _ => Or.inl hx, ⟨fun x hg hu => ?_, ?_⟩, ?_⟩
    · rw [sub_zero] at hu
      exact iff_of_true hg (D.phase_side
        (by rw [Circle.phase_eq_zero_iff.2 hg, abs_zero]; exact hr)
        fun h0 => by rw [h0, abs_zero] at hu; linarith).1
    · rw [show (Subtype.val ⁻¹' (g ⁻¹' {1}) : Set {x : N | g x = 1 ∧ r / 2 ≤ |phase f x|}) =
        univ from eq_univ_of_forall fun x => x.2.1]
      exact isClopen_univ
    · rw [hpre]
      refine ⟨fun y hy hv => ?_, ?_⟩
      · rw [sub_zero] at hv
        obtain ⟨-, hv', -⟩ := side_far D.symm hy fun h0 => by rw [h0, abs_zero] at hv; linarith
        exact iff_of_false (hnot hv) (hnot (by linarith))
      · rw [show (Subtype.val ⁻¹' (g ⁻¹' {1}) : Set {x : N | f x = 1 ∧ r / 2 ≤ |phase g x|}) =
          ∅ from eq_empty_of_forall_notMem fun x hx => hnot (by linarith [x.2.2]) hx]
        exact isClopen_empty
  obtain ⟨c, hc1, hc2⟩ := exists_hasEulerChar_arcs (w := r / 8) D hfg (δ := 0)
    (by rw [abs_zero]; linarith) hP hcl (fun _ : Unit => crossingSet f g)
    (fun _ => {q | q.2 = 0}) (fun _ => isCrossingPart_crossingSet f g)
    (fun _ => isArc_axis (by linarith) (by linarith))
    (fun _ => isClosed_eq continuous_snd continuous_const)
    (fun _ => ⟨0, rfl, mem_ball_self (by linarith)⟩) (fun k l hkl => absurd rfl hkl) (by
    ext x
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hg, hB⟩
      exact ⟨(), hB, D.foot_mem
        (mem_crossingBox_of_shiftBox D (δ := 0) (by rw [abs_zero]; linarith) hB),
        Circle.phase_eq_zero_iff.2 hg⟩
    · rintro ⟨-, hB, -, hv⟩
      exact ⟨Circle.phase_eq_zero_iff.1 hv, hB⟩)
  obtain ⟨p, mX, mY, h1, h2, h3, h4⟩ :=
    (hZ.of_isClopen hs hP hcl).two_mul_euler hfg o hs hc1 hc2
  refine ⟨p, mX, h1, h2, ?_⟩
  have hempty : sidePiece D.symm (shiftMap D 0 ⁻¹' P) = ∅ :=
    eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨-, hv', -⟩ := side_far D.symm hy.1.1 fun h0 =>
        hy.1.2 (Circle.phase_eq_zero_iff.1 h0)
      exact hnot (by linarith) (hpre.subset (preimage_mono hP hy.2))
  rw [hempty] at h3
  obtain ⟨q, a, b, hq, ha, hb, rfl⟩ := h3
  have he : ∀ s, IsEmpty ↥(endSet D.symm (∅ : Set N) s) := fun s =>
    (isEmpty_subtype _).2 fun c hc => hc.2
  have := he true
  have := he false
  have : IsEmpty ↥(∅ : Set N) := inferInstance
  rw [hq.unique hasEulerChar_of_isEmpty, ha.unique hasEulerChar_of_isEmpty,
    hb.unique hasEulerChar_of_isEmpty] at h4
  linarith

end Manifold3.JunkSwap

end
