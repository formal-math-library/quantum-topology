import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.DiscChild

/-!
# No disc of the sheet has its rim in one part of the edge

With no bad leaf and taut children of a fine width, the children through the positive copies of
discs of the sheet with rims in the open plus part hold just the negative copies of these discs.
So these children, with the discs and the parts of the collar beside them, form a closed and open
part of the piece off the minus part, and there are no such discs.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.not_isPlusDisc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsFine

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}
  {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

/-- In the plus children of the discs the negative copies pair off with the positive ones: a point
of the cut above the height is in the edge of one of them exactly when it lies over such a disc. -/
private theorem mem_edge_iff (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ)
    (hsep : ∀ y, C.IsPlusDisc c y → ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1), C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      4 * ε / C.width ^ 3 < P.sign l.1)
    (ht : ∀ Q', P.IsChildOfWidth φ ε Q' → Q'.IsTaut) {m : ℕ} {Q : Fin m → Piece N}
    (hQ : ∀ i, P.IsChildOfWidth φ ε (Q i)) (hd : Pairwise (Disjoint on fun i => (Q i).side))
    (hcover : ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x}) {J : Set (Fin m)}
    (hJ : ∀ i, i ∈ J ↔ ∃ z ∈ (Q i).edge, z ∈ P.cutAbove φ c ε ∧ P.cutSign φ z < 0 ∧
      ∀ y, C.IsOver y z → C.IsPlusDisc c y)
    {v w : N} (hw : w ∈ P.cutAbove φ c ε) (hvw : C.IsOver v w) :
    (∃ i ∈ J, w ∈ (Q i).side) ↔ C.IsPlusDisc c v := by
  have hedge : ∀ {i u}, u ∈ (Q i).side → u ∈ P.cutAbove φ c ε → u ∈ (Q i).edge :=
    fun {i u} hu hA => (hQ i).edge_eq.symm.subset ⟨hu, hA.1⟩
  have hsame : ∀ {i j u}, u ∈ (Q i).side → u ∈ (Q j).side → i = j := fun {i j u} hi hj =>
    by_contra fun hne => disjoint_left.1 (hd hne) hi hj
  have hchild : ∀ {u}, u ∈ P.cutAbove φ c ε → ∃ i, u ∈ (Q i).side := fun {u} hu =>
    mem_iUnion.1 (hcover.symm.subset (show 0 ≤ P.cutHeight φ ε u from hu.1.ge))
  have hcomp : ∀ {i u u'}, u ∈ (Q i).side → u ∈ P.cutAbove φ c ε →
      u' ∈ connectedComponentIn (P.cutAbove φ c ε) u → u' ∈ (Q i).side := by
    intro i u u' hu huA hu'
    obtain ⟨x₀, hx₀, hside⟩ := (hQ i).2.1
    rw [hside] at hu ⊢
    rw [connectedComponentIn_eq hu]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn huA)
      (fun q hq => show 0 ≤ P.cutHeight φ ε q from (connectedComponentIn_subset _ _ hq).1.ge) hu'
  have hkey : ∀ i ∈ J, ∃ z y, z ∈ (Q i).side ∧ z ∈ P.cutAbove φ c ε ∧ P.cutSign φ z < 0 ∧
      C.IsOver y z ∧ C.IsPlusDisc c y := fun i hi => by
    obtain ⟨z, hzE, hzA, hzn, hgood⟩ := (hJ i).1 hi
    obtain ⟨y, -, hy⟩ := hB.exists_over hφ hzA
    exact ⟨z, y, (show 0 ≤ (Q i).height z from hzE.ge), hzA, hzn, hy, hgood y hy⟩
  -- from a child to the child of its negative copy
  have hstep : ∀ i ∈ J, ∃ j ∈ J, ∃ w v w', w ∈ (Q i).side ∧ w ∈ P.cutAbove φ c ε ∧
      0 < P.cutSign φ w ∧ C.IsOver v w ∧ C.IsPlusDisc c v ∧ w' ∈ (Q j).side ∧
      w' ∈ P.cutAbove φ c ε ∧ P.cutSign φ w' < 0 ∧ C.IsOver v w' := by
    intro i hi
    obtain ⟨z, y, hz, hzA, hzn, hyz, hy⟩ := hkey i hi
    obtain ⟨-, -, ⟨w, hwE, hwA, hws, hgood⟩, -⟩ :=
      hB.exists_copy_discChild hN hφ hleaf hsep (hQ i) (ht _ (hQ i)) hy hzA hyz hzn hz
    obtain ⟨v, hv, hvw⟩ := hB.exists_over hφ hwA
    obtain ⟨w', hw'A, hvw', hw's⟩ := hB.exists_point_over hφ hv (a := -1) (by norm_num)
    obtain ⟨j, hj⟩ := hchild hw'A
    have hneg : P.cutSign φ w' < 0 := by linarith
    exact ⟨j, (hJ j).2 ⟨w', hedge hj hw'A, hw'A, hneg, fun q hq => hq.eq hvw' ▸ hgood v hvw⟩,
      w, v, w', (show 0 ≤ (Q i).height w from hwE.ge), hwA, hws, hvw, hgood v hvw, hj, hw'A,
      hneg, hvw'⟩
  have : Nonempty N := ⟨w⟩
  choose! g hgJ p b q hp hpA hps hbp hb hq hqA hqs hbq using hstep
  -- a plus point over the disc of the negative point of a child is in the child before
  have hback : ∀ i ∈ J, ∀ {v' u u' : N}, u' ∈ (Q (g i)).side → u' ∈ P.cutAbove φ c ε →
      P.cutSign φ u' < 0 → C.IsOver v' u' → C.IsPlusDisc c v' → u ∈ P.cutAbove φ c ε →
      0 < P.cutSign φ u → C.IsOver v' u → u ∈ connectedComponentIn (P.cutAbove φ c ε) (p i) := by
    intro i hi v' u u' hu' hu'A hu's hvu' hv' huA hus hvu
    obtain ⟨h1, -⟩ := hB.exists_copy_discChild hN hφ hleaf hsep (hQ (g i)) (ht _ (hQ (g i)))
      (hb i hi) (hqA i hi) (hbq i hi) (hqs i hi) (hq i hi)
    have h2 := h1 u' (hedge hu' hu'A) hu'A.2 hu's
    exact hB.mem_component_of_over hφ (hpA i hi) huA (hbp i hi) hvu
      (hB.mem_component_of_mem hφ (hqA i hi) (hbq i hi) hvu' h2).1 (mul_pos (hps i hi) hus)
  have hinj : InjOn g J := fun i hi j hj hij => by
    have := hback i hi (v' := b j) (u := p j) (hij ▸ hq j hj) (hqA j hj) (hqs j hj) (hbq j hj)
      (hb j hj) (hpA j hj) (hps j hj) (hbp j hj)
    exact hsame (hcomp (hp i hi) (hpA i hi) this) (hp j hj)
  have hsurj : SurjOn g J J :=
    (((toFinite J).injOn_iff_bijOn_of_mapsTo fun i hi => hgJ i hi).1 hinj).surjOn
  -- every plus point over a disc is in such a child
  have hplus : ∀ {u v' : N}, u ∈ P.cutAbove φ c ε → 0 < P.cutSign φ u → C.IsOver v' u →
      C.IsPlusDisc c v' → ∃ i ∈ J, u ∈ connectedComponentIn (P.cutAbove φ c ε) (p i) := by
    intro u v' huA hus hvu hv'
    obtain ⟨y', hy', hy'u⟩ := hB.exists_over hφ huA
    obtain ⟨u', hu'A, hvu', hu's⟩ := hB.exists_point_over hφ (hy'u.eq hvu ▸ hy') (a := -1)
      (by norm_num)
    have hneg : P.cutSign φ u' < 0 := by linarith
    obtain ⟨j, hj⟩ := hchild hu'A
    obtain ⟨i, hi, rfl⟩ := hsurj ((hJ j).2 ⟨u', hedge hj hu'A, hu'A, hneg,
      fun r hr => hr.eq hvu' ▸ hv'⟩)
    exact ⟨i, hi, hback i hi hj hu'A hneg hvu' hv' huA hus hvu⟩
  constructor
  · rintro ⟨i, hi, hwQ⟩
    obtain ⟨z, y, hz, hzA, hzn, hyz, hy⟩ := hkey i hi
    obtain ⟨h1, -, -, h4⟩ :=
      hB.exists_copy_discChild hN hφ hleaf hsep (hQ i) (ht _ (hQ i)) hy hzA hyz hzn hz
    rcases lt_or_gt_of_ne (hB.cutSign_ne_zero hφ hw) with hs | hs
    · exact hy.of_mem (hB.mem_component_of_mem hφ hzA hyz hvw (h1 w (hedge hwQ hw) hw.2 hs)).1
    refine (hb i hi).of_mem (hB.mem_component_of_mem hφ (hpA i hi) (hbp i hi) hvw
      (h4 (p i) (hedge (hp i hi) (hpA i hi)) (hpA i hi) (hps i hi) (fun u hu huA hus hgood => ?_) w
        (hedge hwQ hw) hw hs)).1
    obtain ⟨v', -, hvu⟩ := hB.exists_over hφ huA
    obtain ⟨j, hj, huj⟩ := hplus huA hus hvu (hgood v' hvu)
    obtain rfl := hsame (hcomp (hp j hj) (hpA j hj) huj) (show 0 ≤ (Q i).height u from hu.ge)
    exact huj
  · intro hv
    rcases lt_or_gt_of_ne (hB.cutSign_ne_zero hφ hw) with hs | hs
    · obtain ⟨j, hj⟩ := hchild hw
      exact ⟨j, (hJ j).2 ⟨w, hedge hj hw, hw, hs, fun r hr => hr.eq hvw ▸ hv⟩, hj⟩
    · obtain ⟨i, hi, hiw⟩ := hplus hw hs hvw hv
      exact ⟨i, hi, hcomp (hp i hi) (hpA i hi) hiw⟩

/-- No disc of the sheet above the height has its rim in the open plus part, when no leaf is bad,
the children of the width are taut and the minus part is not empty. -/
theorem not_isPlusDisc (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hleaf : P.HasNoBadLeaf φ)
    (hsep : ∀ y, C.IsPlusDisc c y → ∀ (l : P.rim φ) (t : Ioo (-1 : ℝ) 1), C.depth * t.1 = c →
      C.collar ((⟨l.1, l.2.1⟩ : P.edge), t) ∈ connectedComponentIn (P.sheetAbove φ c) y →
      4 * ε / C.width ^ 3 < P.sign l.1)
    (ht : ∀ Q', P.IsChildOfWidth φ ε Q' → Q'.IsTaut) (hne : P.rMinus.Nonempty) {y : N} :
    ¬ C.IsPlusDisc c y := by
  intro hy
  have hBt := hB.toIsThin
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hw := C.width_pos
  have hdepth := C.depth_pos
  have hr := hBt.rimLevel_pos_lt
  have h4 := hB.four_mul_height_le
  let tc : Ioo (-1 : ℝ) 1 :=
    ⟨c / C.depth, by linarith [div_pos hc hdepth], (div_lt_one hdepth).2 (by linarith)⟩
  have htc : C.depth * tc.1 = c := mul_div_cancel₀ _ hdepth.ne'
  have htc0 : 0 ≤ tc.1 := (div_pos hc hdepth).le
  let col : P.rim φ → N := fun l => C.collar ((⟨l.1, l.2.1⟩ : P.edge), tc)
  obtain ⟨m, Q, hQ, hd, hcover⟩ := hφ.exists_children hB.admissible
  set J : Set (Fin m) := {i | ∃ z ∈ (Q i).edge, z ∈ P.cutAbove φ c ε ∧ P.cutSign φ z < 0 ∧
    ∀ y, C.IsOver y z → C.IsPlusDisc c y}
  have hiff : ∀ {v w : N}, w ∈ P.cutAbove φ c ε → C.IsOver v w →
      ((∃ i ∈ J, w ∈ (Q i).side) ↔ C.IsPlusDisc c v) := fun hw hvw =>
    hB.mem_edge_iff hN hφ hleaf hsep ht hQ hd hcover (J := J) (fun _ => Iff.rfl) hw hvw
  set W₁ : Set N := ⋃ i ∈ J, (Q i).side
  set W₂ : Set N := ⋃ i ∈ Jᶜ, (Q i).side
  have hW₁ : IsCompact W₁ := (toFinite J).isCompact_biUnion fun i _ => (Q i).isCompact_side
  have hW₂ : IsCompact W₂ := (toFinite Jᶜ).isCompact_biUnion fun i _ => (Q i).isCompact_side
  have hW : ∀ {w}, 0 ≤ P.cutHeight φ ε w → (w ∈ W₁ ↔ w ∉ W₂) := by
    intro w hw'
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm.subset hw')
    refine ⟨fun h1 h2 => ?_, fun h2 => mem_iUnion₂.2 ⟨i,
      by_contra fun hn => h2 (mem_iUnion₂.2 ⟨i, hn, hi⟩), hi⟩⟩
    obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 h1
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 h2
    exact disjoint_left.1 (hd fun e : j = k => hk (e ▸ hj)) hwj hwk
  have hWsub : ∀ {w}, w ∈ W₁ ∪ W₂ → 0 ≤ P.cutHeight φ ε w ∧ 0 < P.height w := by
    rintro w (h | h) <;> obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h <;>
      exact ⟨(hQ i).cutHeight_nonneg hi, ((hQ i).side_subset hi).1⟩
  have hG : ∀ {v w : N}, w ∈ P.cutAbove φ c ε → C.IsOver v w →
      (w ∈ W₁ ↔ C.IsPlusDisc c v) ∧ (w ∈ W₂ ↔ ¬ C.IsPlusDisc c v) := by
    intro v w hw' hvw
    have h : w ∈ W₁ ↔ C.IsPlusDisc c v := by rw [← hiff hw' hvw]; simp [W₁]
    exact ⟨h, by rw [← h, hW (show 0 ≤ P.cutHeight φ ε w from hw'.1.ge), not_not]⟩
  -- the rims
  have hwin : ∀ {l : P.rim φ} {s t : Ioo (-1 : ℝ) 1} {v w : N}, C.depth * t.1 = c →
      C.collar (C.window (l, s), t) = w → C.IsOver v w →
      (C.IsPlusDisc c (col l) ↔ C.IsPlusDisc c v) := by
    rintro l s t v w ht' hwe ⟨p, r, rfl, hp⟩
    obtain rfl : t = tc := Subtype.ext (mul_left_cancel₀ hdepth.ne' (ht'.trans htc.symm))
    have h := C.mem_component_collar hc h4 htc (p := (p, r)) (hp.trans hwe.symm)
    exact ⟨fun hg => hg.of_mem h,
      fun hg => hg.of_mem (by
        rw [← connectedComponentIn_eq h]
        exact mem_connectedComponentIn ⟨C.collar_mem_sheet l.2.2 htc0,
          by rw [C.height_collar, htc]⟩)⟩
  let a₀ : Ioo (-1 : ℝ) 1 := ⟨C.rimLevel c ε, by linarith [hr.1], by linarith [hr.2]⟩
  let a₁ : Ioo (-1 : ℝ) 1 := ⟨-C.rimLevel c ε, by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨fG, hfG⟩ := hBt.exists_homeomorph_feet hφ (F := P.cutBelow φ c ε) subset_rfl
  have htop : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1} {w : N}, |s.1| = C.rimLevel c ε →
      C.IsFootOf c ε (C.window (l, s)) w → (w ∈ W₁ ↔ C.IsPlusDisc c (col l)) ∧
        (w ∈ W₂ ↔ ¬ C.IsPlusDisc c (col l)) := by
    intro l s w hs hwf
    obtain ⟨x, hx, -, hge⟩ := hBt.exists_foot hwf.mem_cutBelow
    have hH : P.height w = c := hge.2 (by
      rw [hx.foot_unique hwf]
      exact (hBt.cutGauge_window_le_iff hφ l s).2.2 hs)
    have hwA : w ∈ P.cutAbove φ c ε := ⟨hwf.mem_cutBelow.1, hH.ge⟩
    obtain ⟨v, -, hvw⟩ := hB.exists_over hφ hwA
    obtain ⟨t, ht', hwt⟩ := id hwf
    rw [hwin (by rw [← C.height_collar (C.window (l, s)) t, hwt, hH]) hwt hvw]
    exact hG hwA hvw
  set L₁ : Set (P.rim φ) := {l | C.IsPlusDisc c (col l)}
  have hrimc : CompactSpace (P.rim φ) := compactSpace_rim hφ
  have hL : IsClosed L₁ ∧ IsClosed L₁ᶜ := by
    have hcont : Continuous fun l : P.rim φ => C.window (l, a₀) :=
      C.isOpenEmbedding_window.continuous.comp (Continuous.prodMk_left a₀)
    have ha : |a₀.1| = C.rimLevel c ε := abs_of_pos hr.1
    have hmem : ∀ l : P.rim φ, C.window (l, a₀) ∈ C.feet c ε (P.cutBelow φ c ε) := fun l =>
      let ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ (x := C.window (l, a₀))
        (hBt.le_cutGauge_window hφ ha.ge)
      ⟨w, hwf.mem_cutBelow, hwf⟩
    have hu : Continuous fun l => (fG.symm ⟨_, hmem l⟩).1 :=
      continuous_subtype_val.comp (fG.symm.continuous.comp (hcont.subtype_mk hmem))
    have h1 : ∀ l, C.IsFootOf c ε (C.window (l, a₀)) (fG.symm ⟨_, hmem l⟩).1 := fun l => by
      have h := hfG (fG.symm ⟨_, hmem l⟩)
      rwa [fG.apply_symm_apply] at h
    constructor
    · convert hW₁.isClosed.preimage hu using 1
      exact Set.ext fun l => (htop ha (h1 l)).1.symm
    · convert hW₂.isClosed.preimage hu using 1
      exact Set.ext fun l => (htop ha (h1 l)).2.symm
  -- the feet and strips beside the two families
  set F₁ := C.feet c ε (W₁ ∩ P.cutBelow φ c ε)
  set F₂ := C.feet c ε (W₂ ∩ P.cutBelow φ c ε)
  set M₁ : Set P.edge := F₁ ∪ C.window '' (L₁ ×ˢ Icc a₁ a₀)
  set M₂ : Set P.edge := F₂ ∪ C.window '' (L₁ᶜ ×ˢ Icc a₁ a₀)
  have hIcc : ∀ a b : Ioo (-1 : ℝ) 1, IsCompact (Icc a b) := fun a b =>
    Subtype.isCompact_iff.2 (by rw [image_subtype_val_Icc]; exact isCompact_Icc)
  have hGc : IsClosed (P.cutBelow φ c ε) :=
    (isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε) continuous_const).inter
      (isClosed_le P.continuous_height continuous_const)
  have hFc : ∀ {W : Set N}, IsCompact W → IsCompact (C.feet c ε (W ∩ P.cutBelow φ c ε)) := by
    intro W hW'
    obtain ⟨f, -⟩ := hBt.exists_homeomorph_feet hφ (F := W ∩ P.cutBelow φ c ε) inter_subset_right
    have : CompactSpace ↥(W ∩ P.cutBelow φ c ε) :=
      isCompact_iff_compactSpace.1 (hW'.inter_right hGc)
    have := f.compactSpace
    exact isCompact_iff_compactSpace.2 this
  have hM₁ : IsCompact M₁ := (hFc hW₁).union
    ((hL.1.isCompact.prod (hIcc _ _)).image C.isOpenEmbedding_window.continuous)
  have hM₂ : IsCompact M₂ := (hFc hW₂).union
    ((hL.2.isCompact.prod (hIcc _ _)).image C.isOpenEmbedding_window.continuous)
  have hstrip : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}, s ∈ Icc a₁ a₀ →
      |s.1| ≤ C.rimLevel c ε := fun hs => abs_le.2 ⟨hs.1, hs.2⟩
  have hMwin : ∀ {l : P.rim φ} {s : Ioo (-1 : ℝ) 1}, |s.1| ≤ C.rimLevel c ε →
      (C.window (l, s) ∈ M₁ ↔ l ∈ L₁) ∧ (C.window (l, s) ∈ M₂ ↔ l ∉ L₁) := by
    intro l s hs
    have hsI : s ∈ Icc a₁ a₀ := ⟨(abs_le.1 hs).1, (abs_le.1 hs).2⟩
    have hlev : ∀ {w}, C.IsFootOf c ε (C.window (l, s)) w → |s.1| = C.rimLevel c ε := fun hwf =>
      (hBt.cutGauge_window_le_iff hφ l s).2.1 (le_antisymm
        ((hBt.cutGauge_window_le_iff hφ l s).1.2 hs) (hBt.le_cutGauge_of_foot hwf))
    constructor
    · refine ⟨?_, fun h => .inr ⟨_, ⟨h, hsI⟩, rfl⟩⟩
      rintro (⟨w, hw', hwf⟩ | ⟨⟨l', s'⟩, ⟨hl, -⟩, he⟩)
      · exact (htop (hlev hwf) hwf).1.1 hw'.1
      · obtain rfl : l' = l := congrArg Prod.fst (C.isOpenEmbedding_window.injective he)
        exact hl
    · refine ⟨?_, fun h => .inr ⟨(l, s), ⟨show l ∈ L₁ᶜ from h, hsI⟩, rfl⟩⟩
      rintro (⟨w, hw', hwf⟩ | ⟨⟨l', s'⟩, ⟨hl, -⟩, he⟩)
      · exact (htop (hlev hwf) hwf).2.1 hw'.1
      · obtain rfl : l' = l := congrArg Prod.fst (C.isOpenEmbedding_window.injective he)
        exact hl
  have hMM : ∀ x, x ∈ M₁ → x ∈ M₂ → False := by
    intro x h1 h2
    by_cases hxw : ∃ l s, |s.1| ≤ C.rimLevel c ε ∧ C.window (l, s) = x
    · obtain ⟨l, s, hs, rfl⟩ := hxw
      exact (hMwin hs).2.1 h2 ((hMwin hs).1.1 h1)
    · rcases h1 with ⟨w, hw', hwf⟩ | ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
      swap
      · exact hxw ⟨l, s, hstrip (l := l) hs, rfl⟩
      rcases h2 with ⟨w', hw'', hwf'⟩ | ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
      · have := hBt.point_unique hwf hwf'
        subst this
        exact (hW (hWsub (.inl hw'.1)).1).1 hw'.1 hw''.1
      · exact hxw ⟨l, s, hstrip (l := l) hs, rfl⟩
  have hMcover : ∀ x : P.edge, x ∈ M₁ ∨ x ∈ M₂ := by
    intro x
    rcases le_or_gt (ε / c) (Piece.cutGauge φ x.1) with h | h
    · obtain ⟨w, hwf⟩ := hBt.exists_point_of_foot hφ h
      by_cases hw' : w ∈ W₁
      · exact .inl (.inl ⟨w, ⟨hw', hwf.mem_cutBelow⟩, hwf⟩)
      · refine .inr (.inl ⟨w, ⟨by_contra fun h2 => hw'
          ((hW hwf.mem_cutBelow.1.ge).2 h2), hwf.mem_cutBelow⟩, hwf⟩)
    · obtain ⟨⟨l, s⟩, rfl⟩ : x ∈ range C.window :=
        by_contra fun hn => lt_asymm (hBt.div_lt_cutGauge hn) h
      have hs := (hBt.cutGauge_window_le_iff hφ l s).1.1 h.le
      exact (em (l ∈ L₁)).imp (fun hl => (hMwin hs).1.2 hl) fun hl => (hMwin hs).2.2 hl
  -- the sheet above the height
  have hS : IsClosed (P.sheetAbove φ c) :=
    ((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)).inter
      (isClosed_le continuous_const P.continuous_height)
  obtain ⟨Eneg, hEneg, -⟩ := hB.exists_copy_sign hφ (a := -1) (by norm_num)
  have : CompactSpace (P.sheetAbove φ c) := isCompact_iff_compactSpace.1
    (P.isCompact_side.of_isClosed_subset hS fun z hz => hz.1.1)
  set D₁ : Set (P.sheetAbove φ c) := {v | C.IsPlusDisc c v.1}
  have hD : IsClosed D₁ ∧ IsClosed D₁ᶜ := by
    have hlift : ∀ v, C.IsOver v.1 (Eneg.symm v).1 := fun v => by
      have h := hEneg (Eneg.symm v)
      rwa [Eneg.apply_symm_apply] at h
    have hcont : Continuous fun v => (Eneg.symm v).1 :=
      continuous_subtype_val.comp Eneg.symm.continuous
    constructor
    · convert hW₁.isClosed.preimage hcont using 1
      exact Set.ext fun v => (hG (Eneg.symm v).2.1 (hlift v)).1.symm
    · convert hW₂.isClosed.preimage hcont using 1
      exact Set.ext fun v => (hG (Eneg.symm v).2.1 (hlift v)).2.symm
  let lift : P.sheetAbove φ c → {l // l ∈ P.sheet φ ∧ 0 < P.height l} := fun v =>
    ⟨v.1, v.2.1, lt_of_lt_of_le hc v.2.2⟩
  have hliftc : Continuous lift := continuous_subtype_val.subtype_mk _
  let half : Set (Ioo (-1 : ℝ) 1) := Icc ⟨-(1 / 2), by norm_num⟩ ⟨1 / 2, by norm_num⟩
  set Z : Set N := {z | 0 ≤ P.height z ∧ P.cutHeight φ ε z ≤ 0}
  let part : Set (P.edge) → Set (P.sheetAbove φ c) → Set N → Set N := fun M D W =>
    W ∪ (C.collar '' (M ×ˢ Icc ⟨0, by norm_num⟩ tc) ∩ Z ∪
      C.sheetBand '' ((lift '' D) ×ˢ half) ∩ Z ∩ {z | c ≤ P.height z})
  have hZ : IsClosed Z := (isClosed_le continuous_const P.continuous_height).inter
    (isClosed_le (P.continuous_cutHeight hφ.contMDiff.continuous ε) continuous_const)
  have hclosed : ∀ {M : Set P.edge} {D : Set (P.sheetAbove φ c)} {W : Set N}, IsCompact M →
      IsClosed D → IsCompact W → IsClosed (part M D W) := fun hM' hD' hW' =>
    hW'.isClosed.union ((((hM'.prod (hIcc _ _)).image
      C.isOpenEmbedding_collar.continuous).isClosed.inter hZ).union
      (((((hD'.isCompact.image hliftc).prod (hIcc _ _)).image
        C.isOpenEmbedding_sheetBand.continuous).isClosed.inter hZ).inter
        (isClosed_le continuous_const P.continuous_height)))
  -- a point of the collar part below lies over the edge points it should
  have hbase : ∀ {z v : N} {x : P.edge} {t : Ioo (-1 : ℝ) 1}, t ∈ Icc ⟨0, by norm_num⟩ tc →
      C.collar (x, t) = z → z ∈ Z → c ≤ P.height z → C.IsOver v z →
      (x ∈ M₁ → C.IsPlusDisc c v) ∧ (x ∈ M₂ → ¬ C.IsPlusDisc c v) := by
    intro z v x t ht' hxz hzZ hz hvz
    have hH : P.height z = c := by
      refine le_antisymm ?_ hz
      rw [← hxz, C.height_collar, ← htc]
      exact mul_le_mul_of_nonneg_left ht'.2 hdepth.le
    have hgz : Piece.cutGauge φ z ≤ ε / c := by
      rw [le_div_iff₀ hc]
      have h := hzZ.2
      rw [Piece.cutHeight, hH] at h
      linarith
    obtain ⟨⟨l, s⟩, rfl⟩ : x ∈ range C.window := by_contra fun hn => by
      have h1 := C.gauge_collar x t hn ht'.1
      rw [hxz] at h1
      nlinarith [(le_div_iff₀ hc).1 (h1.trans hgz), hB.width_height, mul_pos hc (pow_pos hw 2)]
    have hs : |s.1| ≤ C.rimLevel c ε := (hBt.cutGauge_window_le_iff hφ l s).1.1 (by
      rw [← hxz, Piece.cutGauge, C.apply_collar_window l s ht'.1] at hgz
      exact hgz)
    have h := hwin (by rw [← C.height_collar (C.window (l, s)) t, hxz, hH]) hxz hvz
    exact ⟨fun h1 => h.1 ((hMwin hs).1.1 h1), fun h2 hg => (hMwin hs).2.1 h2 (h.2 hg)⟩
  have hfoot : ∀ {z : N}, 0 ≤ P.cutHeight φ ε z → z ∈ Z → ∀ {x : P.edge} {t : Ioo (-1 : ℝ) 1},
      t ∈ Icc ⟨0, by norm_num⟩ tc → C.collar (x, t) = z →
      (z ∈ W₁ → x ∈ M₁) ∧ (z ∈ W₂ → x ∈ M₂) := by
    intro z h0 hzZ x t ht' hxz
    have hzG : z ∈ P.cutBelow φ c ε := ⟨le_antisymm hzZ.2 h0, by
      rw [← hxz, C.height_collar, ← htc]
      exact mul_le_mul_of_nonneg_left ht'.2 hdepth.le⟩
    obtain ⟨x', hx', -⟩ := hBt.exists_foot hzG
    obtain ⟨t', -, he⟩ := id hx'
    obtain rfl : x' = x :=
      congrArg Prod.fst (C.isOpenEmbedding_collar.injective (he.trans hxz.symm))
    exact ⟨fun h => .inl ⟨z, ⟨h, hzG⟩, hx'⟩, fun h => .inl ⟨z, ⟨h, hzG⟩, hx'⟩⟩
  have hover : ∀ {D : Set (P.sheetAbove φ c)} {z : N},
      z ∈ C.sheetBand '' ((lift '' D) ×ˢ half) → ∃ v ∈ D, C.IsOver v.1 z := by
    rintro D _ ⟨⟨_, s⟩, ⟨⟨v, hv, rfl⟩, -⟩, rfl⟩
    exact ⟨v, hv, lift v, s, rfl, rfl⟩
  have hdisj : Disjoint (part M₁ D₁ W₁) (part M₂ D₁ᶜ W₂) := by
    rw [disjoint_left]
    rintro z (h1 | ⟨⟨⟨x, t⟩, ⟨hx, ht'⟩, hxz⟩, hzZ⟩ | ⟨⟨hz, hzZ⟩, hzc⟩)
      (h2 | ⟨⟨⟨x', t'⟩, ⟨hx', ht''⟩, hxz'⟩, hzZ'⟩ | ⟨⟨hz', hzZ'⟩, hzc'⟩)
    · exact (hW (hWsub (.inl h1)).1).1 h1 h2
    · exact hMM x' ((hfoot (hWsub (.inl h1)).1 hzZ' ht'' hxz').1 h1) hx'
    · obtain ⟨v, hv, hvz⟩ := hover hz'
      exact hv ((hG ⟨le_antisymm hzZ'.2 (hWsub (.inl h1)).1, hzc'⟩ hvz).1.1 h1)
    · exact hMM x hx ((hfoot (hWsub (.inr h2)).1 hzZ ht' hxz).2 h2)
    · obtain rfl : x = x' :=
        congrArg Prod.fst (C.isOpenEmbedding_collar.injective (hxz.trans hxz'.symm))
      exact hMM x hx hx'
    · obtain ⟨v, hv, hvz⟩ := hover hz'
      exact hv ((hbase ht' hxz hzZ hzc' hvz).1 hx)
    · obtain ⟨v, hv, hvz⟩ := hover hz
      exact (hG ⟨le_antisymm hzZ.2 (hWsub (.inr h2)).1, hzc⟩ hvz).2.1 h2 hv
    · obtain ⟨v, hv, hvz⟩ := hover hz
      exact (hbase ht'' hxz' hzZ' hzc hvz).2 hx' hv
    · obtain ⟨v, hv, hvz⟩ := hover hz
      obtain ⟨v', hv', hvz'⟩ := hover hz'
      exact hv' (show C.IsPlusDisc c v'.1 by rw [hvz'.eq hvz]; exact hv)
  have hfill : P.side ⊆ part M₁ D₁ W₁ ∪ part M₂ D₁ᶜ W₂ := by
    intro z hz
    have hz0 : 0 ≤ P.height z := hz
    by_cases hcut : 0 ≤ P.cutHeight φ ε z
    · by_cases h1 : z ∈ W₁
      · exact .inl (.inl h1)
      · exact .inr (.inl (by_contra fun h2 => h1 ((hW hcut).2 h2)))
    have hzZ : z ∈ Z := ⟨hz0, (not_le.1 hcut).le⟩
    rcases le_or_gt (P.height z) c with hh | hh
    · obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hz0 (by linarith)
      rw [C.height_collar] at hh hz0
      have ht' : t ∈ Icc (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) tc :=
        ⟨nonneg_of_mul_nonneg_right hz0 hdepth,
          Subtype.coe_le_coe.1 (le_of_mul_le_mul_left (hh.trans_eq htc.symm) hdepth)⟩
      exact (hMcover x).imp (fun h => .inr (.inl ⟨⟨_, ⟨h, ht'⟩, rfl⟩, hzZ⟩))
        fun h => .inr (.inl ⟨⟨_, ⟨h, ht'⟩, rfl⟩, hzZ⟩)
    · have hpos : 0 < P.height z := hc.trans hh
      have hgz : Piece.cutGauge φ z ≤ C.width ^ 2 / 256 := by
        have h : Piece.cutGauge φ z * P.height z ≤ ε := sub_nonpos.1 hzZ.2
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
        nlinarith [hB.width_height, Complex.normSq_nonneg (φ z - 1),
          mul_le_mul_of_nonneg_left hh.le (Complex.normSq_nonneg (φ z - 1))]
      have hw1 : C.width ^ 2 < 1 := pow_lt_one₀ hw.le C.width_lt_one two_ne_zero
      have hre : 0 < (φ z).re := by
        have h := hgz
        rw [Piece.cutGauge, normSq_sub_one_eq (hφ.norm_eq_one z hz0)] at h
        linarith
      have him : |(φ z).im| ≤ C.width / 16 := by
        refine abs_le_of_sq_le_sq ((sq_im_le_normSq_sub_one _).trans ?_) (by positivity)
        rw [div_pow]
        norm_num
        exact hgz
      obtain ⟨⟨p, s⟩, rfl⟩ := C.mem_range_sheetBand z hpos (by linarith) hre
      have hpc : c ≤ P.height p.1 :=
        (IsThin.le_height_sheetBand_iff (by linarith) p s).1.1 hh.le
      have hs : s ∈ half := by
        rw [C.im_sheetBand, abs_mul, abs_of_pos hw] at him
        have h := abs_le.1 (show |s.1| ≤ 1 / 2 by nlinarith)
        exact ⟨h.1, h.2⟩
      exact (em (⟨p.1, p.2.1, hpc⟩ ∈ D₁)).imp
        (fun h => .inr (.inr ⟨⟨⟨(p, s), ⟨⟨_, h, rfl⟩, hs⟩, rfl⟩, hzZ⟩, hh.le⟩))
        fun h => .inr (.inr ⟨⟨⟨(p, s), ⟨⟨_, h, rfl⟩, hs⟩, rfl⟩, hzZ⟩, hh.le⟩)
  -- a minus point and the disc
  obtain ⟨x, hx⟩ := hne
  have hy' : y ∈ P.sheetAbove φ c := by
    obtain ⟨d⟩ := hy.1
    exact connectedComponentIn_nonempty_iff.1 ⟨_, (d.symm ⟨0, by simp⟩).2⟩
  obtain ⟨z, hzA, hyz, -⟩ := hB.exists_point_over hφ hy' (a := 1) one_ne_zero
  obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_closed_iff.1 P.isConnected.isPreconnected _ _
    (hclosed hM₁ hD.1 hW₁) (hclosed hM₂ hD.2 hW₂) hfill
    ⟨z, hc.le.trans hzA.2, .inl ((hG hzA hyz).1.2 hy)⟩
    ⟨x, (show P.height x = 0 from hx.1).ge, by
      refine (hfill (show x ∈ P.side from (show P.height x = 0 from hx.1).ge)).resolve_left ?_
      rintro (h | ⟨⟨⟨x', t⟩, ⟨hxM, -⟩, he⟩, -⟩ | ⟨-, hh⟩)
      · exact (hWsub (.inl h)).2.ne' hx.1
      · have hxe : x' = ⟨x, hx.1⟩ := congrArg Prod.fst (C.isOpenEmbedding_collar.injective
          (he.trans (C.collar_zero ⟨x, hx.1⟩).symm))
        have hσ : 0 < P.sign x'.1 := by
          rcases hxM with ⟨w, ⟨hw', hwG⟩, hwf⟩ | ⟨⟨l, s⟩, ⟨hl, -⟩, rfl⟩
          · obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw'
            obtain ⟨z', hz'E, hz'A, hz's, hgood⟩ := hi
            obtain ⟨y', -, hy'z⟩ := hB.exists_over hφ hz'A
            exact (hB.exists_copy_discChild hN hφ hleaf hsep (hQ i) (ht _ (hQ i)) (hgood y' hy'z)
              hz'A hy'z hz's (show 0 ≤ (Q i).height z' from hz'E.ge)).2.1 w
              ((hQ i).edge_eq.symm.subset ⟨hwi, hwG.1⟩) x' hwf
          · rw [C.sign_window_pos_iff]
            exact hl.2 l tc htc (mem_connectedComponentIn
              ⟨C.collar_mem_sheet l.2.2 htc0, by rw [C.height_collar, htc]⟩)
        exact hσ.not_ge (hxe ▸ hx.2)
      · exact hc.not_ge ((show P.height x = 0 from hx.1) ▸ hh)⟩
  exact disjoint_left.1 hdisj hu1 hu2

end Canon.Sutured.CutCollar.Bounds.IsFine

end
