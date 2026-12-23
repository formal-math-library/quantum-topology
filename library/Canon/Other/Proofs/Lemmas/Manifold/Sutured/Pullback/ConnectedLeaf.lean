import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.ConnectedCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.SheetComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.TautDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.LeafCut

/-!
# Leaves along a connected sheet with taut children

A connected sheet of Euler characteristic at least zero, with rim off the sutures, connected in
each part of the edge, and a class that is not zero, cuts the piece at small widths into one child.
When that is taut, a part of its edge with a disc component is connected, so no leaf is a disc:
there is no bad leaf.

## Main results

* `Canon.Sutured.Piece.IsSheet.hasNoBadLeaf`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The case of a leaf in `R₊`: it is not bad when the plus part of each small cut is connected as
soon as a component of it has positive Euler characteristic. -/
private theorem IsSheet.leaf_not_bad (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hS : IsPreconnected (P.sheet φ)) {s : ℤ} (hs : HasEulerChar (P.sheet φ) s) (hs0 : 0 ≤ s)
    (hd : Disjoint (P.rim φ) P.sutures) (hR : IsPreconnected {l : P.rim φ | 0 < P.sign l.1})
    (hpre : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w},
      ∀ j : ℤ, 0 < j →
        HasEulerChar
          (connectedComponentIn {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w} z) j →
        IsPreconnected {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w})
    {L : Set N} {x₀ : N} (hx₀ : x₀ ∈ P.rPlus \ P.rim φ)
    (hL : L = connectedComponentIn (P.rPlus \ P.rim φ) x₀)
    (hLd : Disjoint (closure L) P.sutures) (hne : (closure L ∩ P.rim φ).Nonempty) :
    eulerCharacteristic (closure L) < 0 ∨
      eulerCharacteristic (closure L) = 0 ∧ P.IsIncoherent φ L := by
  by_cases hcoh : P.IsIncoherent φ L
  · obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := id hcoh
    have hrimc : IsClosed (P.rim φ) := (isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)
    subst hL
    have h := hφ.eulerCharacteristic_leaf_le hN subset_rfl hrimc (by simp) (.inl rfl) hx₀
      (hLd.mono_right sdiff_subset) ha hb ha' hb'
    refine (le_iff_lt_or_eq.1 (le_trans ?_ h)).imp_right fun e => ⟨e, hcoh⟩
    linarith
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨⟨l₀, hl₀⟩, e, he, hwin⟩ :=
    C.exists_window_mem_leaf_iff hφ hd hR hL hx₀ hLd hne hcoh
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c₀, hc₀, hfine⟩ := B.exists_isFine hφ
  obtain ⟨ε₀, hε₀, hfine⟩ := hfine c₀ ⟨hc₀, le_rfl⟩
  obtain ⟨ε, hε, hpre⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT hε₀)).and hpre).exists
  obtain ⟨-, -, k, hk, -, hcl, -, -⟩ :=
    (hfine ε hε).exists_component_over_leaf hN hφ hR hd hL hx₀ hLd he hwin hl₀
  refine .inl (hcl.eulerCharacteristic_eq.trans_lt (lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hk))
  obtain ⟨z, hz, j, hj, hjχ, hnot⟩ := (hfine ε hε).exists_component_of_leaf hN hφ hS hs hs0 hd hR
    hL hx₀ hLd he hwin hl₀ hcl hpos
  exact hnot (hpre z hz j hj hjχ)

/-- In a taut piece a part of the edge with a component of positive Euler characteristic is
connected. -/
private theorem IsTaut.isPreconnected_rMinus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    {z : N} (hz : z ∈ P.rMinus) {j : ℤ} (hj : 0 < j)
    (h : HasEulerChar (connectedComponentIn P.rMinus z) j) : IsPreconnected P.rMinus := by
  obtain ⟨-, -, ⟨d⟩⟩ := hP.homeomorph_rPlus_of_disc hN hz
    (nonempty_homeomorph_disc_rMinus hN hP.sphereFree_rMinus hz h hj)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  exact isPreconnected_iff_preconnectedSpace.2
    (d.symm.surjective.denseRange.preconnectedSpace d.symm.continuous)

/-- A connected sheet of Euler characteristic at least zero, with a class that is not zero and rim
off the sutures, connected in each part of the edge, has no bad leaf when its children of small
widths are taut. -/
theorem IsSheet.hasNoBadLeaf (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hS : IsPreconnected (P.sheet φ)) (hnull : ¬ IsNullSheet P φ) {s : ℤ}
    (hs : HasEulerChar (P.sheet φ) s) (hs0 : 0 ≤ s) (hd : Disjoint (P.rim φ) P.sutures)
    (hp : IsPreconnected {l : P.rim φ | 0 < P.sign l.1})
    (hm : IsPreconnected {l : P.rim φ | P.sign l.1 < 0})
    (ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth φ δ P' → P'.IsTaut) :
    P.HasNoBadLeaf φ := by
  rintro L ⟨x₀, hL, hLd, hne⟩
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨l, -, hlr⟩ := id hne
  have hM : IsConnected ({x | 0 < P.height x} \ P.sheet φ) := by
    let h : Ioo (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    refine ⟨⟨C.collar (C.window (⟨l, hlr⟩, h), h), ?_, fun hmem => ?_⟩,
      hφ.isPreconnected_interior_sdiff_sheet hS hnull⟩
    · show 0 < P.height _
      rw [C.height_collar]
      exact mul_pos C.depth_pos (by norm_num)
    · have h2 := C.apply_collar_window ⟨l, hlr⟩ h (t := h) (by norm_num)
      rw [hmem.2] at h2
      have h3 := C.im_window ⟨l, hlr⟩ h
      rw [← h2, Complex.one_im] at h3
      exact (mul_pos C.width_pos (show (0 : ℝ) < 1 / 2 by norm_num)).ne' h3.symm
  -- the one child of a small width
  have hparts : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ z ∈ {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w}, ∀ j : ℤ, 0 < j →
        HasEulerChar
          (connectedComponentIn {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w} z) j →
        IsPreconnected {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w}) ∧
      ∀ z ∈ {w | P.cutHeight φ δ w = 0 ∧ P.cutSign φ w ≤ 0}, ∀ j : ℤ, 0 < j →
        HasEulerChar
          (connectedComponentIn {w | P.cutHeight φ δ w = 0 ∧ P.cutSign φ w ≤ 0} z) j →
        IsPreconnected {w | P.cutHeight φ δ w = 0 ∧ P.cutSign φ w ≤ 0} := by
    filter_upwards [hφ.eventually_isConnected_cut hM, ht] with δ ⟨hδ, hcut⟩ htaut
    obtain ⟨m, Q, hQ, -, hU⟩ := hφ.exists_children hδ
    obtain ⟨x, hx⟩ := hcut.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.ge hx)
    obtain ⟨y, hy, hside⟩ := (hQ i).2.1
    rw [hcut.isPreconnected.connectedComponentIn hy] at hside
    have hedge : (Q i).edge = {w | P.cutHeight φ δ w = 0} := by
      rw [(hQ i).edge_eq, hside]
      exact inter_eq_right.2 fun w hw => (show P.cutHeight φ δ w = 0 from hw).ge
    have hp' : (Q i).rPlus = {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w} := by
      rw [(hQ i).rPlus_eq, hedge]; rfl
    have hm' : (Q i).rMinus = {w | P.cutHeight φ δ w = 0 ∧ P.cutSign φ w ≤ 0} := by
      rw [(hQ i).rMinus_eq, hedge]; rfl
    refine ⟨fun z hz j hj h => ?_, fun z hz j hj h =>
      hm' ▸ (htaut _ (hQ i)).isPreconnected_rMinus hN (hm'.symm ▸ hz) hj (hm'.symm ▸ h)⟩
    obtain ⟨R, hR, hRh, hRs⟩ := (htaut _ (hQ i)).exists_reverse
    have hRm : R.rMinus = {w | P.cutHeight φ δ w = 0 ∧ 0 ≤ P.cutSign φ w} := by
      rw [← hp']
      exact Set.ext fun w => by simp [rMinus, rPlus, hRh, hRs]
    exact hRm ▸ hR.isPreconnected_rMinus hN (hRm.symm ▸ hz) hj (hRm.symm ▸ h)
  rcases hL with ⟨hx₀, hL⟩ | ⟨hx₀, hL⟩
  · exact hφ.leaf_not_bad hN hS hs hs0 hd hp (hparts.mono fun δ h => h.1) hx₀ hL hLd hne
  -- a leaf in the other part, in the exchanged piece
  have hone : ∀ x, (starRingEnd ℂ ∘ φ) x = 1 ↔ φ x = 1 := CutCollar.conj_eq_one_iff
  have hrim : P.neg.rim (starRingEnd ℂ ∘ φ) = P.rim φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hsheet : P.neg.sheet (starRingEnd ℂ ∘ φ) = P.sheet φ :=
    Set.ext fun x => and_congr Iff.rfl (hone x)
  have hcut : ∀ δ w, P.neg.cutHeight (starRingEnd ℂ ∘ φ) δ w = P.cutHeight φ δ w := fun δ w => by
    simp only [cutHeight, cutGauge_conj]; rfl
  have hsign : ∀ w, P.neg.cutSign (starRingEnd ℂ ∘ φ) w = -P.cutSign φ w := fun w => by
    simp only [cutSign, cutGauge_conj, comp_apply, Complex.conj_im]
    show _ * -P.sign w - P.height w * _ = _
    ring
  have hset : ∀ δ, {w | P.neg.cutHeight (starRingEnd ℂ ∘ φ) δ w = 0 ∧
      0 ≤ P.neg.cutSign (starRingEnd ℂ ∘ φ) w} =
      {w | P.cutHeight φ δ w = 0 ∧ P.cutSign φ w ≤ 0} := fun δ => by
    simp only [hcut, hsign, neg_nonneg]
  have hm' : IsPreconnected {l : P.neg.rim (starRingEnd ℂ ∘ φ) | 0 < P.neg.sign l.1} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert hm.image _ continuous_subtype_val.continuousOn using 1
    ext x
    simp only [hrim, Subtype.exists, mem_image, mem_ofPred_eq, exists_and_left, exists_prop,
      exists_eq_right_right]
    exact and_congr_left fun _ => neg_pos (a := P.sign x)
  rw [← rPlus_neg, ← hrim] at hx₀ hL
  rw [← hrim] at hne
  have h := hφ.neg.leaf_not_bad hN (hsheet ▸ hS) (hsheet.symm ▸ hs) hs0
    (by rw [hrim, sutures_neg]; exact hd) hm'
    (hparts.mono fun δ h => by rw [hset δ]; exact h.2) hx₀ hL (by rwa [sutures_neg]) hne
  refine h.imp_right fun ⟨h0, h1, h2⟩ => ⟨h0, ?_⟩
  simp only [hrim, comp_apply, Complex.conj_im, neg_pos, neg_lt_zero] at h1 h2
  exact ⟨h2, h1⟩

end Canon.Sutured.Piece

end
