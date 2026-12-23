import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.ConnectedCut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.SheetComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.CoherentLeaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.PositivePart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.GoodSheetTaut

/-!
# The children along good sheets have sutures

A product sheet cuts a piece into one child, whose edge holds both copies of the sheet. Along a
normal step sheet the edge of a child without sutures would have negative Euler characteristic,
while the child is taut and so balanced.

## Main results

* `Canon.Sutured.IsGoodSheet.sutures_nonempty_child`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {P Q : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- The edge of the child along a product sheet has points of both signs. -/
private theorem IsProductSheet.exists_signs (h : IsProductSheet P φ) (hm : P.MeetsEdge φ)
    (hc : P.IsChildOfWidth φ ε Q) {a : ℝ} (ha : a ≠ 0) :
    ∃ w ∈ Q.edge, 0 < a * P.cutSign φ w := by
  obtain ⟨hφ, hconn, hnull⟩ :
      P.IsSheet φ ∧ IsConnected (P.sheet φ) ∧ ¬ IsNullSheet P φ := by
    rcases h.2 with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ <;> exact ⟨h1, h2, h3⟩
  have hM : IsConnected ({x | 0 < P.height x} \ P.sheet φ) :=
    ⟨Q.isConnected.nonempty.mono hc.side_subset,
      hφ.isPreconnected_interior_sdiff_sheet hconn.isPreconnected hnull⟩
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c₀, hc₀, hsmall⟩ := B.exists_isFine hφ
  obtain ⟨ε₀, hε₀, hfine⟩ := hsmall c₀ ⟨hc₀, le_rfl⟩
  obtain ⟨δ, ⟨-, hconnδ⟩, hδ⟩ := ((hφ.eventually_isConnected_cut hM).and
    (Ioc_mem_nhdsGT (lt_min hc.1.1 hε₀))).exists
  have hB := hfine δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  obtain ⟨e, heC, heZ, hsign, -⟩ :=
    hc.1.exists_homeomorph hφ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  -- a point of the sheet at the small height
  obtain ⟨y₀, hy₀⟩ := hconn.nonempty
  obtain ⟨x, hx, hx0⟩ := hm y₀ hy₀
  have hxS := connectedComponentIn_subset _ _ hx
  have hd := C.depth_pos
  have hcd : c₀ < C.depth := by linarith [hB.four_mul_height_le]
  let t : Ioo (-1 : ℝ) 1 := ⟨c₀ / C.depth, by linarith [div_pos hc₀ hd], (div_lt_one hd).2 hcd⟩
  have hy : C.collar ((⟨x, hx0⟩ : P.edge), t) ∈ P.sheetAbove φ c₀ :=
    ⟨C.collar_mem_sheet hxS.2 (div_pos hc₀ hd).le,
      ((C.height_collar _ t).trans (mul_div_cancel₀ _ hd.ne')).ge⟩
  obtain ⟨z, hz, -, hzs⟩ := hB.exists_point_over hφ hy ha
  obtain ⟨w, hw, hwz⟩ := heZ.symm.subset hz.1
  have hwX : w ∈ {y | 0 ≤ P.cutHeight φ ε y} := (show P.cutHeight φ ε w = 0 from hw).ge
  have hpre : IsPreconnected {y | 0 ≤ P.cutHeight φ ε y} :=
    e.isPreconnected_image.1 (heC ▸ hconnδ.isPreconnected)
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  refine ⟨w, hc.edge_eq.symm.subset ⟨?_, hw⟩, ?_⟩
  · rw [hside, hpre.connectedComponentIn hx₀]
    exact hwX
  · rw [← hwz] at hzs
    rcases lt_or_gt_of_ne ha with ha | ha
    · have hne : P.cutSign φ w ≠ 0 := fun h0 => by
        rw [((hsign w hw).2).2 h0, mul_zero] at hzs
        exact lt_irrefl _ hzs
      refine mul_pos_of_neg_of_neg ha ((lt_or_gt_of_ne hne).resolve_right fun h0 => ?_)
      exact (neg_of_mul_pos_right hzs ha.le).not_gt ((hsign w hw).1.2 h0)
    · exact mul_pos ha ((hsign w hw).1.1 (pos_of_mul_pos_right hzs ha.le))

/-- A connected part of an admissible cut with positive cut suture function has negative Euler
characteristic, if no circle of the rim off the sutures bounds a disc in the piece and coherent
leaves in the plus part have. -/
private theorem exists_eulerChar_neg_of_admissible (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hE : IsPreconnected P.edge)
    (hne : P.sutures.Nonempty)
    (hdisc : ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) P.side →
      InjOn f (sphere 0 1) → ¬ MapsTo f (sphere 0 1) (P.rim φ \ P.sutures))
    (hleaf : ∀ L, P.IsLeaf φ L → L ⊆ P.rPlus →
      (∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, (φ y).im < 0) →
      eulerCharacteristic (closure L) < 0)
    (h : P.IsAdmissibleWidth φ ε) {K U : Set N} (hK : IsConnected K) (hKc : IsCompact K)
    (hU : IsOpen U) (hKU : K = {z | P.cutHeight φ ε z = 0} ∩ U)
    (hpos : ∀ z ∈ K, 0 < P.cutSign φ z) : ∃ χ, χ < 0 ∧ HasEulerChar K χ := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c, hc, hsmall⟩ := B.exists_isFine hφ
  obtain ⟨ε₀, hε₀, hfine⟩ := hsmall c ⟨hc, le_rfl⟩
  have hδ : 0 < min ε ε₀ := lt_min h.1 hε₀
  obtain ⟨e, -, he, hsign, -⟩ := h.exists_homeomorph hφ ⟨hδ, min_le_left _ _⟩
  obtain ⟨χ, hneg, hχ⟩ := (hfine _ ⟨hδ, min_le_right _ _⟩).exists_eulerChar_neg_of_cutSign_pos
    hN hφ hm hE hne hdisc hleaf (hK.image e e.continuous.continuousOn) (hKc.image e.continuous)
    (e.isOpenMap U hU) (by rw [hKU, image_inter e.injective, he]) (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hsign z (hKU.subset hz).1).1.2 (hpos z hz))
  exact ⟨χ, hneg, hχ.of_homeomorph (e.image K).symm⟩

variable [SimplyConnectedSpace N]

/-- The children along a good sheet of a taut piece with connected edge have sutures. -/
theorem IsGoodSheet.sutures_nonempty_child (O : ManifoldOrientation (𝓡 3) N) (hP : P.IsTaut)
    (hE : IsConnected P.edge) (h : IsGoodSheet P φ) (hQ : P.IsChild φ Q) :
    Q.sutures.Nonempty := by
  obtain ⟨ε, hc⟩ := hQ
  obtain ⟨hφ, hm, hn, -, hcases⟩ := id h
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have hN := isOrientableManifold_of_manifoldOrientation O
  have hQE := hc.isConnected_edge hφ hm hE
  have hs : Continuous (P.cutSign φ) := (P.contMDiff_cutSign hφ.contMDiff).continuous
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hne0 : ∀ w ∈ Q.edge, P.cutSign φ w ≠ 0 := fun w hw h0 =>
    hempty.subset (hc.sutures_eq.symm.subset ⟨hw, h0⟩)
  have honeSign : (∀ w ∈ Q.edge, 0 < P.cutSign φ w) ∨ ∀ w ∈ Q.edge, P.cutSign φ w < 0 := by
    by_contra! hboth
    obtain ⟨⟨u, hu, hu0⟩, v, hv, hv0⟩ := hboth
    obtain ⟨w, hw, hw0⟩ := hQE.isPreconnected.intermediate_value hu hv hs.continuousOn ⟨hu0, hv0⟩
    exact hne0 w hw hw0
  rcases hcases with ⟨hstep, hnorm, hne⟩ | hprod
  swap
  · obtain ⟨u, hu, hu0⟩ := hprod.exists_signs hm hc (a := 1) one_ne_zero
    obtain ⟨v, hv, hv0⟩ := hprod.exists_signs hm hc (a := -1) (by norm_num)
    rcases honeSign with hone | hone
    · linarith [hone v hv]
    · linarith [hone u hu]
  -- the child is balanced
  have htriv := hn.not_hasTrivialCircle hφ
  have hQt : Q.IsTaut := h.isTaut_child O hP hE ⟨ε, hc⟩
  have hzero : ∀ χ, HasEulerChar Q.edge χ → χ = 0 := fun χ hχ => by
    have hb := hQt.balanced
    have hempty' : ∀ {A : Set N}, A = ∅ → eulerCharacteristic A = 0 := fun {A} hA => by
      have : IsEmpty A := isEmpty_coe_sort.2 hA
      exact hasEulerChar_of_isEmpty.eulerCharacteristic_eq
    rcases honeSign with hone | hone
    · have hp : Q.edge = Q.rPlus := by
        rw [hc.rPlus_eq]
        exact (inter_eq_left.2 fun w hw => (hone w hw).le).symm
      have hm' : Q.rMinus = ∅ := eq_empty_of_forall_notMem fun w hw => by
        rw [hc.rMinus_eq] at hw
        exact (hone w hw.1).not_ge hw.2
      rwa [(hχ.of_homeomorph (Homeomorph.setCongr hp)).eulerCharacteristic_eq, hempty' hm'] at hb
    · have hm' : Q.edge = Q.rMinus := by
        rw [hc.rMinus_eq]
        exact (inter_eq_left.2 fun w hw => (hone w hw).le).symm
      have hp : Q.rPlus = ∅ := eq_empty_of_forall_notMem fun w hw => by
        rw [hc.rPlus_eq] at hw
        exact (hone w hw.1).not_ge hw.2
      rw [(hχ.of_homeomorph (Homeomorph.setCongr hm')).eulerCharacteristic_eq, hempty' hp] at hb
      exact hb.symm
  -- and of negative Euler characteristic
  obtain ⟨U, hU, hsU, heU⟩ := hc.2.2.1
  have hedge : Q.edge = {w | P.cutHeight φ ε w = 0} ∩ U := Set.ext fun w =>
    ⟨fun hw => ⟨(hc.edge_eq.subset hw).2, hsU (show 0 ≤ Q.height w from hw.ge)⟩,
      fun hw => show Q.height w = 0 by rw [heU hw.2]; exact hw.1⟩
  have hdisc := fun f hf hfs hfi => hP.not_mapsTo_rim_sdiff_sutures hN hne htriv (f := f) hf hfs hfi
  obtain ⟨χ, hneg, hχ⟩ : ∃ χ, χ < 0 ∧ HasEulerChar Q.edge χ := by
    rcases honeSign with hone | hone
    · exact exists_eulerChar_neg_of_admissible hN hφ hm hE.isPreconnected hne hdisc
        (fun L hL hside hco => hnorm.eulerCharacteristic_closure_neg hφ.contMDiff.continuous
          (a := 1) (Or.inl rfl) hL (fun y hy => by simpa using (hside hy).2)
          fun p hp => (hco p hp).mono fun y hy => by simpa using hy)
        hc.1 hQE Q.isCompact_edge hU hedge hone
    · -- with the parts of the edge exchanged
      set ψ := starRingEnd ℂ ∘ φ
      have hψ : ∀ y, ψ y = 1 ↔ φ y = 1 := fun y => by
        simp only [ψ, comp_apply]
        rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]
      have hrim : P.neg.rim ψ = P.rim φ := Set.ext fun y => and_congr_right fun _ => hψ y
      have hsheet : P.neg.sheet ψ = P.sheet φ := Set.ext fun y => and_congr_right fun _ => hψ y
      have hsut : P.neg.sutures = P.sutures := by
        ext y; simp [Piece.sutures, Piece.neg]
      have hpl : P.neg.rPlus = P.rMinus := Piece.rPlus_neg
      have hmn : P.neg.rMinus = P.rPlus := by
        ext y; simp [Piece.rPlus, Piece.rMinus, Piece.neg]
      have hcutH : P.neg.cutHeight ψ ε = P.cutHeight φ ε :=
        funext fun y => by simp only [Piece.cutHeight, ψ, Piece.cutGauge_conj]; rfl
      have hcutS : ∀ y, P.neg.cutSign ψ y = -P.cutSign φ y := fun y => by
        simp only [Piece.cutSign, ψ, Piece.cutGauge_conj, comp_apply, Complex.conj_im]
        rw [show P.neg.sign y = -P.sign y from rfl, show P.neg.height y = P.height y from rfl]
        ring
      have him : ∀ y, (ψ y).im = -(φ y).im := fun y => Complex.conj_im _
      refine exists_eulerChar_neg_of_admissible hN hφ.neg
        (fun y hy => ?_) hE.isPreconnected (hsut ▸ hne) (fun f hf hfs hfi => ?_)
        (fun L hL hside hco => ?_) (hc.1.neg hφ) hQE Q.isCompact_edge hU
        (by rw [hcutH]; exact hedge)
        fun w hw => by rw [hcutS]; exact neg_pos.2 (hone w hw)
      · rw [hsheet] at hy ⊢
        exact hm y hy
      · rw [hrim, hsut]
        exact hdisc f hf hfs hfi
      · obtain ⟨x, hx, h1, h2⟩ := hL
        rw [hpl, hmn, hrim] at hx
        refine hnorm.eulerCharacteristic_closure_neg hφ.contMDiff.continuous (a := -1) (Or.inr rfl)
          ⟨x, hx.symm, hsut ▸ h1, hrim ▸ h2⟩ (fun y hy => ?_) fun p hp => ?_
        · have := hside hy
          rw [hpl] at this
          simpa using this.2
        · filter_upwards [hco p (hrim.symm ▸ hp)] with y hy
          rw [him] at hy
          simpa using hy
  exact hneg.ne (hzero χ hχ)

end Canon.Sutured

end
