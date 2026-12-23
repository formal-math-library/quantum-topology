import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Closure

/-!
# A pocket without discs

At all small widths the new sutures keep off a pocket. So, as children have sutures, two pieces
cannot each lie in a pocket of the other, and the pocket of a piece in a pocket lies in this one
and holds fewer pieces. Hence, if the frame is not in position, some pocket meets no disc.

## Main results

* `Canon.Sutured.Frame.IsPocket.eventually_cutSign_pos`
* `Canon.Sutured.Frame.IsPocket.pocket_subset`
* `Canon.Sutured.Frame.IsTransversal.exists_smaller_pocket`
* `Canon.Sutured.Frame.IsTransversal.exists_minimal_pocket`
* `Canon.Sutured.Frame.IsTransversal.exists_pocket_disjoint_discSet`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

namespace Frame.IsPocket

variable {z : N} {s σ : ℝ} {R : Set N} (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ)
  (hpos : F.IsTransversal φ)
include h

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- The closure of a pocket is compact. -/
theorem isCompact_closure : IsCompact (closure R) :=
  P.isCompact_side.of_isClosed_subset isClosed_closure <| closure_minimal
    (fun _ hy => (Piece.pos_of_mem_openCut (φ := φ) (h.subset hy).1).le)
    P.isCompact_side.isClosed

include hφ hpos

omit [SigmaCompactSpace N] in
/-- At all small widths the suture function of the cut has the sign of the pocket on it. -/
theorem eventually_cutSign_pos :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ R, P.cutHeight φ δ y = 0 → 0 < σ * P.cutSign φ y := by
  have hφc := hφ.contMDiff.continuous
  have hg : Continuous (Piece.cutGauge φ) :=
    Complex.continuous_normSq.comp (hφc.sub continuous_const)
  have hu : Continuous fun y => Piece.cutGauge φ y * P.height y := hg.mul P.continuous_height
  have hsc : Continuous fun y => σ * P.sign y := continuous_const.mul P.continuous_sign
  suffices key : ∀ x ∈ closure R, ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      0 < p.1 → p.2 ∈ R → P.cutHeight φ p.1 p.2 = 0 → 0 < σ * P.cutSign φ p.2 by
    filter_upwards [nhdsWithin_le_nhds
      ((h.isCompact_closure).eventually_forall_of_forall_eventually
        (P := fun δ y => 0 < δ → y ∈ R → P.cutHeight φ δ y = 0 → 0 < σ * P.cutSign φ y) key),
      self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ) y hy
    exact hδ y (subset_closure hy) hδ0 hy
  intro x hx
  have hxs : 0 ≤ P.height x := closure_minimal
    (fun y hy => (Piece.pos_of_mem_openCut (h.subset hy).1).le)
    (isClosed_le continuous_const P.continuous_height) hx
  by_cases hxU : x ∈ P.openCut φ
  · have : ∀ᶠ p in 𝓝 ((0 : ℝ), x), p.1 < Piece.cutGauge φ p.2 * P.height p.2 :=
      continuousAt_fst.eventually_lt (hu.comp continuous_snd).continuousAt hxU
    exact this.mono fun p hp _ _ h0 => absurd (sub_eq_zero.1 h0) hp.ne'
  by_cases h1 : φ x = 1
  · have hv := (continuousAt_snd (p := ((0 : ℝ), x))).eventually
      ((h.eventually_im_neg hφ hpos hxs h1).and ((isOpen_lt continuous_const
        (Complex.continuous_re.comp hφc)).mem_nhds (show 0 < (φ x).re by simp [h1])))
    have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), x), 0 < σ * P.sign p.2 ∨
        2 * |(φ p.2).im| * |P.sign p.2| < P.height p.2 := by
      rcases hxs.eq_or_lt with h0 | h0
      · exact (((hsc.comp continuous_snd).continuousAt (x := ((0 : ℝ), x))).eventually_const_lt
          (h.sign_pos_of_mem_closure hφ hpos hx h0.symm)).mono fun p hp => .inl hp
      · refine Eventually.mono ?_ fun p hp => .inr hp
        exact ((((Complex.continuous_im.comp hφc).abs.const_mul 2).mul
          P.continuous_sign.abs).comp continuous_snd).continuousAt.eventually_lt
          (P.continuous_height.comp continuous_snd).continuousAt (by simpa [h1] using h0)
    filter_upwards [hv, hev] with p ⟨hpv, (hre : 0 < (φ p.2).re)⟩ hp hp0 hpR hpδ
    have hy0 := Piece.pos_of_mem_openCut (h.subset hpR).1
    have hv' := hpv hpR
    have hg0 : 0 < Piece.cutGauge φ p.2 :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (Piece.ne_one_of_mem_openCut (h.subset hpR).1))
    simp only [Piece.cutSign]
    rcases hp with hp | hp
    · nlinarith [mul_pos hg0 hp, mul_neg_of_pos_of_neg hy0 hv']
    · have hn : (φ p.2).re * (φ p.2).re + (φ p.2).im * (φ p.2).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one _ hy0.le, one_pow]
      have hg2 : Piece.cutGauge φ p.2 ≤ 2 * ((φ p.2).im * (φ p.2).im) := by
        simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, sub_zero]
        nlinarith
      have habs : |(φ p.2).im| = -(σ * (φ p.2).im) := by
        rcases h.sutureSign_eq with rfl | rfl
        · rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_pos (by linarith)]; ring
      have hs : -|P.sign p.2| ≤ σ * P.sign p.2 := by
        rcases h.sutureSign_eq with rfl | rfl <;>
          linarith [neg_abs_le (P.sign p.2), le_abs_self (P.sign p.2)]
      have h2 := mul_le_mul_of_nonneg_left hs hg0.le
      have h3 := mul_le_mul_of_nonneg_right hg2 (abs_nonneg (P.sign p.2))
      have h4 := mul_lt_mul_of_pos_left hp (abs_pos.2 (show (φ p.2).im ≠ 0 by
        intro e; simp [e] at hv'))
      have h5 : (φ p.2).im * (φ p.2).im = |(φ p.2).im| * |(φ p.2).im| := (abs_mul_abs_self _).symm
      have h6 : P.height p.2 * |(φ p.2).im| = -(P.height p.2 * (σ * (φ p.2).im)) := by
        rw [habs]; ring
      rw [h5] at h3
      linarith
  · have h0 : P.height x = 0 := le_antisymm (not_lt.1 fun h => hxU (Piece.mem_openCut h h1)) hxs
    have hc : Continuous fun p : ℝ × N => σ * P.cutSign φ p.2 :=
      (continuous_const.mul (Piece.contMDiff_cutSign hφ.contMDiff).continuous).comp continuous_snd
    refine (hc.continuousAt.eventually_const_lt ?_).mono fun p hp _ _ _ => hp
    show 0 < σ * P.cutSign φ x
    rw [show P.cutSign φ x = Piece.cutGauge φ x * P.sign x by simp [Piece.cutSign, h0]]
    nlinarith [h.sign_pos_of_mem_closure hφ hpos hx h0,
      show 0 < Piece.cutGauge φ x from Complex.normSq_pos.2 (sub_ne_zero.2 h1)]

/-- As children have sutures, the pocket of a piece in a pocket lies in this one. -/
theorem pocket_subset (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) {y : N}
    {s' σ' : ℝ} {R' : Set N} (h' : F.IsPocket φ y s' σ' R') (hyR : y ∈ R) : R' ⊆ R := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨hyU, hyK⟩ := h.subset hyR
  set K := F.openPiece φ z
  set K' := F.openPiece φ y
  have hKK' : Disjoint K' K := disjoint_left.2 fun v hv hv' => hyK <| by
    rw [show K = F.openPiece φ v from (openPiece_eq hv').symm, openPiece_eq hv]
    exact mem_openPiece h'.mem
  have hK'R : K' ⊆ R := h.subset_of_isPreconnected hφc (F.isPreconnected_openPiece φ y)
    (fun v hv => (F.openPiece_subset φ y hv).2) hKK' ⟨y, mem_openPiece h'.mem, hyR⟩
  -- the piece is not in the pocket of the second, as the children have sutures
  have hzC := mem_connectedComponentIn h.mem.2
  set C := connectedComponentIn (P.openCut φ) z
  have hyC : connectedComponentIn (P.openCut φ) y = C :=
    (connectedComponentIn_eq (h.subset_component hyR)).symm
  have hR'C : R' ⊆ C := hyC ▸ h'.subset_component
  have hKR' : Disjoint K R' := by
    rw [disjoint_left]
    intro k hk hkR'
    have hKsub : K ⊆ R' := h'.subset_of_isPreconnected hφc (F.isPreconnected_openPiece φ z)
      (fun v hv => (F.openPiece_subset φ z hv).2) hKK'.symm ⟨k, hk, hkR'⟩
    have hCR : C ⊆ R ∪ R' := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        ((h.isOpen hφc).union (h'.isOpen hφc))
        (isClosed_closure.union isClosed_closure).isOpen_compl
        (disjoint_compl_right.mono_left (union_subset_union subset_closure subset_closure))
        (fun v hv => ?_) ⟨z, hzC, .inr (hKsub (mem_openPiece h.mem))⟩
      have hvU := connectedComponentIn_subset _ _ hv
      by_cases hc : v ∈ closure R ∪ closure R'
      · rcases hc with hc | hc
        · exact .inl ((h.closure_inter_openCut hφc ⟨hc, hvU⟩).imp id fun h => hKsub h)
        · exact .inl ((h'.closure_inter_openCut hφc ⟨hc, hvU⟩).elim .inr fun h => .inl (hK'R h))
      · exact .inr hc
    obtain ⟨ε, -, hε⟩ := hφ.exists_isAdmissibleWidth one_pos
    obtain ⟨δ, hδ, hcomp, h1, h2, hzδ⟩ :=
      ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 ε from Ioc_mem_nhdsGT hε.1).and
      ((hpos.eventually_component_eq hφ).and ((h.eventually_cutSign_pos hφ hpos).and
        ((h'.eventually_cutSign_pos hφ hpos).and
          (Piece.eventually_cutHeight_nonneg h.mem.2))))).exists
    obtain ⟨Q, hQ, hQs⟩ := hφ.exists_isChildOfWidth
      ⟨hδ.1, fun d hd => hε.2 d ⟨hd.1, hd.2.trans hδ.2⟩⟩ hzδ
    obtain ⟨w, hw⟩ := (hchild Q ⟨δ, hQ⟩).2
    rw [hQ.sutures_eq, hQ.edge_eq, hQs, hcomp z hzδ] at hw
    obtain ⟨⟨⟨hwC, -⟩, hw0⟩, hws⟩ := hw
    rcases hCR hwC with hwR | hwR
    · simpa [show P.cutSign φ w = 0 from hws] using h1 w hwR hw0
    · simpa [show P.cutSign φ w = 0 from hws] using h2 w hwR hw0
  -- so the second pocket lies in the first
  intro v hv
  by_contra hvR
  have hopen : IsOpen (R' \ closure R) := (h'.isOpen hφc).sdiff isClosed_closure
  have hout : ∀ w ∈ R', w ∉ R → w ∉ closure R := fun w hw hwR hc =>
    disjoint_left.1 hKR'
      ((h.closure_inter_openCut hφc ⟨hc, (h'.subset hw).1⟩).resolve_left hwR) hw
  have hCsub : C ⊆ R' \ closure R := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun w hw => ?_)
      ⟨v, hR'C hv, hv, hout v hv hvR⟩
    by_cases hc : w ∈ closure (R' \ closure R)
    · have hwU := connectedComponentIn_subset _ _ hw
      rcases h'.closure_inter_openCut hφc ⟨closure_mono sdiff_subset hc, hwU⟩ with hw' | hw'
      · refine .inl ⟨hw', hout w hw' fun hwR => ?_⟩
        obtain ⟨q, hq, -, hqR⟩ := mem_closure_iff_nhds.1 hc R ((h.isOpen hφc).mem_nhds hwR)
        exact hqR (subset_closure hq)
      · obtain ⟨q, hq, -, hqR⟩ :=
          mem_closure_iff_nhds.1 hc R ((h.isOpen hφc).mem_nhds (hK'R hw'))
        exact absurd (subset_closure hq) hqR
    · exact .inr hc
  exact disjoint_left.1 hKR' (mem_openPiece h.mem) (hCsub hzC).1

end Frame.IsPocket

namespace Frame.IsTransversal

variable [SimplyConnectedSpace N] (hφ : P.IsSheet φ) (hpos : F.IsTransversal φ)
include hφ hpos

/-- The piece of a point of the discs in a pocket lies there and has a pocket inside, which holds
fewer pieces. -/
theorem exists_smaller_pocket (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) {z y : N} {s σ : ℝ}
    {R : Set N} (hR : F.IsPocket φ z s σ R) (hyR : y ∈ R) (hyS : y ∈ discSet P F.core F.disc) :
    ∃ s' σ' R', F.IsPocket φ y s' σ' R' ∧ R' ⊆ R ∧ F.openPiece φ y ⊆ R ∧
      {C ∈ F.openPiece φ '' (discSet P F.core F.disc ∩ P.openCut φ) | C ⊆ R'}.ncard <
        {C ∈ F.openPiece φ '' (discSet P F.core F.disc ∩ P.openCut φ) | C ⊆ R}.ncard := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨hyU, hyK⟩ := hR.subset hyR
  have hyT : y ∈ discSet P F.core F.disc ∩ P.openCut φ := ⟨hyS, hyU⟩
  set K := F.openPiece φ z
  set K' := F.openPiece φ y
  have hKK' : Disjoint K' K := disjoint_left.2 fun v hv hv' => hyK <| by
    rw [show K = F.openPiece φ v from (openPiece_eq hv').symm, openPiece_eq hv]
    exact mem_openPiece hyT
  have hK'R : K' ⊆ R := hR.subset_of_isPreconnected hφc (F.isPreconnected_openPiece φ y)
    (fun v hv => (F.openPiece_subset φ y hv).2) hKK' ⟨y, mem_openPiece hyT, hyR⟩
  have hfree : ∀ i, Disjoint K' {v | F.core i v = 0} := fun i =>
    (hR.disjoint_core hφ hpos i).mono hK'R fun v (hv : F.core i v = 0) => hv.ge
  have hcross : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ K', P.cutHeight φ δ v = 0 → P.cutSign φ v ≠ 0 :=
    ((hR.eventually_cutSign_pos hφ hpos).mono fun δ hδ v hv h0 e => by
      simpa [e] using hδ v (hK'R hv) h0).frequently
  obtain ⟨s', σ', R', hR'⟩ := hpos.exists_pocket hφ hN hm hE hchild hyT hfree hcross
  have hsub : R' ⊆ R := hR.pocket_subset hφ hpos hchild hR' hyR
  refine ⟨s', σ', R', hR', hsub, hK'R, ncard_lt_ncard ⟨fun D hD => ⟨hD.1, hD.2.trans hsub⟩,
    fun hle => ?_⟩ ((hpos.finite_pieces hφ).subset (sep_subset _ _))⟩
  exact (hR'.subset ((hle ⟨mem_image_of_mem _ hyT, hK'R⟩).2 (mem_openPiece hyT))).2
    (mem_openPiece hyT)

/-- Every pocket holds one without discs, whose piece is its own piece or lies in it. -/
theorem exists_minimal_pocket (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty) {z : N} {s σ : ℝ}
    {R : Set N} (hR : F.IsPocket φ z s σ R) :
    ∃ y s' σ' R', F.IsPocket φ y s' σ' R' ∧ Disjoint R' (discSet P F.core F.disc) ∧ R' ⊆ R ∧
      (y = z ∨ F.openPiece φ y ⊆ R) := by
  set T := discSet P F.core F.disc ∩ P.openCut φ
  let pieces : Set N → Set (Set N) := fun R => {C ∈ F.openPiece φ '' T | C ⊆ R}
  suffices key : ∀ (n : ℕ) z s σ R, F.IsPocket φ z s σ R → (pieces R).ncard = n →
      ∃ y s' σ' R', F.IsPocket φ y s' σ' R' ∧ Disjoint R' (discSet P F.core F.disc) ∧ R' ⊆ R ∧
        (y = z ∨ F.openPiece φ y ⊆ R) from key _ z s σ R hR rfl
  clear! z s σ R
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z s σ R hR hn
  by_cases hd : Disjoint R (discSet P F.core F.disc)
  · exact ⟨z, s, σ, R, hR, hd, subset_rfl, .inl rfl⟩
  obtain ⟨y, hyR, hyS⟩ := not_disjoint_iff.1 hd
  obtain ⟨s', σ', R', hR', hsub, hK'R, hlt⟩ :=
    hpos.exists_smaller_pocket hφ hN hm hE hchild hR hyR hyS
  obtain ⟨y', s'', σ'', R'', hR'', hd'', hsub'', hy'⟩ :=
    ih _ (hn ▸ hlt) y s' σ' R' hR' rfl
  refine ⟨y', s'', σ'', R'', hR'', hd'', hsub''.trans hsub, .inr ?_⟩
  rcases hy' with rfl | hy'
  exacts [hK'R, hy'.trans hsub]

/-- If the frame is not in position, some pocket meets no disc. -/
theorem exists_pocket_disjoint_discSet (hN : IsOrientableManifold 3 N) (hm : P.MeetsEdge φ)
    (hE : IsConnected P.edge)
    (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
    (hnot : ¬ F.IsPositioned φ) :
    ∃ z s σ R, F.IsPocket φ z s σ R ∧ Disjoint R (discSet P F.core F.disc) := by
  obtain ⟨z, hz, hfree, hcross⟩ := hpos.exists_free_piece hφ hnot
  obtain ⟨s, σ, R, hR⟩ := hpos.exists_pocket hφ hN hm hE hchild hz hfree hcross
  obtain ⟨y, s', σ', R', h, hd, -⟩ := hpos.exists_minimal_pocket hφ hN hm hE hchild hR
  exact ⟨y, s', σ', R', h, hd⟩

end Frame.IsTransversal

end Canon.Sutured

end
