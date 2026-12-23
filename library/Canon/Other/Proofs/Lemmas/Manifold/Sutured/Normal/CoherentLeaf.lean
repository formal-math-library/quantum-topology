import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Leaf

/-!
# Coherent leaves of a normal sheet

A leaf off the rim that runs coherently with the part of the edge it lies in stays out of the band
about the filled sutures, as there the sheet climbs with the suture function. So it is one of the
leaves that normality bounds, and its Euler characteristic is negative.

## Main results

* `Canon.Sutured.Piece.IsNormal.eulerCharacteristic_closure_neg`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- A coherent leaf of a normal sheet has negative Euler characteristic. -/
theorem IsNormal.eulerCharacteristic_closure_neg (hn : P.IsNormal φ) (hφ : Continuous φ) {a : ℝ}
    (ha : a = 1 ∨ a = -1) {L : Set N} (hL : P.IsLeaf φ L) (hside : ∀ y ∈ L, 0 ≤ a * P.sign y)
    (hco : ∀ p ∈ P.rim φ ∩ closure L, ∀ᶠ y in 𝓝[L] p, a * (φ y).im < 0) :
    eulerCharacteristic (closure L) < 0 := by
  obtain ⟨δ, hδ, hδ1, hband, hnorm⟩ := hn
  obtain ⟨x₀, hcomp, hdisj, hne⟩ := hL
  have haa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  set R := {y | P.height y = 0 ∧ 0 ≤ a * P.sign y}
  obtain ⟨hx₀, hLe⟩ : x₀ ∈ R \ P.rim φ ∧ L = connectedComponentIn (R \ P.rim φ) x₀ := by
    have key : ∀ {T : Set N}, x₀ ∈ T \ P.rim φ → L = connectedComponentIn (T \ P.rim φ) x₀ →
        (P.sign x₀ = 0 → False) := fun {T} hx hL' h0 => by
      have hxL : x₀ ∈ L := hL' ▸ mem_connectedComponentIn hx
      have hE : x₀ ∈ P.edge := by
        rcases hcomp with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.1.1
      exact disjoint_left.1 hdisj (subset_closure hxL) ⟨hE, h0⟩
    rcases hcomp with ⟨hx, hL'⟩ | ⟨hx, hL'⟩
    all_goals have hxs := hside x₀ (hL' ▸ mem_connectedComponentIn hx)
    · rcases ha with rfl | rfl
      · rw [show R = P.rPlus by simp [R, rPlus]]
        exact ⟨hx, hL'⟩
      · exact (key hx hL' (le_antisymm (by linarith) hx.1.2)).elim
    · rcases ha with rfl | rfl
      · exact (key hx hL' (le_antisymm hx.1.2 (by linarith))).elim
      · rw [show R = P.rMinus by simp [R, rMinus]]
        exact ⟨hx, hL'⟩
  have hLsub : L ⊆ R \ P.rim φ := hLe ▸ connectedComponentIn_subset _ _
  have hR : closure L ⊆ R := closure_minimal (hLsub.trans sdiff_subset)
    ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul P.continuous_sign)))
  have hpos : ∀ y ∈ closure L, 0 < a * P.sign y := fun y hy => (hR hy).2.lt_of_ne fun h =>
    disjoint_left.1 hdisj hy ⟨(hR hy).1, (mul_eq_zero.1 h.symm).resolve_left
      (by rcases ha with rfl | rfl <;> norm_num)⟩
  -- off the rim the leaf is open and closed
  have hclosed : ∀ q ∈ closure L, q ∉ P.rim φ → q ∈ L := fun q hq hqr => by
    have hqR : q ∈ R \ P.rim φ := ⟨hR hq, hqr⟩
    rw [hLe] at hq ⊢
    exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hq subset_closure)).subset_connectedComponentIn
      (mem_insert_of_mem _ (mem_connectedComponentIn hx₀))
      (insert_subset hqR (connectedComponentIn_subset _ _)) (mem_insert _ _)
  have hopen : ∀ q ∈ L, ∀ᶠ y in 𝓝[P.edge] q, y ∈ L := fun q hq => by
    have := P.hasPlaneCharts_edge.locallyPathConnectedSpace
    obtain ⟨hqR, hqr⟩ := hLsub hq
    set W : Set P.edge := {y | 0 < a * P.sign y.1 ∧ φ y.1 ≠ 1}
    have hW : IsOpen W :=
      ((isOpen_lt continuous_const (continuous_const.mul P.continuous_sign)).inter
        (isOpen_compl_singleton.preimage hφ)).preimage continuous_subtype_val
    set q' : P.edge := ⟨q, hqR.1⟩
    have hqW : q' ∈ W := ⟨hpos q (subset_closure hq), fun h => hqr ⟨hqR.1, h⟩⟩
    have hsub : Subtype.val '' connectedComponentIn W q' ⊆ L := by
      rw [hLe, connectedComponentIn_eq
        (show q ∈ connectedComponentIn (R \ P.rim φ) x₀ from hLe ▸ hq)]
      refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
        ⟨q', mem_connectedComponentIn hqW, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy := connectedComponentIn_subset _ _ hy
      exact ⟨⟨y.2, hy.1.le⟩, fun h => hy.2 h.2⟩
    refine (mem_nhdsWithin_iff_exists_mem_nhds_inter ..).2 ?_
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hW.connectedComponentIn (x := q'))
    exact ⟨O, hO.mem_nhds
        (show q' ∈ Subtype.val ⁻¹' O from hOe.symm ▸ mem_connectedComponentIn hqW),
      fun y hy => hsub ⟨⟨y, hy.2⟩, hOe.subset (show (⟨y, hy.2⟩ : P.edge) ∈ Subtype.val ⁻¹' O
        from hy.1), rfl⟩⟩
  -- it stays out of the band
  have hclear : ∀ y ∈ closure L, y ∉ P.filledBand δ := by
    rintro y hy ⟨x, hx, hyB⟩
    set B₁ := {z ∈ P.edge | |P.sign z| ≤ δ}
    set B := connectedComponentIn B₁ x
    have hB₁ : IsCompact B₁ :=
      P.isCompact_edge.inter_right (isClosed_le P.continuous_sign.abs continuous_const)
    have hBc : IsClosed B := by
      have hxB₁ : x ∈ B₁ := ⟨(P.filled_subset hx).1,
        by rw [show P.sign x = 0 from (P.filled_subset hx).2, abs_zero]; exact hδ.le⟩
      rw [show B = connectedComponentIn B₁ x from rfl, connectedComponentIn_eq_image hxB₁]
      exact hB₁.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    obtain ⟨q, ⟨hqL, hqB⟩, hmin⟩ := ((hB₁.of_isClosed_subset hBc
      (connectedComponentIn_subset _ _)).inter_left isClosed_closure).exists_isMinOn
      (f := fun z => a * P.sign z) ⟨y, hy, hyB⟩
      (continuous_const.mul P.continuous_sign).continuousOn
    have hmin : ∀ z ∈ closure L, z ∈ B → a * P.sign q ≤ a * P.sign z := fun z hz hzB =>
      isMinOn_iff.1 hmin z ⟨hz, hzB⟩
    have hm0 : 0 < a * P.sign q := hpos q hqL
    obtain ⟨hqE, hqδ⟩ : q ∈ P.edge ∧ |P.sign q| ≤ δ := connectedComponentIn_subset B₁ x hqB
    -- the band at the point is a product
    obtain ⟨e, hes, -⟩ := P.exists_band
    set p := e.symm ⟨q, hqE, hqδ.trans hδ1⟩
    have hpq : (e p : N) = q := congrArg Subtype.val (e.apply_symm_apply _)
    have hp2 : (p.2 : ℝ) = P.sign q := by rw [← hpq, hes]
    set K := connectedComponent p.1
    set S : Set N := (fun r => (e r : N)) '' (K ×ˢ {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| ≤ δ})
    have hSB : S ⊆ B := by
      rw [show B = connectedComponentIn B₁ q from connectedComponentIn_eq hqB]
      refine IsPreconnected.subset_connectedComponentIn ?_ ⟨p, ⟨mem_connectedComponent,
        show |(p.2 : ℝ)| ≤ δ by rwa [hp2]⟩, hpq⟩ ?_
      · refine (isPreconnected_connectedComponent.prod ?_).image _
          (continuous_subtype_val.comp e.continuous).continuousOn
        refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
        rw [show Subtype.val '' {t : Icc (-1 : ℝ) 1 | |(t : ℝ)| ≤ δ} = Icc (-δ) δ from Set.ext
          fun r => ⟨by rintro ⟨t, ht, rfl⟩; exact abs_le.1 ht, fun h => ⟨⟨r, by linarith [h.1],
            by linarith [h.2]⟩, abs_le.2 h, rfl⟩⟩]
        exact isPreconnected_Icc
      · rintro _ ⟨r, ⟨-, hr⟩, rfl⟩
        exact ⟨(e r).2.1, by rw [hes]; exact hr⟩
    have him : P.sign q ∈ Icc (-δ) δ := abs_le.1 hqδ
    by_cases hqr : q ∈ P.rim φ
    swap
    · -- from a point of the leaf the suture function falls along the fibre
      set γ : ℝ → N := fun η => (e (p.1, projIcc (-1) 1 (by norm_num) (P.sign q - a * η)) : N)
      have hγ0 : γ 0 = q := by
        simp only [γ, mul_zero, sub_zero]
        rw [← hp2, projIcc_val, hpq]
      have hγc : Continuous γ := continuous_subtype_val.comp (e.continuous.comp
        (continuous_const.prodMk (continuous_projIcc.comp (continuous_const.sub
          (continuous_const.mul continuous_id)))))
      have hγ : Tendsto γ (𝓝[>] 0) (𝓝[P.edge] q) :=
        tendsto_nhdsWithin_iff.2 ⟨hγ0 ▸ (hγc.tendsto 0).mono_left nhdsWithin_le_nhds,
          Eventually.of_forall fun η => (e _).2.1⟩
      obtain ⟨η, hηL, hη⟩ :=
        ((hγ.eventually (hopen q (hclosed q hqL hqr))).and (Ioo_mem_nhdsGT hm0)).exists
      have habs : |P.sign q - a * η| ≤ δ := by
        rw [abs_le]
        rcases ha with rfl | rfl <;> constructor <;> linarith [hη.1, hη.2, him.1, him.2]
      have hproj := projIcc_of_mem (show (-1 : ℝ) ≤ 1 by norm_num)
        (show P.sign q - a * η ∈ Icc (-1 : ℝ) 1 from abs_le.1 (habs.trans hδ1))
      have hsγ : P.sign (γ η) = P.sign q - a * η := by
        simp only [γ, hes, hproj]
      have := hmin (γ η) (subset_closure hηL)
        (hSB ⟨(p.1, projIcc (-1) 1 (by norm_num) (P.sign q - a * η)), ⟨mem_connectedComponent,
          by rw [mem_ofPred_eq, hproj]; exact habs⟩, rfl⟩)
      rw [hsγ, mul_sub, ← mul_assoc, haa, one_mul] at this
      linarith [hη.1]
    -- at a point of the rim the sheet climbs the wrong way
    obtain ⟨θ, hmono, hθc, hθn, hθp, hθ⟩ := hband.1 x hx
    have hθ0 : Circle.exp (θ (P.sign q)) = 1 := by
      ext
      rw [← hθ q hqB, hqr.2, Circle.coe_one]
    have hlt : |P.sign q| < δ := hqδ.lt_of_ne fun h => by
      rcases eq_or_eq_neg_of_abs_eq h with h | h <;> rw [h] at hθ0
      exacts [hθp hθ0, hθn hθ0]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hθ0
    have := P.hasArcs_sutures.locallyConnectedSpace
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (e.isOpenMap _
      ((isOpen_connectedComponent (x := p.1)).prod (isOpen_univ (X := Icc (-1 : ℝ) 1))))
    have hqO : q ∈ O := by
      have : e p ∈ Subtype.val ⁻¹' O :=
        hOe.symm ▸ mem_image_of_mem e ⟨mem_connectedComponent, trivial⟩
      rwa [mem_preimage, hpq] at this
    have hs : Tendsto P.sign (𝓝[L] q) (𝓝[Icc (-δ) δ] P.sign q) := tendsto_nhdsWithin_iff.2
      ⟨(P.continuous_sign.tendsto q).mono_left nhdsWithin_le_nhds,
        nhdsWithin_le_nhds ((P.continuous_sign.tendsto q).eventually
          (Icc_mem_nhds (abs_lt.1 hlt).1 (abs_lt.1 hlt).2))⟩
    have : (𝓝[L] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqL
    obtain ⟨z, hzL, hzO, hzθ, hzs, hzim⟩ := ((eventually_mem_nhdsWithin (a := q) (s := L)).and
      ((show ∀ᶠ z in 𝓝[L] q, z ∈ O from nhdsWithin_le_nhds (hO.mem_nhds hqO)).and
        ((((hθc _ him).tendsto.comp hs).eventually (Metric.ball_mem_nhds _ Real.pi_pos)).and
          ((hs.eventually self_mem_nhdsWithin).and (hco q ⟨hqr, hqL⟩))))).exists
    obtain ⟨r, ⟨hrK, -⟩, hr⟩ := hOe.subset (show (⟨z, (hR (subset_closure hzL)).1,
      (abs_le.2 hzs).trans hδ1⟩ : {x | P.height x = 0 ∧ |P.sign x| ≤ 1}) ∈ Subtype.val ⁻¹' O
        from hzO)
    have hr' : (e r : N) = z := congrArg Subtype.val hr
    have hzB : z ∈ B := hSB ⟨r, ⟨hrK, show |(r.2 : ℝ)| ≤ δ by
      rw [← hes, hr']; exact abs_le.2 hzs⟩, hr'⟩
    have hle := hmin z (subset_closure hzL) hzB
    rw [Function.comp_apply, Real.dist_eq, abs_lt] at hzθ
    have him' : (φ z).im = Real.sin (θ (P.sign z) - θ (P.sign q)) := by
      rw [hθ z hzB, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hn, Real.sin_sub_int_mul_two_pi]
    rw [him'] at hzim
    rcases ha with rfl | rfl
    · have := hmono him hzs (by linarith)
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 this) hzθ.2.le]
    · have := hmono hzs him (by linarith)
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 this) hzθ.1.le]
  -- so it is one of the leaves off the band
  set C := P.rim φ \ P.filledBand δ
  have hx₀L : x₀ ∈ L := hLe ▸ mem_connectedComponentIn hx₀
  have hx₀C : x₀ ∈ R \ C := ⟨hx₀.1, fun h => hx₀.2 h.1⟩
  have hLC : L = connectedComponentIn (R \ C) x₀ := by
    refine Subset.antisymm ((hLe ▸ isPreconnected_connectedComponentIn).subset_connectedComponentIn
      hx₀L (hLsub.trans (sdiff_subset_sdiff_right sdiff_subset))) fun y hy => ?_
    by_contra hyL
    set O := interior {z | z ∈ P.edge → z ∈ L}
    obtain ⟨z, hz, hzO, hzc⟩ := isPreconnected_connectedComponentIn O (closure L)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl (fun z hz => (em (z ∈ closure L)).imp (fun hzc =>
        mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hopen z (hclosed z hzc fun h =>
          (connectedComponentIn_subset _ _ hz).2 ⟨h, hclear z hzc⟩)))) id)
      ⟨x₀, mem_connectedComponentIn hx₀C,
        mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hopen x₀ hx₀L))⟩
      ⟨y, hy, fun hyc => hyL (hclosed y hyc fun h => (connectedComponentIn_subset _ _ hy).2
        ⟨h, hclear y hyc⟩)⟩
    exact hzc (subset_closure (interior_subset hzO (connectedComponentIn_subset _ _ hz).1.1))
  have hfill : P.filled ∩ closure L = ∅ := eq_empty_of_forall_notMem fun z hz =>
    disjoint_left.1 hdisj hz.2 (P.filled_subset hz.1)
  have h := hnorm L x₀ (by
    rcases ha with rfl | rfl
    · left
      rw [show P.rPlus = R by simp [R, rPlus]]
      exact ⟨hx₀C, hLC⟩
    · right
      rw [show P.rMinus = R by simp [R, rMinus]]
      exact ⟨hx₀C, hLC⟩) (hdisj.mono_right sdiff_subset)
    (hne.imp fun z hz => ⟨hz.1, hz.2, hclear z hz.1⟩)
  simp only [hfill, image_empty, ncard_empty, Nat.cast_zero, add_zero] at h
  rcases h with h | ⟨-, ⟨p, hp, hp'⟩, q, hq, hq'⟩
  · exact h
  · rcases ha with rfl | rfl
    · obtain ⟨z, hz, hz'⟩ := (hp'.and_eventually (hco p ⟨hp.1.1, hp.2⟩)).exists
      linarith
    · obtain ⟨z, hz, hz'⟩ := (hq'.and_eventually (hco q ⟨hq.1.1, hq.2⟩)).exists
      linarith

end Canon.Sutured.Piece

end
