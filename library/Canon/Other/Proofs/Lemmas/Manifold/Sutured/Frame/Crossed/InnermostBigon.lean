import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.DiscChords
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.CleanEnds
import Canon.Other.Proofs.Lemmas.Topology.Plane.InnermostLeaf

/-!
# An innermost bigon of the discs in a bigon of the edge

A bigon of the edge off the sutures and the cores, with its upper side in the discs, which come to
that side only along it, and the sheet in it just the lower side, holds one that meets the discs in
its upper side alone: an innermost chord of the discs cuts it off.

## Main results

* `Canon.Sutured.Frame.IsTransversal.exists_innermost_bigon`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P}

/-- A component of the discs on a disc of the edge off the sutures and cores that avoids the upper
half circle is a chord with both ends inside the lower one, if that lies on the sheet. -/
private theorem exists_edge_chord (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x)) {g : ℂ → N} (hg : IsDiscMap g)
    (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0) (hφ : P.IsSheet φ)
    (hsheet : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1})) {x : N}
    (hx : x ∈ g '' closedBall 0 1 ∩ discSet P F.core F.disc)
    (hdA : Disjoint (connectedComponentIn (g '' closedBall 0 1 ∩ discSet P F.core F.disc) x)
      (g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im})) :
    ∃ v : ℝ → ℂ, IsDiscArc v ∧ (v 0).im < 0 ∧ (v 1).im < 0 ∧ g '' (v '' Icc 0 1) =
      connectedComponentIn (g '' closedBall 0 1 ∩ discSet P F.core F.disc) x := by
  classical
  set K := g '' closedBall 0 1
  set C := connectedComponentIn (K ∩ discSet P F.core F.disc) x
  set D := connectedComponentIn (discSet P F.core F.disc) x
  have hD : D ∈ F.discs := mem_image_of_mem _ hx.2
  have hCK : C ⊆ K ∩ discSet P F.core F.disc := connectedComponentIn_subset _ _
  have hCD : C ⊆ D := connectedComponentIn_mono _ inter_subset_right
  obtain ⟨d, hd, hdD, hrim⟩ := F.exists_param_rim hD
  have hdn : ∀ z : ℂ, ‖z‖ = 1 → d z ∈ D := fun z hz =>
    hdD ▸ mem_image_of_mem d (mem_closedBall_zero_iff.2 hz.le)
  set E := invFunOn d (closedBall (0 : ℂ) 1)
  have hin : ∀ y ∈ C, y ∈ d '' closedBall 0 1 := fun y hy => hdD.ge (hCD hy)
  have hdE : ∀ y ∈ C, d (E y) = y := fun y hy => invFunOn_eq (hin y hy)
  have hEn : ∀ y ∈ C, ‖E y‖ = 1 := fun y hy =>
    (hrim _ (mem_closedBall_zero_iff.1 (invFunOn_mem (hin y hy)))).2
      (.inl (by rw [hdE y hy]; exact (hedge (hCK hy).1).1))
  -- the component is not the whole rim of the disc
  obtain ⟨z₀, hz₀, hz₀C⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ z ∉ E '' C := by
    by_contra! hall
    have hrimC : ∀ y ∈ D, P.height y = 0 ∨ (∃ i, F.core i y = 0) → y ∈ C := fun y hy hy' => by
      obtain ⟨z, hz, rfl⟩ := hdD.ge hy
      obtain ⟨y', hy'C, he⟩ := hall z ((hrim z (mem_closedBall_zero_iff.1 hz)).2 hy')
      rw [← he, hdE y' hy'C]
      exact hy'C
    have h2 := F.two_le_crossings x hx.2 fun i => disjoint_left.2 fun y hy hi =>
      (hneg y (hCK (hrimC y hy (.inr ⟨i, hi⟩))).1 i).ne hi
    have hno : D ∩ P.sutures = ∅ := eq_empty_iff_forall_notMem.2 fun y hy =>
      (hedge (hCK (hrimC y hy.1 (.inl hy.2.1))).1).2 hy.2
    rw [hno, ncard_empty] at h2
    omega
  obtain ⟨w₀, -, hw₀⟩ := exists_anglePoint_eq 0 hz₀
  have hEc : ContinuousOn E C :=
    (continuousOn_invFunOn (isCompact_closedBall _ _) hd.continuousOn hd.injOn).mono hin
  have hCc : IsCompact C := (hg.isCompact_image.inter_right F.isCompact_discSet.isClosed
    ).of_isClosed_subset (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      (hg.isCompact_image.isClosed.inter F.isCompact_discSet.isClosed) _) hCK
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hECn : ∀ z ∈ E '' C, ‖z‖ = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hEn y hy
  obtain ⟨a, b, hwa, hab, hbw, hEC⟩ : ∃ a b, w₀ < a ∧ a ≤ b ∧ b < w₀ + 2 * Real.pi ∧
      E '' C = anglePoint '' Icc a b := by
    by_cases hnt : (E '' C).Nontrivial
    · obtain ⟨a, b, h1, h2, h3, h4⟩ := exists_Icc_image_anglePoint (hCc.image_of_continuousOn hEc)
        (isPreconnected_connectedComponentIn.image _ hEc) hnt hECn (hw₀ ▸ hz₀C)
      exact ⟨a, b, h1, h2.le, h3, h4⟩
    · obtain ⟨t, ht, hte⟩ := exists_anglePoint_eq w₀ (hEn x hxC)
      refine ⟨t, t, ht.1.lt_of_ne fun e => hz₀C ⟨x, hxC, by rw [← hte, ← e, hw₀]⟩, le_rfl, ht.2,
        Subset.antisymm (fun z hz => ?_) ?_⟩
      · exact ⟨t, left_mem_Icc.2 le_rfl,
          hte.trans ((not_nontrivial_iff.1 hnt) (mem_image_of_mem E hxC) hz)⟩
      · rintro _ ⟨r, hr, rfl⟩
        obtain rfl : r = t := le_antisymm hr.2 hr.1
        exact ⟨x, hxC, hte.symm⟩
  set γ : ℝ → N := fun r => d (anglePoint r)
  have hγD : ∀ r, γ r ∈ D := fun r => hdn _ (norm_anglePoint r)
  have hγc : Continuous γ := hd.continuousOn.comp_continuous continuous_anglePoint fun r =>
    mem_closedBall_zero_iff.2 (norm_anglePoint r).le
  have hγC : C = γ '' Icc a b := by
    rw [show γ '' Icc a b = d '' (anglePoint '' Icc a b) from image_comp d anglePoint _, ← hEC,
      ← image_comp]
    exact ((image_congr fun y hy => hdE y hy).trans (image_id C)).symm
  have hwin : InjOn γ (Ioo w₀ (w₀ + 2 * Real.pi)) := fun r hr r' hr' e => by
    refine injOn_anglePoint (w := w₀) (a := min r r') (b := max r r') (lt_min hr.1 hr'.1)
      (max_le hr.2.le hr'.2.le) ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩ ?_
    exact hd.injOn (mem_closedBall_zero_iff.2 (norm_anglePoint r).le)
      (mem_closedBall_zero_iff.2 (norm_anglePoint r').le) e
  have hIcc : Icc a b ⊆ Ioo w₀ (w₀ + 2 * Real.pi) := fun r hr =>
    ⟨hwa.trans_le hr.1, hr.2.trans_lt hbw⟩
  have hmem : ∀ r ∈ Icc a b, γ r ∈ C := fun r hr => hγC ▸ mem_image_of_mem γ hr
  have hback : ∀ r ∈ Ioo w₀ (w₀ + 2 * Real.pi), γ r ∈ C → r ∈ Icc a b := fun r hr hrC => by
    obtain ⟨r', hr', e⟩ := hγC.le hrC
    exact hwin (hIcc hr') hr e ▸ hr'
  -- segments of the rim inside stay in the component
  have hseg : ∀ t ∈ Icc a b, ∀ I : Set ℝ, IsPreconnected I → t ∈ I → MapsTo γ I K →
      MapsTo γ I C := fun t ht I hI htI hIK r hr => by
    rw [show C = connectedComponentIn (K ∩ discSet P F.core F.disc) (γ t) from
      connectedComponentIn_eq (hmem t ht)]
    exact (hI.image γ hγc.continuousOn).subset_connectedComponentIn (mem_image_of_mem γ htI)
      (image_subset_iff.2 fun r hr => show γ r ∈ K ∩ discSet P F.core F.disc from
        ⟨hIK hr, F.subset_discSet hD (hγD r)⟩)
      (mem_image_of_mem γ hr)
  -- the edge as a surface
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have hZ : HasPlaneCharts {y : N // P.height y = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  have hgE : ∀ v ∈ closedBall (0 : ℂ) 1, P.height (g v) = 0 := fun v hv =>
    (hedge (mem_image_of_mem g hv)).1
  let gZ : ℂ → {y : N // P.height y = 0} := fun v =>
    if hv : v ∈ closedBall (0 : ℂ) 1 then ⟨g v, hgE v hv⟩
    else ⟨g 0, hgE 0 (mem_closedBall_self zero_le_one)⟩
  have hgv : ∀ v ∈ closedBall (0 : ℂ) 1, (gZ v : N) = g v := fun v hv => by
    simp only [gZ, dif_pos hv]
  have hgZ : IsDiscMap gZ :=
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.continuousOn.congr hgv),
      fun v hv u hu h' => hg.injOn hv hu (by rw [← hgv v hv, ← hgv u hu, h'])⟩
  have hGK : ∀ (u : {y : N // P.height y = 0}), u ∈ gZ '' closedBall 0 1 → (u : N) ∈ K := by
    rintro _ ⟨v, hv, rfl⟩
    exact hgv v hv ▸ mem_image_of_mem g hv
  -- near a point of the component the rim runs in the edge
  have hnear : ∀ t ∈ Icc a b, ∀ᶠ r in 𝓝 t, r ∈ Ioo w₀ (w₀ + 2 * Real.pi) ∧ P.height (γ r) = 0 :=
    fun t ht => by
      have hev : ∀ᶠ y in 𝓝 (γ t), ∀ i, F.core i y < 0 := eventually_all.2 fun i =>
        (F.continuous_core i).continuousAt.eventually_lt continuousAt_const
          (hneg _ (hCK (hmem t ht)).1 i)
      filter_upwards [isOpen_Ioo.mem_nhds (hIcc ht), hγc.continuousAt.eventually hev] with r hr hr'
      exact ⟨hr, ((hrim _ (norm_anglePoint r).le).1 (norm_anglePoint r)).resolve_right
        fun ⟨i, hi⟩ => (hr' i).ne hi⟩
  have hball : ∀ t ∈ Icc a b, γ t ∈ g '' ball 0 1 → t ∈ Ioo a b := fun t ht ⟨v, hv, hvt⟩ => by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hgZ.isOpen_image_ball hZ)
    have hvc := ball_subset_closedBall hv
    have htO : γ t ∈ O := by
      have := hOe.ge (mem_image_of_mem gZ hv)
      rwa [mem_preimage, hgv v hvc, hvt] at this
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1
      ((hnear t ht).and (hγc.continuousAt.eventually (hO.mem_nhds htO)))
    set I := Metric.ball t ε
    have hIK : MapsTo γ I K := fun r hr => by
      obtain ⟨⟨-, h0⟩, hrO⟩ := hsub hr
      exact hGK ⟨γ r, h0⟩ (image_mono ball_subset_closedBall
        (hOe.le (show (⟨γ r, h0⟩ : {y : N // P.height y = 0}) ∈ Subtype.val ⁻¹' O from hrO)))
    have hI : ∀ r ∈ I, r ∈ Icc a b := fun r hr => hback r (hsub hr).1.1
      (hseg t ht I (convex_ball t ε).isPreconnected (mem_ball_self hε) hIK hr)
    have h1 := (hI (t - ε / 2) (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).1
    have h2 := (hI (t + ε / 2) (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)).2
    exact ⟨by linarith, by linarith⟩
  -- where the rim crosses the lower side
  have hlow : ∀ t ∈ Icc a b, γ t ∈ g '' {w | ‖w‖ = 1 ∧ w.im < 0} → t ∉ Ioo a b ∧ a < b := by
    intro t ht ⟨w, ⟨hw1, hw0⟩, hwt⟩
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw1.le
    have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
      Complex.imCLM.contMDiff.comp F.contMDiff
    have hw1' : φ (γ t) = 1 := hwt ▸ hsheet ⟨hw1, hw0.le⟩
    have hwd : F.disc (γ t) = 1 := (F.subset_discSet hD (hγD t)).2
    have hqp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => ((F.disc y).im, (φ y).im) :=
      hd'.prodMk_space hφ.contMDiff_im
    set z : {y : N // P.height y = 0} := ⟨γ t, (hnear t ht).self_of_nhds.2⟩
    have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (F.disc y).im, (φ y).im)) (γ t)) := fun p => by
      obtain ⟨c₁, c₂, c₃⟩ := (show ℝ × ℝ × ℝ from p)
      have e₀ := P.isCompactSide.contMDiff.mdifferentiableAt (n := ∞) (x := γ t) (by simp)
      have e₁ := hd'.mdifferentiableAt (x := γ t) (by simp)
      have e₂ := hφ.contMDiff_im.mdifferentiableAt (n := ∞) (x := γ t) (by simp)
      obtain ⟨v, h₀, h₂, h₁⟩ := exists_mfderiv_triple e₀ e₂ e₁
        (htre _ (hCK (hmem t ht)).2 z.2 hw1') c₁ c₃ c₂
      exact ⟨v, (mfderiv_pair_apply e₀ (e₁.prodMk_space e₂) v).trans
        (Prod.ext h₀ ((mfderiv_pair_apply e₁ e₂ v).trans (Prod.ext h₁ h₂)))⟩
    obtain ⟨c, -, hzc, -, hc0, hc⟩ := exists_chart_axes_of_surjective (hqp.comp hι.contMDiff)
      (z := z) (show ((F.disc (γ t)).im, (φ (γ t)).im) = 0 by simp [hw1', hwd])
      ((hι.surjective_mfderiv_comp_iff (z := z)
        ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) (fun u => u.2)
        (P.isCompactSide.regular _ z.2) ((hqp _).mdifferentiableAt (by simp))).2 hs)
      isOpen_univ (mem_univ _)
    have hgw : gZ w = z := Subtype.ext ((hgv w hwc).trans hwt)
    obtain ⟨K₀, hK₀, hzK, hKc, s, hs0, hins, hout⟩ := exists_sides_of_rim_axis hZ hgZ hw1
      (hgw ▸ hzc) (hgw ▸ hc0) (by
        filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hw0)]
          with v hv hvi hvc
        have hv1 : φ (g v) = 1 := hsheet ⟨mem_sphere_zero_iff_norm.1 hv, hvi.le⟩
        rw [(hc _ hvc).2]
        show (φ (gZ v : N)).im = 0
        rw [hgv v (sphere_subset_closedBall hv), hv1, Complex.one_im])
    rw [hgw] at hzK
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hK₀
    obtain ⟨ε₀, hε₀, hsub⟩ := Metric.eventually_nhds_iff.1
      ((hnear t ht).and (hγc.continuousAt.eventually (hO.mem_nhds (hOe.ge hzK))))
    set ψ : ℝ → ℝ := fun r => s * (φ (γ r)).im
    have hψc : Continuous ψ := continuous_const.mul (Complex.continuous_im.comp
      (hφ.contMDiff.continuous.comp hγc))
    set ε := ε₀ / 2
    have hε : 0 < ε := half_pos hε₀
    have hεr : ∀ r ∈ Icc (t - ε) (t + ε), dist r t < ε₀ := fun r hr => by
      rw [Real.dist_eq]
      exact (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩ : |r - t| ≤ ε).trans_lt
        (half_lt_self hε₀)
    have hcoord : ∀ r ∈ Icc (t - ε) (t + ε), ∀ h0 : P.height (γ r) = 0,
        (⟨γ r, h0⟩ : {y : N // P.height y = 0}) ∈ K₀ ∧ c ⟨γ r, h0⟩ 1 = 0 ∧
          s * c ⟨γ r, h0⟩ 0 = ψ r := fun r hr h0 => by
      have hrK : (⟨γ r, h0⟩ : {y : N // P.height y = 0}) ∈ K₀ :=
        hOe.le (show γ r ∈ O from (hsub (hεr r hr)).2)
      refine ⟨hrK, ?_, by rw [(hc _ (hKc hrK)).2]; rfl⟩
      rw [(hc _ (hKc hrK)).1]
      show (F.disc (γ r)).im = 0
      rw [show F.disc (γ r) = 1 from (F.subset_discSet hD (hγD r)).2, Complex.one_im]
    have hψi : InjOn ψ (Icc (t - ε) (t + ε)) := fun r hr r' hr' e => by
      obtain ⟨⟨hrw, h0⟩, -⟩ := hsub (hεr r hr)
      obtain ⟨⟨hrw', h0'⟩, -⟩ := hsub (hεr r' hr')
      obtain ⟨hk, h1, h2⟩ := hcoord r hr h0
      obtain ⟨hk', h1', h2'⟩ := hcoord r' hr' h0'
      refine hwin hrw hrw' (congrArg Subtype.val (c.injOn (hKc hk) (hKc hk') ?_))
      ext i
      fin_cases i
      · exact mul_left_cancel₀ hs0 (h2.trans (e.trans h2'.symm))
      · exact h1.trans h1'.symm
    have hψt : ψ t = 0 := by simp [ψ, hw1']
    have hneg' : ∀ r ∈ Icc (t - ε) (t + ε), ψ r < 0 → γ r ∉ K := fun r hr hr0 hrK => by
      obtain ⟨⟨-, h0⟩, -⟩ := hsub (hεr r hr)
      obtain ⟨hk, -, h2⟩ := hcoord r hr h0
      obtain ⟨v, hv, hvr⟩ := hrK
      exact hout _ hk (h2.symm ▸ hr0) ⟨v, hv, Subtype.ext ((hgv v hv).trans hvr)⟩
    have hpos' : ∀ r ∈ Icc (t - ε) (t + ε), 0 ≤ ψ r → γ r ∈ K := fun r hr hr0 => by
      rcases hr0.eq_or_lt with he | hlt
      · rw [hψi hr ⟨by linarith, by linarith⟩ (he.symm.trans hψt.symm)]
        exact (hCK (hmem t ht)).1
      obtain ⟨⟨-, h0⟩, -⟩ := hsub (hεr r hr)
      obtain ⟨hk, -, h2⟩ := hcoord r hr h0
      exact hGK ⟨γ r, h0⟩ (image_mono ball_subset_closedBall (hins _ hk (h2.symm ▸ hlt)))
    obtain ⟨σ, hσ, hσp, hσn⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (∀ r ∈ Icc (t - ε) (t + ε), 0 ≤ σ * (r - t) → 0 ≤ ψ r) ∧
        ∀ r ∈ Icc (t - ε) (t + ε), σ * (r - t) < 0 → ψ r < 0 := by
      have htI : t ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
      rcases hψc.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) hψi with hmo | hmo
      · refine ⟨1, .inl rfl, fun r hr h' => ?_, fun r hr h' => ?_⟩
        · exact hψt ▸ (hmo.le_iff_le htI hr).2 (by linarith)
        · exact hψt ▸ hmo hr htI (by linarith)
      · refine ⟨-1, .inr rfl, fun r hr h' => ?_, fun r hr h' => ?_⟩
        · exact hψt ▸ (hmo.le_iff_ge htI hr).2 (by linarith)
        · exact hψt ▸ hmo htI hr (by linarith)
    refine ⟨fun hti => ?_, lt_of_not_ge fun hba => ?_⟩
    · obtain ⟨δ, hδ, hδe, hδa, hδb⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ a ≤ t - δ ∧ t + δ ≤ b := by
        refine ⟨min ε (min (t - a) (b - t)), lt_min hε (lt_min (by linarith [hti.1])
          (by linarith [hti.2])), min_le_left _ _, ?_, ?_⟩
        · linarith [(min_le_right ε (min (t - a) (b - t))).trans (min_le_left _ _)]
        · linarith [(min_le_right ε (min (t - a) (b - t))).trans (min_le_right _ _)]
      rcases hσ with rfl | rfl
      · exact hneg' (t - δ) ⟨by linarith, by linarith⟩ (hσn _ ⟨by linarith, by linarith⟩
          (by linarith)) (hCK (hmem _ ⟨hδa, by linarith⟩)).1
      · exact hneg' (t + δ) ⟨by linarith, by linarith⟩ (hσn _ ⟨by linarith, by linarith⟩
          (by linarith)) (hCK (hmem _ ⟨by linarith, hδb⟩)).1
    · obtain rfl : a = b := le_antisymm hab hba
      have hta : t = a := le_antisymm ht.2 ht.1
      have hI : ∀ r ∈ Icc (t - ε) (t + ε), 0 ≤ σ * (r - t) → r = a := fun r hr hr0 => by
        have hm : MapsTo γ (uIcc t r) K := fun v hv => by
          rcases hσ with rfl | rfl
          · rw [uIcc_of_le (by linarith)] at hv
            exact hpos' v ⟨by linarith [hv.1], hv.2.trans hr.2⟩
              (hσp v ⟨by linarith [hv.1], hv.2.trans hr.2⟩ (by linarith [hv.1]))
          · rw [uIcc_of_ge (by linarith)] at hv
            exact hpos' v ⟨hr.1.trans hv.1, by linarith [hv.2]⟩
              (hσp v ⟨hr.1.trans hv.1, by linarith [hv.2]⟩ (by linarith [hv.2]))
        have h' := hback r (hsub (hεr r hr)).1.1
          (hseg t ht _ isPreconnected_uIcc left_mem_uIcc hm right_mem_uIcc)
        exact le_antisymm h'.2 h'.1
      rcases hσ with rfl | rfl
      · linarith [hI (t + ε) ⟨by linarith, le_rfl⟩ (by linarith)]
      · linarith [hI (t - ε) ⟨le_rfl, by linarith⟩ (by linarith)]
  -- so the component is a chord
  have hwhere : ∀ t ∈ Icc a b, γ t ∈ g '' ball 0 1 ∨ γ t ∈ g '' {w | ‖w‖ = 1 ∧ w.im < 0} :=
    fun t ht => by
      obtain ⟨w, hw, hwt⟩ := (hCK (hmem t ht)).1
      rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h' | h'
      · exact .inl ⟨w, mem_ball_zero_iff.2 h', hwt⟩
      · exact .inr ⟨w, ⟨h', lt_of_not_ge fun h'' =>
          disjoint_left.1 hdA (hmem t ht) ⟨w, ⟨h', h''⟩, hwt⟩⟩, hwt⟩
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  have hae : γ a ∈ g '' {w | ‖w‖ = 1 ∧ w.im < 0} :=
    (hwhere a haI).resolve_left fun h' => lt_irrefl a (hball a haI h').1
  have hbe : γ b ∈ g '' {w | ‖w‖ = 1 ∧ w.im < 0} :=
    (hwhere b hbI).resolve_left fun h' => lt_irrefl b (hball b hbI h').2
  have hlt : a < b := (hlow a haI hae).2
  set v : ℝ → ℂ := fun r => invFunOn g (closedBall 0 1) (γ (a + r * (b - a)))
  have hr : ∀ r ∈ Icc (0 : ℝ) 1, a + r * (b - a) ∈ Icc a b := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hgvr : ∀ r ∈ Icc (0 : ℝ) 1, g (v r) = γ (a + r * (b - a)) := fun r h' =>
    invFunOn_eq (hCK (hmem _ (hr r h'))).1
  have hend : ∀ y, y ∈ g '' {w | ‖w‖ = 1 ∧ w.im < 0} →
      ‖invFunOn g (closedBall 0 1) y‖ = 1 ∧ (invFunOn g (closedBall 0 1) y).im < 0 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hg.injOn.leftInvOn_invFunOn (mem_closedBall_zero_iff.2 hw.1.le)]
    exact hw
  have hv0 : v 0 = invFunOn g (closedBall 0 1) (γ a) := by simp [v]
  have hv1 : v 1 = invFunOn g (closedBall 0 1) (γ b) := by simp [v]
  refine ⟨v, ⟨?_, fun r h₁ r' h₂ e => ?_, hv0 ▸ (hend _ hae).1, hv1 ▸ (hend _ hbe).1,
    fun r hri => ?_⟩, hv0 ▸ (hend _ hae).2, hv1 ▸ (hend _ hbe).2, ?_⟩
  · exact (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn).comp
      (hγc.comp (by fun_prop)).continuousOn fun r h' => (hCK (hmem _ (hr r h'))).1
  · have e' := congrArg g e
    rw [hgvr r h₁, hgvr r' h₂] at e'
    exact mul_right_cancel₀ (sub_ne_zero.2 hlt.ne')
      (add_left_cancel (hwin (hIcc (hr r h₁)) (hIcc (hr r' h₂)) e'))
  · have hti : a + r * (b - a) ∈ Ioo a b := ⟨by nlinarith [hri.1], by nlinarith [hri.2]⟩
    obtain ⟨w, hw, hwt⟩ := (hwhere _ (Ioo_subset_Icc_self hti)).resolve_right
      fun h' => (hlow _ (Ioo_subset_Icc_self hti) h').1 hti
    show invFunOn g (closedBall 0 1) (γ (a + r * (b - a))) ∈ ball (0 : ℂ) 1
    rw [← hwt, hg.injOn.leftInvOn_invFunOn (ball_subset_closedBall hw)]
    exact hw
  · rw [hγC, ← image_comp]
    refine Subset.antisymm (image_subset_iff.2 fun r h' => ?_) ?_
    · show g (v r) ∈ γ '' Icc a b
      exact hgvr r h' ▸ mem_image_of_mem γ (hr r h')
    · rintro _ ⟨t, ht, rfl⟩
      have h' : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [ht.2])⟩
      refine ⟨_, h', (hgvr _ h').trans ?_⟩
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne'), add_sub_cancel]

/-- In a bigon of the edge, which the sheet meets in its lower side and the discs in its upper one
and in what stays apart from that, lies one clean of the discs. -/
theorem IsTransversal.exists_innermost_bigon (hpos : F.IsTransversal φ) (hφ : P.IsSheet φ)
    {g : ℂ → N} (hg : IsDiscMap g) (hedge : g '' closedBall 0 1 ⊆ P.edge \ P.sutures)
    (hneg : ∀ x ∈ g '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hup : g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ discSet P F.core F.disc)
    (hlow : MapsTo g {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}))
    (hsheet : g '' closedBall 0 1 ∩ φ ⁻¹' {1} ⊆ g '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0})
    (hopen : ∀ y ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}, ∀ᶠ v in 𝓝 y,
      v ∈ g '' closedBall 0 1 ∩ discSet P F.core F.disc →
        v ∈ g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}) :
    ∃ f : ℂ → N, IsDiscMap f ∧ f '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∧
      f '' closedBall 0 1 ∩ discSet P F.core F.disc = f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∧
      MapsTo f {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}) ∧
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {f 1, f (-1)} := by
  classical
  have hup_sub : {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ⊆ closedBall (0 : ℂ) 1 := fun w hw =>
    mem_closedBall_zero_iff.2 hw.1.le
  -- the sheet meets the upper side of such a bigon at the ends
  have hends : ∀ f : ℂ → N, IsDiscMap f → MapsTo f {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}) →
      f '' closedBall 0 1 ∩ φ ⁻¹' {1} ⊆ f '' {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} →
      f '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im} ∩ φ ⁻¹' {1} = {f 1, f (-1)} := by
    intro f hf hfl hfs
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, h1⟩
      obtain ⟨v, hv, e⟩ := hfs ⟨mem_image_of_mem f (hup_sub hw), h1⟩
      obtain rfl := hf.injOn (mem_closedBall_zero_iff.2 hv.1.le) (hup_sub hw) e
      have hre : v.re = 1 ∨ v.re = -1 := by
        have := Complex.normSq_eq_norm_sq v
        rw [hw.1, Complex.normSq_apply, le_antisymm hv.2 hw.2] at this
        exact mul_self_eq_one_iff.1 (by simpa using this)
      rcases hre with e' | e'
      · exact .inl (congrArg f (Complex.ext e' (le_antisymm hv.2 hw.2)))
      · exact .inr (congrArg f (Complex.ext (by simpa using e')
          (by simpa using le_antisymm hv.2 hw.2)))
    · rintro y (rfl | rfl)
      exacts [⟨mem_image_of_mem f (by simp), hfl (by simp)⟩,
        ⟨mem_image_of_mem f (by simp), hfl (by simp)⟩]
  set K := g '' closedBall 0 1
  set A := g '' {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set S := K ∩ discSet P F.core F.disc
  set Z := {x ∈ S | x ∉ A}
  by_cases hZ : S ⊆ A
  · exact ⟨g, hg, subset_rfl, Subset.antisymm hZ fun y hy => ⟨image_mono hup_sub hy, hup hy⟩,
      hlow, hends g hg hlow hsheet⟩
  obtain ⟨x₀, hx₀, hx₀A⟩ := not_subset.1 hZ
  have hAc : IsClosed A := by
    have hc : IsCompact (sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) :=
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    rw [show A = g '' (sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im}) from
      congrArg (g '' ·) (Set.ext fun w => by simp)]
    exact (hc.image_of_continuousOn
      (hg.continuousOn.mono fun w hw => sphere_subset_closedBall hw.1)).isClosed
  have hdis : ∀ x ∈ Z, Disjoint (connectedComponentIn S x) A := fun x hx =>
    disjoint_left.2 fun y hy hyA => by
      obtain ⟨v, hv, hvi, hvA⟩ := isPreconnected_connectedComponentIn
        (interior {v | v ∈ S → v ∈ A}) Aᶜ isOpen_interior hAc.isOpen_compl
        (fun v _ => (em (v ∈ A)).imp (fun h => mem_interior_iff_mem_nhds.2 (hopen v h)) id)
        ⟨y, hy, mem_interior_iff_mem_nhds.2 (hopen y hyA)⟩
        ⟨x, mem_connectedComponentIn hx.1, hx.2⟩
      exact hvA ((show v ∈ S → v ∈ A from interior_subset hvi) (connectedComponentIn_subset _ _ hv))
  have hchord := fun x (hx : x ∈ Z) =>
    exists_edge_chord hpos.transverse_edge hg hedge hneg hφ hlow hx.1 (hdis x hx)
  set 𝒞 := connectedComponentIn S '' Z
  have : Finite 𝒞 := (((F.finite_rim hφ hpos.transverse_edge).image (connectedComponentIn S)).subset
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, hv, hv0, -, hvC⟩ := hchord x hx
      have hy : g (v 0) ∈ connectedComponentIn S x :=
        hvC ▸ mem_image_of_mem g (mem_image_of_mem v (left_mem_Icc.2 zero_le_one))
      have hyS := connectedComponentIn_subset _ _ hy
      exact ⟨g (v 0), ⟨⟨hyS.2, (hedge hyS.1).1⟩, hlow ⟨hv.norm_zero, hv0.le⟩⟩,
        (connectedComponentIn_eq hy).symm⟩)).to_subtype
  have : Nonempty 𝒞 := ⟨⟨_, mem_image_of_mem _ (show x₀ ∈ Z from ⟨hx₀, hx₀A⟩)⟩⟩
  choose x hxZ hxC using fun c : 𝒞 => c.2
  choose v hv hv0 hv1 hvC using fun c : 𝒞 => hchord _ (hxZ c)
  have hd : Pairwise (Disjoint on fun c => v c '' Icc 0 1) := fun c d hcd => disjoint_left.2
    fun w hwc hwd => hcd <| Subtype.ext <| by
      rw [← hxC c, ← hxC d, connectedComponentIn_eq ((hvC c).le (mem_image_of_mem g hwc)),
        connectedComponentIn_eq ((hvC d).le (mem_image_of_mem g hwd))]
  obtain ⟨c, f, hf, hfg, hfu, hfl, hflow, hfchord, -⟩ := hg.exists_innermost_leaf hv hd hv0 hv1
  rw [hvC c] at hfu
  have hfA : ∀ y ∈ f '' closedBall 0 1, y ∉ A := by
    rintro y hy ⟨w, hw, rfl⟩
    obtain ⟨w', hw', he⟩ := hflow (hfl.le
      ⟨hy, mem_image_of_mem g (mem_sphere_zero_iff_norm.2 hw.1)⟩)
    obtain rfl := hg.injOn (mem_closedBall_zero_iff.2 hw'.1.le) (hup_sub hw) he
    exact hw'.2.not_ge hw.2
  have hfl1 : MapsTo f {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0} (φ ⁻¹' {1}) := fun w hw => by
    obtain ⟨w', hw', he⟩ := hflow (mem_image_of_mem f hw)
    exact he ▸ hlow ⟨hw'.1, hw'.2.le⟩
  refine ⟨f, hf, hfg, Subset.antisymm (fun y hy => ?_) (fun y hy => ⟨image_mono hup_sub hy,
    (connectedComponentIn_subset _ _ (hfu.le hy)).2⟩), hfl1, hends f hf hfl1 fun y hy => ?_⟩
  · have hyZ : y ∈ Z := ⟨⟨hfg hy.1, hy.2⟩, hfA y hy.1⟩
    let d : 𝒞 := ⟨_, mem_image_of_mem _ hyZ⟩
    exact hfchord d ⟨hy.1, (hvC d).ge ((hxC d) ▸ mem_connectedComponentIn hyZ.1)⟩
  · refine hfl.le ⟨hy.1, image_mono (fun w hw => ?_) (hsheet ⟨hfg hy.1, hy.2⟩)⟩
    exact mem_sphere_zero_iff_norm.2 hw.1

end Canon.Sutured.Frame

end
