import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleSlide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets

/-!
# Flattening a competitor in a handle

A competitor that crosses the core of a handle once is moved by diffeomorphisms that keep the
filling to one of the same Euler characteristic whose zeros in the handle are its middle: first a
flow along the axis makes it flat near the axis, then a flow that keeps the model squeezes the
handle into that neighbourhood.

## Main results

* `Canon.Sutured.IsFilling.isCompetitor_comp`
* `Canon.Sutured.IsHandleChart.exists_flat_competitor`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A profile vanishes from a height below two on. -/
private theorem exists_forall_eq_zero {τ : ℝ → ℝ} (hτ : IsHandleProfile τ) :
    ∃ T ∈ Ioo (1 : ℝ) 2, ∀ t ∈ Ioo (-2 : ℝ) 2, T ≤ |t| → τ t = 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := hτ.exists_ends
  refine ⟨max b (-a), ⟨hb.1.trans_le (le_max_left _ _), max_lt hb.2 (by linarith [ha.1])⟩,
    fun t ht h => (hab t ht).2 ?_⟩
  rcases le_abs.1 h with h' | h'
  · exact .inr ((le_max_left _ _).trans h')
  · exact .inl (by linarith [le_max_right b (-a)])

/-- The handle is squeezed along this field, which keeps the model up to a factor. -/
private def squeezeField (τ : ℝ → ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (-(pushRate τ p) • p.1, -2 * ‖p.1‖ ^ 2 * (p.2 * pushWeight p.2))

private theorem fderiv_handleHeight_squeezeField {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Ioo (-2) 2))
    {p : ℂ × ℝ} (hp : p ∈ handleBox) :
    fderiv ℝ (handleHeight τ) p (squeezeField τ p) = -2 * ‖p.1‖ ^ 2 * handleHeight τ p := by
  have h : inner ℝ p.1 ((squeezeField τ p).1) = -pushRate τ p * ‖p.1‖ ^ 2 := by
    simp only [squeezeField]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [(hasFDerivAt_handleHeight hτ hp).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, h,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [squeezeField, pushRate]
  ring

/-- A function without zeros on an interval has the sign of one of its values. -/
private theorem neg_of_mem_uIcc {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (uIcc a b))
    (h0 : ∀ s ∈ uIcc a b, f s ≠ 0) (ha : f a < 0) : f b < 0 := by
  by_contra! hb
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hc (mem_uIcc_of_le ha.le hb)
  exact h0 s hs hs0

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {a : N} {e : ℂ × ℝ → M} {τ : ℝ → ℝ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A diffeomorphism that keeps the filling moves a competitor to one of the same Euler
characteristic. -/
theorem IsFilling.isCompetitor_comp (hQ : IsFilling ι γ P Q) {g : M → ℝ} (hg : Q.IsCompetitor g)
    (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hh : ∀ y, (0 < Q.height (Φ y) ↔ 0 < Q.height y) ∧ (Q.height (Φ y) = 0 ↔ Q.height y = 0))
    (hs : ∀ y ∈ Q.edge, (0 < Q.sign (Φ y) ↔ 0 < Q.sign y) ∧ (Q.sign (Φ y) = 0 ↔ Q.sign y = 0)) :
    Q.IsCompetitor (g ∘ Φ) ∧
      eulerCharacteristic ↥(Q.side ∩ g ⁻¹' {0}) =
        eulerCharacteristic ↥(Q.side ∩ (g ∘ Φ) ⁻¹' {0}) := by
  have hside : ∀ y, 0 ≤ Q.height (Φ y) ↔ 0 ≤ Q.height y := fun y => by
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt, (hh y).1, eq_comm, (hh y).2, eq_comm]
  have hsame : (Q.comap Φ).HasSameSets Q := by
    refine ⟨Set.ext fun y => (hside y).symm, Set.ext fun y => ?_, Set.ext fun y => ?_, ?_⟩
    · refine ⟨fun h => ⟨(hh y).2.2 h.1, ?_⟩, fun h => ⟨(hh y).2.1 h.1, ?_⟩⟩
      · rcases (show 0 ≤ Q.sign y from h.2).eq_or_lt with h' | h'
        exacts [((hs y h.1).2.2 h'.symm).ge, ((hs y h.1).1.2 h').le]
      · rcases (show 0 ≤ Q.sign (Φ y) from h.2).eq_or_lt with h' | h'
        exacts [((hs y ((hh y).2.1 h.1)).2.1 h'.symm).ge, ((hs y ((hh y).2.1 h.1)).1.1 h').le]
    · refine ⟨fun h => ⟨(hh y).2.2 h.1, ?_⟩, fun h => ⟨(hh y).2.1 h.1, ?_⟩⟩
      · exact not_lt.1 fun h' => (show Q.sign y ≤ 0 from h.2).not_gt ((hs y h.1).1.1 h')
      · exact not_lt.1 fun h' => (show Q.sign (Φ y) ≤ 0 from h.2).not_gt
          ((hs y ((hh y).2.1 h.1)).1.2 h')
    · rw [Piece.comap_filled, hQ.filled, preimage_empty]
  refine ⟨hsame.isCompetitor (hg.comap Φ), (eulerCharacteristic_eq_of_homotopyEquiv
    (Φ.toHomeomorph.subtype fun y => ?_).toHomotopyEquiv).symm⟩
  exact and_congr (hside y).symm Iff.rfl

namespace IsHandleChart

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A competitor that crosses the core once is near the axis positive on one side of a graph over
the disc and negative on the other. -/
private theorem exists_graph (h : IsHandleChart ι γ P Q a e τ) (hQ : IsFilling ι γ P Q)
    {g : M → ℝ} (hg : Q.IsCompetitor g) {l u t₀ T : ℝ}
    (haxis : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight τ (0, t) ↔ t ∈ Icc l u)
    (ht₀ : t₀ ∈ Icc l u) (h0 : g (e (0, t₀)) = 0)
    (huniq : ∀ t ∈ Icc l u, g (e (0, t)) = 0 → t = t₀)
    (hcross : ∀ d, HasDerivAt (fun t => g (e (0, t))) d t₀ → d ≠ 0) (hT : T ∈ Ioo (1 : ℝ) 2) :
    ∃ (U₀ : Set ℂ) (f : ℂ → ℝ), IsOpen U₀ ∧ (0 : ℂ) ∈ U₀ ∧ ContDiffOn ℝ ∞ f U₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        ((0 : ℂ), s * f 0) ∈ {p ∈ handleBox | 0 < handleHeight τ p}) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc (-T) T, 0 ≤ handleHeight τ (z, t) →
        (g (e (z, t)) = 0 ↔ t = f z) ∧ (0 < g (e (z, t)) ↔ f z < t) := by
  obtain ⟨bot, top, -, -, hlev⟩ := h.exists_levels
  obtain ⟨hbot, htop, hb0, hu0, hmid, hout⟩ := hlev 0 (mem_closedBall_self zero_le_one)
  set l₀ := bot 0
  set u₀ := top 0
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have haxbox : ∀ {t : ℝ}, t ∈ Ioo (-2 : ℝ) 2 → ((0 : ℂ), t) ∈ handleBox := fun ht =>
    ⟨mem_ball_self two_pos, ht⟩
  set G : ℂ × ℝ → ℝ := fun p => g (e p)
  have hG : ContDiffOn ℝ ∞ G handleBox :=
    contMDiffOn_iff_contDiffOn.1 (hg.contMDiff.comp_contMDiffOn h.contMDiffOn)
  have hGd : ∀ p ∈ handleBox, DifferentiableAt ℝ G p := fun p hp =>
    (hG.contDiffAt (hbox.mem_nhds hp)).differentiableAt (by simp)
  -- the ends of the axis
  have hsub : Icc l₀ u₀ ⊆ Ioo (-2 : ℝ) 2 := Icc_subset_Ioo hbot.1 htop.2
  have hK0 : ∀ t ∈ Icc l₀ u₀, 0 ≤ handleHeight τ ((0 : ℂ), t) := fun t ht => by
    rcases ht.1.eq_or_lt with h' | h'
    · exact h' ▸ hb0.ge
    rcases ht.2.eq_or_lt with h'' | h''
    · exact h''.symm ▸ hu0.ge
    exact (hmid t ⟨h', h''⟩).le
  have hin : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight τ ((0 : ℂ), t) → t ∈ Icc l₀ u₀ :=
    fun t ht hK => by
      by_contra hne
      rw [mem_Icc, not_and_or, not_le, not_le] at hne
      exact ((hout t ht hne).1 (by simp)).not_ge hK
  have huniq' : ∀ t ∈ Icc l₀ u₀, G (0, t) = 0 → t = t₀ := fun t ht hGt =>
    huniq t ((haxis t (hsub ht)).1 (hK0 t ht)) hGt
  have hend : ∀ t ∈ Icc l₀ u₀, handleHeight τ ((0 : ℂ), t) = 0 →
      (0 < G (0, t) ↔ 0 < t) ∧ G (0, t) ≠ 0 := fun t ht hK => by
    have hp := haxbox (hsub ht)
    have hx : Q.height (e (0, t)) = 0 := (h.mem_edge_iff hp).2 hK
    obtain ⟨hs, hs0⟩ := h.sign_of_mem_edge hQ hp hK
    exact ⟨(hg.pos_iff _ hx).trans hs, fun hGt => hs0 ((hg.zero_iff _ hx).1 hGt)⟩
  have ht₀' : t₀ ∈ Ioo (-2 : ℝ) 2 := by
    have h00 := (haxis 0 (by norm_num)).1 (hmid 0 ⟨by linarith [hbot.2], by linarith [htop.1]⟩).le
    constructor
    · by_contra! hle
      have hm : (-2 + l₀) / 2 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hbot.1], by linarith [hbot.2]⟩
      have := hin _ hm ((haxis _ hm).2 ⟨by linarith [ht₀.1, hbot.1], by linarith [h00.2, hbot.2]⟩)
      linarith [this.1, hbot.1]
    · by_contra! hle
      have hm : (2 + u₀) / 2 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [htop.1], by linarith [htop.2]⟩
      have := hin _ hm ((haxis _ hm).2 ⟨by linarith [h00.1, htop.1], by linarith [ht₀.2, htop.2]⟩)
      linarith [this.2, htop.2]
  have ht₀K : 0 ≤ handleHeight τ ((0 : ℂ), t₀) := (haxis t₀ ht₀').2 ht₀
  have ht₀I : t₀ ∈ Ioo l₀ u₀ := by
    obtain ⟨h1, h2⟩ := hin t₀ ht₀' ht₀K
    refine ⟨h1.lt_of_ne fun h' => ?_, h2.lt_of_ne fun h' => ?_⟩
    · exact (hend l₀ ⟨le_rfl, by linarith [hbot.2, htop.1]⟩ hb0).2 (h' ▸ h0)
    · exact (hend u₀ ⟨by linarith [hbot.2, htop.1], le_rfl⟩ hu0).2 (h' ▸ h0)
  have hGc : ContinuousOn (fun t : ℝ => G ((0 : ℂ), t)) (Icc l₀ u₀) :=
    hG.continuousOn.comp (by fun_prop) fun t ht => haxbox (hsub ht)
  have hneg : ∀ t ∈ Ico l₀ t₀, G (0, t) < 0 := fun t ht => by
    have hm : uIcc l₀ t ⊆ Icc l₀ t₀ := uIcc_subset_Icc ⟨le_rfl, ht₀I.1.le⟩ ⟨ht.1, ht.2.le⟩
    refine neg_of_mem_uIcc (f := fun t => G (0, t))
      (hGc.mono (hm.trans (Icc_subset_Icc le_rfl ht₀I.2.le))) (fun s hs hGs => ?_) ?_
    · rw [uIcc_of_le ht.1] at hs
      linarith [huniq' s ⟨hs.1, by linarith [hs.2, ht.2, ht₀I.2]⟩ hGs, hs.2, ht.2]
    · obtain ⟨hp, hn⟩ := hend l₀ ⟨le_rfl, by linarith [hbot.2, htop.1]⟩ hb0
      exact lt_of_le_of_ne (not_lt.1 fun h' => by linarith [hp.1 h', hbot.2]) hn
  have hpos : ∀ t ∈ Ioc t₀ u₀, 0 < G (0, t) := fun t ht => by
    have hm : uIcc u₀ t ⊆ Icc l₀ u₀ := uIcc_subset_Icc ⟨by linarith [hbot.2, htop.1], le_rfl⟩
      ⟨by linarith [ht.1, ht₀I.1], ht.2⟩
    refine neg_lt_zero.1 (neg_of_mem_uIcc (f := fun t => -G (0, t)) (hGc.mono hm).neg
      (fun s hs hGs => ?_) (neg_neg_of_pos ?_))
    · rw [uIcc_of_ge ht.2] at hs
      linarith [huniq' s (hm (by rwa [uIcc_of_ge ht.2])) (by simpa using hGs), hs.1, ht.1]
    · exact (hend u₀ ⟨by linarith [hbot.2, htop.1], le_rfl⟩ hu0).1.2 (by linarith [htop.1])
  -- the zeros near the crossing are the graph of a function
  have hp₀ := haxbox ht₀'
  set A := fderiv ℝ G ((0 : ℂ), t₀)
  set d := A ((0 : ℂ), (1 : ℝ))
  have hGt : HasDerivAt (fun t : ℝ => G ((0 : ℂ), t)) d t₀ :=
    (hGd _ hp₀).hasFDerivAt.comp_hasDerivAt t₀
      ((hasDerivAt_const t₀ (0 : ℂ)).prodMk (hasDerivAt_id t₀))
  have hd : 0 < d := by
    refine (ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hGt).mono_left (nhdsGT_le_nhdsNE t₀))
      ?_).lt_of_ne' (hcross d hGt)
    filter_upwards [Ioc_mem_nhdsGT ht₀I.2] with t ht
    rw [slope_def_field, show G (0, t₀) = 0 from h0, sub_zero]
    exact div_nonneg (hpos t ht).le (sub_nonneg.2 ht.1.le)
  set q : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, G p)
  have hq : ContDiffOn ℝ ∞ q handleBox := contDiff_fst.contDiffOn.prodMk hG
  obtain ⟨c, hpc, hcbox, hcq, hcs, hcs'⟩ := exists_smoothChart hbox hq hp₀ (by
    rw [(hasFDerivAt_fst.prodMk (hGd _ hp₀).hasFDerivAt).fderiv]
    have hinj : Injective ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod A) :=
      (injective_iff_map_eq_zero _).2 fun v hv => by
        have h1 : v.1 = 0 := congrArg Prod.fst hv
        have h2 : A v = 0 := congrArg Prod.snd hv
        have hv' : v = v.2 • ((0 : ℂ), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
        rw [hv', map_smul, smul_eq_mul] at h2
        rw [hv', (mul_eq_zero.1 h2).resolve_right hd.ne', zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ)
      (f := (((ContinuousLinearMap.fst ℝ ℂ ℝ).prod A : ℂ × ℝ →L[ℝ] ℂ × ℝ) :
        ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 hinj⟩)
  have hc₀ : c ((0 : ℂ), t₀) = (0, 0) := (hcq hpc).trans (Prod.ext rfl h0)
  set U₀ : Set ℂ := (fun z => (z, (0 : ℝ))) ⁻¹' c.target
  have hU₀ : IsOpen U₀ := c.open_target.preimage (continuous_id.prodMk continuous_const)
  have h0U : (0 : ℂ) ∈ U₀ := by
    show ((0 : ℂ), (0 : ℝ)) ∈ c.target
    exact hc₀ ▸ c.map_source hpc
  set f : ℂ → ℝ := fun z => (c.symm (z, 0)).2
  have hf : ContDiffOn ℝ ∞ f U₀ := (hcs'.comp (t := c.target)
    (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => hz).snd
  have hf0 : f 0 = t₀ := by simp only [f]; rw [← hc₀, c.left_inv hpc]
  have hfG : ∀ z ∈ U₀, G (z, f z) = 0 := fun z hz => by
    have h1 := (hcq (c.map_target hz)).symm.trans (c.right_inv hz)
    rw [show (z, f z) = c.symm (z, 0) from Prod.ext (congrArg Prod.fst h1).symm rfl]
    exact congrArg Prod.snd h1
  have hfc : ContinuousAt f 0 := hf.continuousOn.continuousAt (hU₀.mem_nhds h0U)
  have hfx : ∀ t : ℝ, ContinuousAt (fun x : ℂ × ℝ => f x.1) ((0 : ℂ), t) := fun t =>
    ContinuousAt.comp (g := f) hfc continuousAt_fst
  have hTsub : Icc (-T) T ⊆ Ioo (-2 : ℝ) 2 := Icc_subset_Ioo (by linarith [hT.2]) hT.2
  -- near the axis the sign is that of the side of the graph
  refine ⟨U₀, f, hU₀, h0U, hf, fun s hs => ?_, ?_⟩
  · have hst : s * f 0 ∈ Ioo l₀ u₀ := by
      rw [hf0]
      exact (convex_Ioo l₀ u₀).smul_mem_of_zero_mem
        ⟨by linarith [hbot.2], by linarith [htop.1]⟩ ht₀I hs
    exact ⟨haxbox (hsub (Ioo_subset_Icc_self hst)), hmid _ hst⟩
  ·
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hp := haxbox (hTsub ht)
    have hGat : ContinuousAt G ((0 : ℂ), t) := hG.continuousOn.continuousAt (hbox.mem_nhds hp)
    rcases lt_or_ge (handleHeight τ ((0 : ℂ), t)) 0 with hK | hK
    · filter_upwards [(h.continuousOn_model.continuousAt (hbox.mem_nhds hp)).eventually
        (gt_mem_nhds hK)] with x hx hx'
      exact absurd hx (not_lt.2 hx')
    have htI := hin t (hTsub ht) hK
    have hdiff : ContinuousAt (fun x : ℂ × ℝ => x.2 - f x.1) ((0 : ℂ), t) :=
      continuousAt_snd.sub (hfx t)
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · filter_upwards [hGat.eventually (gt_mem_nhds (hneg t ⟨htI.1, hlt⟩)),
        hdiff.eventually (gt_mem_nhds (show t - f 0 < 0 by rw [hf0]; linarith))] with x hx hx' _
      exact ⟨iff_of_false hx.ne (sub_neg.1 hx').ne, iff_of_false hx.not_gt (sub_neg.1 hx').not_gt⟩
    · set dt : ℂ × ℝ → ℝ := fun x => fderiv ℝ G x (0, 1)
      have hdt : ContinuousOn dt handleBox :=
        (hG.continuousOn_fderiv_of_isOpen hbox (by simp)).clm_apply continuousOn_const
      obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hbox.mem_nhds hp₀)
        ((hdt.continuousAt (hbox.mem_nhds hp₀)).preimage_mem_nhds (Ioi_mem_nhds hd)))
      have hev : ∀ᶠ x in 𝓝 ((0 : ℂ), t), x.1 ∈ U₀ ∧ (x.1, f x.1) ∈ ball ((0 : ℂ), t) η ∧
          x ∈ ball ((0 : ℂ), t) η := by
        refine Eventually.and (p := fun x : ℂ × ℝ => x.1 ∈ U₀)
          (continuousAt_fst.preimage_mem_nhds (hU₀.mem_nhds h0U)) (Eventually.and ?_
          (ball_mem_nhds _ hη))
        exact (continuousAt_fst.prodMk (hfx t)).preimage_mem_nhds
          (by simpa [hf0] using ball_mem_nhds ((0 : ℂ), t) hη)
      filter_upwards [hev] with ⟨z, s⟩ ⟨hzU, hz1, hz2⟩ _
      set I := (fun r : ℝ => (z, r)) ⁻¹' ball ((0 : ℂ), t) η
      have hI : Convex ℝ I := by
        have : I = {r | ‖z‖ < η} ∩ ball t η := by
          ext r
          simp [I, dist_eq_norm]
        rw [this]
        refine Convex.inter ?_ (convex_ball t η)
        by_cases hzη : ‖z‖ < η
        · simpa [hzη] using convex_univ (𝕜 := ℝ) (E := ℝ)
        · simpa [hzη] using convex_empty (𝕜 := ℝ) (E := ℝ)
      have hder : ∀ r ∈ I, HasDerivAt (fun r : ℝ => G (z, r)) (dt (z, r)) r := fun r hr =>
        (hGd _ (hηsub hr).1).hasFDerivAt.comp_hasDerivAt r
          ((hasDerivAt_const r z).prodMk (hasDerivAt_id r))
      have hmono : StrictMonoOn (fun r => G (z, r)) I := strictMonoOn_of_deriv_pos hI
        (fun r hr => (hder r hr).continuousAt.continuousWithinAt) fun r hr => by
          rw [(hder r (interior_subset hr)).deriv]
          exact (hηsub (interior_subset hr : r ∈ I)).2
      have h1 := hmono.eq_iff_eq hz2 hz1
      have h2 := hmono.lt_iff_lt hz1 hz2
      simp only [hfG z hzU] at h1 h2
      exact ⟨h1, h2⟩
    · filter_upwards [hGat.eventually (lt_mem_nhds (hpos t ⟨hgt, htI.2⟩)),
        hdiff.eventually (lt_mem_nhds (show 0 < t - f 0 by rw [hf0]; linarith))] with x hx hx' _
      exact ⟨iff_of_false hx.ne' (sub_pos.1 hx').ne', iff_of_true hx (sub_pos.1 hx')⟩

/-- A competitor that crosses the core once is flattened near the axis. -/
private theorem exists_flat_axis (h : IsHandleChart ι γ P Q a e τ) (hQ : IsFilling ι γ P Q)
    {g : M → ℝ} (hg : Q.IsCompetitor g) {l u t₀ : ℝ}
    (haxis : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight τ (0, t) ↔ t ∈ Icc l u)
    (ht₀ : t₀ ∈ Icc l u) (h0 : g (e (0, t₀)) = 0)
    (huniq : ∀ t ∈ Icc l u, g (e (0, t)) = 0 → t = t₀)
    (hcross : ∀ d, HasDerivAt (fun t => g (e (0, t))) d t₀ → d ≠ 0) :
    ∃ (g' : M → ℝ) (r : ℝ), 0 < r ∧ Q.IsCompetitor g' ∧
      eulerCharacteristic ↥(Q.side ∩ g ⁻¹' {0}) = eulerCharacteristic ↥(Q.side ∩ g' ⁻¹' {0}) ∧
      ∀ p ∈ handleBox, ‖p.1‖ ≤ r → 0 ≤ handleHeight τ p →
        (g' (e p) = 0 ↔ p.2 = 0) ∧ (0 < g' (e p) ↔ 0 < p.2) := by
  obtain ⟨E, hEs, hEe, hE, hE'⟩ := h.exists_partialHomeomorph
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  obtain ⟨T, hT, hflat⟩ := exists_forall_eq_zero h.isHandleProfile
  obtain ⟨U₀, f, hU₀, h0U, hf, hsegK, hnear⟩ := h.exists_graph hQ hg haxis ht₀ h0 huniq hcross hT
  have hfx : ∀ t : ℝ, ContinuousAt (fun x : ℂ × ℝ => f x.1) ((0 : ℂ), t) := fun t =>
    ContinuousAt.comp (g := f) (hf.continuousOn.continuousAt (hU₀.mem_nhds h0U)) continuousAt_fst
  have hTsub : Icc (-T) T ⊆ Ioo (-2 : ℝ) 2 := Icc_subset_Ioo (by linarith [hT.2]) hT.2
  have houtK : ∀ p ∈ handleBox, ‖p.1‖ < 1 → T ≤ |p.2| → handleHeight τ p < 0 :=
    fun p hp hp1 hp2 => by
      rw [handleHeight, hflat _ hp.2 hp2]
      nlinarith [norm_nonneg p.1]
  -- the flow along the axis
  set O : Set (ℂ × ℝ) :=
    {p ∈ handleBox | 0 < handleHeight τ p} ∩ (U₀ ∩ ball 0 (1 / 2)) ×ˢ univ
  have hO : IsOpen O := (h.continuousOn_model.isOpen_inter_preimage hbox isOpen_Ioi).inter
    ((hU₀.inter isOpen_ball).prod isOpen_univ)
  have hseg : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) 1, (z, s * f z) ∈ O := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    refine ContinuousAt.preimage_mem_nhds (f := fun x : ℂ × ℝ => (x.1, x.2 * f x.1))
      (continuousAt_fst.prodMk (continuousAt_snd.mul (hfx s)))
      (hO.mem_nhds ?_)
    exact ⟨hsegK s hs, ⟨h0U, mem_ball_self one_half_pos⟩, mem_univ _⟩
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hnear hseg)
  set K₁ : Set (ℂ × ℝ) := (fun x : ℂ × ℝ => (x.1, x.2 * f x.1)) '' (closedBall 0 r ×ˢ Icc 0 1)
  have hrU : closedBall (0 : ℂ) r ⊆ U₀ := fun z hz =>
    (((hrs hz).2 0 (left_mem_Icc.2 zero_le_one)).2.1).1
  have hK₁ : IsCompact K₁ := ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    (continuousOn_fst.prodMk (continuousOn_snd.mul
      (hf.continuousOn.comp continuousOn_fst fun x hx => hrU hx.1)))
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump hK₁ hO (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hrs hx.1).2 x.2 hx.2)
  set V : ℂ × ℝ → ℂ × ℝ := fun p => χ p • ((0 : ℂ), f p.1)
  have hVs : tsupport V ⊆ tsupport χ := tsupport_smul_subset_left χ _
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact hχ.contDiffAt.smul (contDiffAt_const.prodMk
        ((hf.contDiffAt (hU₀.mem_nhds hp.2.1.1)).comp p contDiffAt_fst))
    · exact (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hp (hχO (hVs h')))
  obtain ⟨Φ, φ, hΦφ, hφ0, hφd, -, -, -, hΦfix, hΦc, -, hsign⟩ := exists_chartFieldFlow E hE hE' hV
    (hχc.of_isClosed_subset isClosed_closure hVs) fun p hp => hEs ▸ (hχO (hVs hp)).1.1
  have hVK : ∀ y ∈ E '' tsupport V, Q.height y ≠ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hEe]
    exact ((h.height_pos_iff (hχO (hVs hp)).1.1).2 (hχO (hVs hp)).1.2).ne'
  have hheight : ∀ t y, (0 < Q.height (Φ t y) ↔ 0 < Q.height y) ∧
      (Q.height (Φ t y) = 0 ↔ Q.height y = 0) := fun t y =>
    hsign Q.height univ Q.continuous_height (fun _ _ _ => mem_univ _)
      (fun y hy _ => hVK y hy) t y (mem_univ y)
  have hedge := hsign Q.sign Q.edge Q.continuous_sign (fun t y hy => (hheight t y).2.2 hy)
    fun y hy hye => absurd hye (hVK y hy)
  obtain ⟨hg', hχg⟩ := hQ.isCompetitor_comp hg (Φ 1) (hheight 1) (hedge 1)
  refine ⟨g ∘ Φ 1, min r (1 / 4), lt_min hr (by norm_num), hg', hχg, fun p hp hpr hK => ?_⟩
  obtain ⟨z, t⟩ := p
  have hzr : z ∈ closedBall (0 : ℂ) r :=
    mem_closedBall_zero_iff.2 (hpr.trans (min_le_left _ _))
  have hz1 : ‖z‖ < 1 := by
    have : ‖z‖ ≤ 1 / 4 := hpr.trans (min_le_right _ _)
    linarith
  have hzbox : ∀ {s : ℝ}, s ∈ Ioo (-2 : ℝ) 2 → (z, s) ∈ handleBox := fun hs =>
    ⟨mem_ball_zero_iff.2 (by linarith), hs⟩
  have htT : ∀ {s : ℝ}, (z, s) ∈ handleBox → 0 ≤ handleHeight τ (z, s) → s ∈ Icc (-T) T :=
    fun hs hKs => abs_le.1 (not_lt.1 fun hT' => (houtK _ hs hz1 hT'.le).not_ge hKs)
  -- the flow moves along the lines over the disc, monotonically
  have hfst : ∀ x, (φ 1 x).1 = x.1 := fun x => by
    have hd' : ∀ s, HasDerivAt (fun s => (φ s x).1) 0 s := fun s =>
      (hasFDerivAt_fst.comp_hasDerivAt s (hφd x s)).congr_deriv (by simp [V])
    simpa [hφ0] using
      is_const_of_deriv_eq_zero (fun s => (hd' s).differentiableAt) (fun s => (hd' s).deriv) 1 0
  set ψ : ℝ → ℝ := fun s => (φ 1 (z, s)).2
  have hψ : ∀ s, φ 1 (z, s) = (z, ψ s) := fun s => Prod.ext (hfst _) rfl
  have hfix : ∀ s ∈ ({-T, T} : Set ℝ), ψ s = s := fun s hs => by
    have hsT : |s| = T := by
      rcases hs with h' | h' <;> rw [show s = _ from h'] <;>
        simp [abs_of_pos (show 0 < T by linarith [hT.1])]
    have hsI : s ∈ Ioo (-2 : ℝ) 2 := hTsub (abs_le.1 hsT.le)
    have hsS : (z, s) ∈ E.source := hEs.symm ▸ hzbox hsI
    have hnot : E (z, s) ∉ E '' tsupport V := fun ⟨x, hx, hxe⟩ => by
      have := E.injOn (hEs.symm ▸ (hχO (hVs hx)).1.1) hsS hxe
      subst this
      exact (houtK _ (hzbox hsI) hz1 hsT.ge).not_gt (hχO (hVs hx)).1.2
    have h1 := E.injOn (hΦφ 1 _ hsS).1 hsS ((hΦφ 1 _ hsS).2.symm.trans (hΦfix 1 _ hnot))
    exact congrArg Prod.snd h1
  have hψc : Continuous ψ :=
    continuous_snd.comp ((φ 1).continuous.comp (continuous_const.prodMk continuous_id))
  have hψi : Injective ψ := fun s s' hss => congrArg Prod.snd
    ((φ 1).injective (show φ 1 (z, s) = φ 1 (z, s') by rw [hψ, hψ, hss]))
  have hψm : StrictMono ψ := (hψc.strictMono_of_inj hψi).resolve_right fun hanti => by
    have := hanti (show -T < T by linarith [hT.1])
    rw [hfix _ (by simp), hfix _ (by simp)] at this
    linarith [hT.1]
  have hψ0 : ψ 0 = f z := by
    have hK1 : ∀ s ∈ Icc (0 : ℝ) 1, V (z, s * f z) = ((0 : ℂ), f z) := fun s hs => by
      simp [V, eventually_nhdsSet_iff_forall.1 hχ1 _ ⟨(z, s), ⟨hzr, hs⟩, rfl⟩ |>.self_of_nhds]
    have hzz : (z, (0 : ℝ)) ∈ handleBox := hzbox (by norm_num)
    have hcurve := hΦc (fun s => (z, s * f z)) 1 zero_le_one (by simpa [hEs] using hzz)
      fun s hs => ((hasDerivAt_const s z).prodMk ((hasDerivAt_id s).mul_const (f z))).congr_deriv
        (by rw [hK1 s hs]; simp)
    simp only [zero_mul, one_mul] at hcurve
    have hzf : (z, f z) ∈ E.source := by
      rw [hEs]
      simpa using ((hrs hzr).2 1 (right_mem_Icc.2 zero_le_one)).1.1
    have h1 := E.injOn (hΦφ 1 _ (hEs.symm ▸ hzz)).1 hzf
      ((hΦφ 1 _ (hEs.symm ▸ hzz)).2.symm.trans hcurve)
    rw [show ψ 0 = (φ 1 (z, (0 : ℝ))).2 from rfl, h1]
  have hps : (z, t) ∈ E.source := hEs.symm ▸ hp
  have hmem : (z, ψ t) ∈ handleBox := hψ t ▸ hEs ▸ (hΦφ 1 _ hps).1
  have himg : Φ 1 (e (z, t)) = e (z, ψ t) := by rw [← hEe, (hΦφ 1 _ hps).2, hψ]
  have hKψ : 0 ≤ handleHeight τ (z, ψ t) := by
    refine (h.mem_filling _ hmem).1 ?_
    have hside : 0 ≤ Q.height (e (z, t)) := (h.mem_filling _ hp).2 hK
    show 0 ≤ Q.height (e (z, ψ t))
    rw [← himg]
    rcases hside.eq_or_lt with h' | h'
    exacts [((hheight 1 _).2.2 h'.symm).ge, ((hheight 1 _).1.2 h').le]
  obtain ⟨h1, h2⟩ := (hrs hzr).1 (ψ t) (htT hmem hKψ) hKψ
  simp only [← hψ0, hψm.injective.eq_iff, hψm.lt_iff_lt] at h1 h2
  simpa [himg] using And.intro h1 h2

/-- A competitor that crosses the core of the handle once is moved to one of the same Euler
characteristic that is flat in the handle. -/
theorem exists_flat_competitor (h : IsHandleChart ι γ P Q a e τ)
    (hQ : IsFilling ι γ P Q) {g : M → ℝ} (hg : Q.IsCompetitor g) {l u t₀ : ℝ}
    (haxis : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight τ (0, t) ↔ t ∈ Icc l u)
    (ht₀ : t₀ ∈ Icc l u) (h0 : g (e (0, t₀)) = 0)
    (huniq : ∀ t ∈ Icc l u, g (e (0, t)) = 0 → t = t₀)
    (hcross : ∀ d, HasDerivAt (fun t => g (e (0, t))) d t₀ → d ≠ 0) :
    ∃ g', Q.IsCompetitor g' ∧
      eulerCharacteristic ↥(Q.side ∩ g ⁻¹' {0}) = eulerCharacteristic ↥(Q.side ∩ g' ⁻¹' {0}) ∧
      ∀ p ∈ handleBox, ‖p.1‖ ≤ 1 → 0 ≤ handleHeight τ p →
        (g' (e p) = 0 ↔ p.2 = 0) ∧ (0 < g' (e p) ↔ 0 < p.2) := by
  obtain ⟨g₁, r, hr, hg₁, hχ₁, haxis₁⟩ :=
    h.exists_flat_axis hQ hg haxis ht₀ h0 huniq hcross
  obtain ⟨E, hEs, hEe, hE, hE'⟩ := h.exists_partialHomeomorph
  have hτ := h.isHandleProfile
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  obtain ⟨T, ⟨hT1, hT2⟩, hflat⟩ := exists_forall_eq_zero hτ
  set L : ℂ × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 * (1 + p.2 ^ 2 / 8)
  set D : ℂ × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 * (2 * pushRate τ p * (1 + p.2 ^ 2 / 8) +
    ‖p.1‖ ^ 2 * p.2 ^ 2 * pushWeight p.2 / 2)
  have hD : ∀ p ∈ handleBox, 0 ≤ handleHeight τ p → 0 ≤ D p ∧ (0 < L p → 0 < D p) := by
    intro p hp hK
    have h1 := pushRate_nonneg hτ hp hK
    have h2 := pushWeight_nonneg p.2
    refine ⟨by positivity, fun hL => ?_⟩
    have hz : 0 < ‖p.1‖ ^ 2 := (pos_and_pos_or_neg_and_neg_of_mul_pos hL).elim (fun h => h.1)
      fun h => absurd h.1 (by positivity : (0 : ℝ) ≤ ‖p.1‖ ^ 2).not_gt
    refine mul_pos hz ?_
    rcases h1.eq_or_lt with h' | h'
    · obtain ⟨-, ht, -, -⟩ := eq_of_pushRate_eq_zero hτ hp hK h'.symm
      have hw := pushWeight_pos_iff.2 ht
      have : 0 < p.2 ^ 2 := by
        rw [← sq_abs]
        positivity
      rw [← h']
      positivity
    · positivity
  set L₁ := 1 + T ^ 2 / 8
  set R : Set (ℂ × ℝ) := {p ∈ handleBox | 0 ≤ handleHeight τ p ∧ L p ≤ L₁}
  have hRbox : ∀ p ∈ R, p ∈ closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T := fun p hp => by
    have hz : ‖p.1‖ ^ 2 ≤ L p := le_mul_of_one_le_right (sq_nonneg _)
      (by linarith [sq_nonneg p.2])
    refine ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 ?_⟩
    · have : T ^ 2 < 4 := by nlinarith
      have hL₁ : L₁ < 3 / 2 := by simp only [L₁]; linarith
      nlinarith [hz.trans hp.2.2, norm_nonneg p.1]
    · by_contra! hlt
      have h0 := hp.2.1
      rw [handleHeight, hflat _ hp.1.2 hlt.le] at h0
      have : T ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; nlinarith
      have h2 := hp.2.2
      simp only [L, L₁] at h2
      nlinarith [sq_nonneg p.2]
  have hbd : closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T ⊆ handleBox :=
    prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by linarith) hT2)
  have hLd : ContDiff ℝ ∞ L := ((contDiff_norm_sq ℝ).comp contDiff_fst).mul
    (contDiff_const.add ((contDiff_snd.pow 2).div_const 8))
  have hR : IsCompact R := by
    have hKc : IsClosed (closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T ∩
        {p | 0 ≤ handleHeight τ p}) :=
      (h.continuousOn_model.mono hbd).preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod isClosed_Icc) isClosed_Ici
    have hR' : R = closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-T) T ∩
        {p | 0 ≤ handleHeight τ p} ∩ L ⁻¹' Iic L₁ :=
      Set.ext fun p => ⟨fun hp => ⟨⟨hRbox p hp, hp.2.1⟩, hp.2.2⟩,
        fun hp => ⟨hbd hp.1.1, hp.1.2, hp.2⟩⟩
    rw [hR']
    exact (((isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset hKc
      inter_subset_left).inter_right (isClosed_Iic.preimage hLd.continuous)
  -- the squeeze
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump hR hbox fun p hp => hp.1
  set k : ℂ × ℝ → ℝ := fun p => χ p * χ p
  set V : ℂ × ℝ → ℂ × ℝ := fun p => k p • squeezeField τ p
  have hVs : tsupport V ⊆ tsupport χ :=
    (tsupport_smul_subset_left k _).trans (tsupport_mul_subset_left)
  have hX : ContDiffOn ℝ ∞ (squeezeField τ) handleBox :=
    ((contDiffOn_pushRate hτ.contDiffOn).neg.smul contDiff_fst.contDiffOn).prodMk
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)).mul
        (contDiff_snd.mul (contDiff_pushWeight.comp contDiff_snd))).contDiffOn
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ handleBox
    · exact (hχ.contDiffAt.mul hχ.contDiffAt).smul (hX.contDiffAt (hbox.mem_nhds hp))
    · exact (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h' => hp (hχO (hVs h')))
  have hVsrc : tsupport V ⊆ E.source := fun p hp => hEs ▸ hχO (hVs hp)
  obtain ⟨Φ, φ, hΦφ, hφ0, hφd, -, -, -, -, -, hkeep, hsign⟩ := exists_chartFieldFlow E hE hE' hV
    (hχc.of_isClosed_subset isClosed_closure hVs) hVsrc
  have hheight := hkeep Q.height (handleHeight τ) (fun p => k p * (-2 * ‖p.1‖ ^ 2))
    (fun p hp => (hasFDerivAt_handleHeight hτ.contDiffOn
      (hEs ▸ hp)).differentiableAt.differentiableWithinAt)
    ((hχ.continuous.mul hχ.continuous).mul
      (continuous_const.mul (continuous_fst.norm.pow 2))).continuousOn
    (fun p hp => by
      rw [hEe]
      exact ⟨h.height_pos_iff (hEs ▸ hp), h.mem_edge_iff (hEs ▸ hp)⟩)
    fun p hp => by
      simp only [V]
      rw [map_smul, fderiv_handleHeight_squeezeField hτ.contDiffOn (hEs ▸ hVsrc hp), smul_eq_mul]
      ring
  have hedge := hsign Q.sign Q.edge Q.continuous_sign (fun t y hy => (hheight t y).2.2 hy) (by
    rintro _ ⟨p, hp, rfl⟩ hpe
    rw [hEe] at hpe ⊢
    have hpb : p ∈ handleBox := hEs ▸ hVsrc hp
    exact (h.sign_of_mem_edge hQ hpb ((h.mem_edge_iff hpb).1 hpe)).2)
  -- a time after which the region has shrunk to the neighbourhood of the axis
  have hDc : ContinuousOn D R := by
    have hp : ContinuousOn (pushRate τ) R :=
      (contDiffOn_pushRate hτ.contDiffOn).continuousOn.mono fun p hp => hp.1
    have hw : Continuous fun p : ℂ × ℝ => pushWeight p.2 :=
      contDiff_pushWeight.continuous.comp continuous_snd
    fun_prop
  obtain ⟨δ, hδ, hδD⟩ := (hR.inter_right (isClosed_Ici.preimage hLd.continuous (t := Ici (r ^ 2)))
    ).exists_forall_le' (f := D) (hDc.mono inter_subset_left)
    (a := 0) fun p hp => (hD p hp.1.1 hp.1.2.1).2 ((pow_pos hr 2).trans_le hp.2)
  set S := L₁ / δ + 1
  have hS : 0 < S := by positivity
  obtain ⟨hg', hχ'⟩ := hQ.isCompetitor_comp hg₁ (Φ S) (hheight S) (hedge S)
  refine ⟨g₁ ∘ Φ S, hg', hχ₁.trans hχ', fun p hp hp1 hK => ?_⟩
  rcases hK.eq_or_lt with hK0 | hK0
  · -- on the edge the sign decides
    have hx : Q.height (e p) = 0 := (h.mem_edge_iff hp).2 hK0.symm
    obtain ⟨hs, hs0⟩ := h.sign_of_mem_edge hQ hp hK0.symm
    have ht : p.2 ≠ 0 := fun ht => by
      have := hτ.one_lt p.2 (by rw [ht]; norm_num)
      rw [handleHeight] at hK0
      nlinarith [sq_nonneg ‖p.1‖]
    exact ⟨iff_of_false (fun h0' => hs0 ((hg'.zero_iff _ hx).1 h0')) ht,
      (hg'.pos_iff _ hx).trans hs⟩
  have hpR : p ∈ R := by
    refine ⟨hp, hK, ?_⟩
    have ht : |p.2| ≤ T := not_lt.1 fun hlt => by
      rw [handleHeight, hflat _ hp.2 hlt.le] at hK0
      nlinarith [norm_nonneg p.1]
    have hsq : p.2 ^ 2 ≤ T ^ 2 := by rw [← sq_abs p.2]; nlinarith [abs_nonneg p.2]
    show ‖p.1‖ ^ 2 * (1 + p.2 ^ 2 / 8) ≤ 1 + T ^ 2 / 8
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hp1)).trans
      (by linarith)
  have hps : p ∈ E.source := hEs.symm ▸ hp
  set w := fun s => φ s p
  have hwbox : ∀ s, w s ∈ handleBox := fun s => hEs ▸ (hΦφ s p hps).1
  have hwe : ∀ s, Φ s (e p) = e (w s) := fun s => by rw [← hEe]; exact (hΦφ s p hps).2
  have hwK : ∀ s, 0 ≤ handleHeight τ (w s) := fun s => by
    have h1 := (hheight s (e p)).1.2 ((h.height_pos_iff hp).2 hK0)
    rw [hwe] at h1
    exact ((h.height_pos_iff (hwbox s)).1 h1).le
  have hLw : ∀ s, HasDerivAt (fun s => L (w s)) (-(k (w s) * D (w s))) s := fun s => by
    have h1 := (hasFDerivAt_fst.comp_hasDerivAt s (hφd p s)).norm_sq
    have h2 := (((hasFDerivAt_snd.comp_hasDerivAt s (hφd p s)).fun_pow 2).div_const 8).const_add 1
    refine (h1.mul h2).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', comp_apply, V,
      squeezeField, Prod.smul_fst, Prod.smul_snd, smul_smul, real_inner_smul_right,
      real_inner_self_eq_norm_sq, smul_eq_mul, D, w]
    ring
  have hanti : Antitone fun s => L (w s) :=
    antitone_of_hasDerivAt_nonpos hLw fun s =>
      neg_nonpos.2 (mul_nonneg (mul_self_nonneg _) (hD _ (hwbox s) (hwK s)).1)
  have hwS : L (w S) ≤ r ^ 2 := by
    by_contra! hlt
    have hinR : ∀ s ∈ Icc 0 S, w s ∈ R := fun s hs => ⟨hwbox s, hwK s,
      (hanti hs.1).trans (le_of_eq_of_le (by simp [w, hφ0]) hpR.2.2)⟩
    have hle := (convex_Icc (0 : ℝ) S).image_sub_le_mul_sub_of_deriv_le
      (C := -δ) (f := fun s => L (w s)) (fun s _ => (hLw s).continuousAt.continuousWithinAt)
      (fun s _ => (hLw s).differentiableAt.differentiableWithinAt) (fun s hs => by
        rw [interior_Icc] at hs
        have hs' := Ioo_subset_Icc_self hs
        rw [(hLw s).deriv, show k (w s) = 1 by
          simp [k, (eventually_nhdsSet_iff_forall.1 hχ1 _ (hinR s hs')).self_of_nhds], one_mul]
        exact neg_le_neg (hδD _ ⟨hinR s hs', (hlt.trans_le (hanti hs'.2)).le⟩))
      0 (left_mem_Icc.2 hS.le) S (right_mem_Icc.2 hS.le) hS.le
    have hw0 : L (w 0) ≤ L₁ := le_of_eq_of_le (by simp [w, hφ0]) hpR.2.2
    have hδS : δ * S = L₁ + δ := by simp only [S]; field_simp
    nlinarith [sq_nonneg r]
  have hsgn : (0 < (w S).2 ↔ 0 < p.2) ∧ ((w S).2 = 0 ↔ p.2 = 0) := by
    have := sign_eq_of_hasDerivAt_mul (u := fun s => (w s).2)
      (a := fun s => k (w s) * (-2 * ‖(w s).1‖ ^ 2) * pushWeight (w s).2)
      (by
        have hw : Continuous w := continuous_iff_continuousAt.2 fun s => (hφd p s).continuousAt
        exact (((hχ.continuous.mul hχ.continuous).comp hw).mul
          (continuous_const.mul ((continuous_fst.comp hw).norm.pow 2))).mul
            (contDiff_pushWeight.continuous.comp (continuous_snd.comp hw)))
      (fun s => (hasFDerivAt_snd.comp_hasDerivAt s (hφd p s)).congr_deriv (by
        simp [V, squeezeField, w]; ring)) S
    simpa [w, hφ0] using this
  have hnorm : ‖(w S).1‖ ≤ r := by
    have hz : ‖(w S).1‖ ^ 2 ≤ L (w S) := le_mul_of_one_le_right (sq_nonneg _)
      (by linarith [sq_nonneg (w S).2])
    nlinarith [norm_nonneg (w S).1, hz.trans hwS]
  obtain ⟨h1, h2⟩ := haxis₁ _ (hwbox S) hnorm (hwK S)
  rw [hsgn.2] at h1
  rw [hsgn.1] at h2
  simpa [hwe] using And.intro h1 h2

end IsHandleChart

end Canon.Sutured

end
