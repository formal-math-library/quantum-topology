import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Loop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Annulus
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DiscTube

/-!
# Spinning a crossing curve through a disc below

A curve running once across a band whose core bounds a disc below is moved below to its image
under the twists along the band: inside the thickened disc the piece across the band spins, each
stage being a graph over the height in the band.

## Main results

* `LayerCollar.isMovedBelow_twist`.
-/

noncomputable section

open Set Function Filter Real Metric
open scoped Manifold ContDiff Topology

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] (c : LayerCollar F)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Squeezing the second variable of a band by a positive factor gives a band. -/
theorem isAnnularBand_scale {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {l : ℝ} (hl : 0 < l) :
    IsAnnularBand (𝓡 2) fun q : ℝ × ℝ => e (q.1, l * q.2) where
  contMDiff := he.contMDiff.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff
  periodic x s := he.periodic x _
  injective_mod p q h := by
    obtain ⟨h₂, h₁⟩ := he.injective_mod _ _ h
    exact ⟨mul_left_cancel₀ hl.ne' h₂, h₁⟩
  bijective_mfderiv q := by
    have hd : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, l * q.2) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (l • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul l)
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ fun q : ℝ × ℝ => ((q.1, l * q.2) : ℝ × ℝ)) q)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (he.contMDiff.mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (he.bijective_mfderiv _).comp ⟨fun a b hab => ?_, fun b => ⟨(b.1, l⁻¹ * b.2), ?_⟩⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
      exact Prod.ext h₁ (mul_left_cancel₀ hl.ne' h₂)
    · refine Prod.ext rfl ?_
      show l • (l⁻¹ * b.2) = b.2
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A curve crossing a band once along its fibre is moved below to its images under the twists
along the band, when the core bounds a disc below. -/
theorem isMovedBelow_twist (b : SignedBand F) (hd : c.BoundsDiscBelow b.core) (n : ℤ)
    {p q : SimpleClosedCurve (𝓡 2) F} (hfib : ∀ s ∈ Icc (-1 : ℝ) 1, p (s / 4) = b.band (0, s))
    (hoff : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), p t ∉ b.band '' (univ ×ˢ Icc (-1) 1))
    (hq : q.range = Band.twist b.band n '' p.range) : c.IsMovedBelow p q := by
  intro K hK hKs
  set p₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => c.toFun (p t, 0) with hp₀
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c.toFun := c.isLocalDiffeomorph.contMDiff
  have hp₀s : ContDiff ℝ ∞ p₀ := contMDiff_iff_contDiff.1
    (hc.comp (p.contMDiff_toFun.prodMk contMDiff_const))
  -- the thickened disc misses the levels and the curve
  obtain ⟨Φ, σ, φ, δ, hδ, hΦ, hφ, hφ0, hφσ, hφ1, hedge, hΦinj, hΦimm, hΦout, -⟩ :=
    c.exists_discTube b hd 0 (K := K ∪ range p₀)
      (hK.union ((show Periodic p₀ 1 from fun t => by simp only [hp₀, p.periodic t]
        ).compact_of_continuous one_ne_zero hp₀s.continuous))
      (union_subset (hKs.trans (image_mono (prod_mono subset_rfl Ioi_subset_Ici_self)))
        (by rintro _ ⟨t, rfl⟩; exact ⟨(p t, 0), ⟨mem_univ _, self_mem_Ici⟩, rfl⟩))
  set l : ℝ := min δ 1 with hldef
  have hl : 0 < l := lt_min hδ one_pos
  have hl1 : l ≤ 1 := min_le_right _ _
  -- first the band of the twist is narrowed
  set e : ℝ → ℝ × ℝ → F := fun u q => b.band (q.1, exp (u * log l) * q.2) with he_def
  have he : ∀ u, IsAnnularBand (𝓡 2) (e u) := fun u =>
    isAnnularBand_scale b.isAnnularBand (exp_pos _)
  have hes : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 2) ∞ fun z : ℝ × (ℝ × ℝ) => e z.1 z.2 :=
    b.isAnnularBand.contMDiff.comp (((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.mul contDiff_const).exp.mul (contDiff_snd.comp contDiff_snd))).contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd))
  set a₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => c.toFun (Band.twist (e u) n (p t), 0)
    with ha₁
  have ha₁s : ContDiff ℝ ∞ (uncurry a₁) := by
    refine contMDiff_iff_contDiff.1 (hc.comp (ContMDiff.prodMk ?_ contMDiff_const))
    exact (Band.contMDiff_twist_family (e := e) hes he n).comp
      (contDiff_fst.contMDiff.prodMk (p.contMDiff_toFun.comp contDiff_snd.contMDiff))
  have hstage₁ : ∀ u, (∀ t, deriv (a₁ u) t ≠ 0) ∧
      (∀ s t, a₁ u s = a₁ u t → ∃ k : ℤ, t = s + k) ∧ Disjoint (range (a₁ u)) K := fun u => by
    set T := bandTwist (he u) n
    refine ⟨fun t h0 => ?_, fun s t h => ?_, ?_⟩
    · set γ : SimpleClosedCurve (𝓡 2) F :=
        { toFun := fun t => T (p t)
          contMDiff_toFun := T.contMDiff.comp p.contMDiff_toFun
          periodic := fun t => by simp only [p.periodic t]
          injective_mod := fun s t h => p.injective_mod s t (T.injective h)
          immersion := fun t => by
            rw [show (fun t => T (p t)) = T ∘ p.toFun from rfl,
              mfderiv_comp t (T.mdifferentiable (by simp) _)
                (p.contMDiff_toFun.mdifferentiableAt (by simp))]
            intro h
            refine p.immersion t ((bijective_differential (T.isLocalDiffeomorph (p t))
              (n := ∞) (by simp)).1 (h.trans (map_zero _).symm)) }
      have h1 : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t => (γ t, (0 : ℝ))) t
          ((mfderiv 𝓘(ℝ) (𝓡 2) γ.toFun t).prod 0) :=
        ((γ.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
          (hasMFDerivAt_const _ _)
      have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (a₁ u) t _ :=
        ((hc.mdifferentiableAt (by simp)).hasMFDerivAt).comp t h1
      have h3 : mfderiv 𝓘(ℝ) (𝓡 3) (a₁ u) t (1 : ℝ) = 0 := by rw [mfderiv_eq_fderiv]; exact h0
      rw [h2.mfderiv] at h3
      exact γ.immersion t (congrArg Prod.fst ((bijective_differential
        (c.isLocalDiffeomorph (γ t, 0)) (by simp)).1 (h3.trans (map_zero _).symm)))
    · exact p.injective_mod s t (T.injective (Prod.ext_iff.1 (c.injective h)).1)
    · rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ h
      obtain ⟨z, ⟨-, hz⟩, hz'⟩ := hKs h
      exact (ne_of_gt (mem_Ioi.1 hz)) (Prod.ext_iff.1 (c.injective hz')).2
  -- then the piece across the band spins in the thickened disc
  let g : CircleReparam :=
    { toFun := fun θ => ((σ : ℤ) : ℝ) * φ θ
      smooth := contDiff_const.mul hφ
      deriv_pos := fun θ => by
        rw [deriv_const_mul _ (hφ.differentiable (by simp) θ)]
        exact hφσ θ
      map_add_one := fun θ => by
        rw [hφ1]
        rcases Int.units_eq_one_or σ with h | h <;> simp [h, add_comm] }
  have hgint : ∀ m : ℤ, g.symm.toFun m = m := fun m => by
    have h0 : g.symm.toFun 0 = 0 := by
      have := g.strictMono.injective ((g.toFun_symm 0).trans
        (show (0 : ℝ) = g.toFun 0 by simp [g, hφ0]))
      exact this
    have := g.symm.map_add_int 0 m
    simpa [h0] using this
  set θ : ℝ → ℝ := fun s => g.symm.toFun (((σ : ℤ) : ℝ) * n * Band.step (s / l)) with hθ
  have hθs : ContDiff ℝ ∞ θ :=
    g.symm.smooth.comp (contDiff_const.mul (Band.contDiff_step.comp (contDiff_id.div_const l)))
  have hφθ : ∀ s, φ (θ s) = n * Band.step (s / l) := fun s => by
    have : ((σ : ℤ) : ℝ) * φ (θ s) = ((σ : ℤ) : ℝ) * (n * Band.step (s / l)) :=
      (g.toFun_symm _).trans (mul_assoc _ _ _)
    exact mul_left_cancel₀ (by rcases Int.units_eq_one_or σ with h | h <;> simp [h]) this
  have hθint : ∀ s, s ∉ Icc (-(l / 2)) (l / 2) → ∃ m : ℤ, θ s = m := fun s hs => by
    obtain ⟨m, hm⟩ := Band.exists_step_eq (s := s / l) fun h => hs
      ⟨by nlinarith [h.1, mul_div_cancel₀ s hl.ne'], by nlinarith [h.2, mul_div_cancel₀ s hl.ne']⟩
    refine ⟨(σ : ℤ) * n * m, ?_⟩
    rw [← hgint, hθ]
    simp only [hm]
    push_cast
    rfl
  set z : ℝ × ℝ → ℂ := fun w => (1 - w.1) • (1 : ℂ) + w.1 • edgePoint (θ (4 * w.2)) with hz
  have hz_int : ∀ u t, 4 * t ∉ Icc (-(l / 2)) (l / 2) → z (u, t) = 1 := fun u t ht => by
    obtain ⟨m, hm⟩ := hθint _ ht
    rw [hz]
    simp only [hm]
    rw [edgePoint_eq_iff.2 ⟨m, by simp⟩ |>.trans (show edgePoint 0 = 1 by simp [edgePoint]),
      ← add_smul, sub_add_cancel, one_smul]
  have hedge0 : ∀ s, Φ (1, s) = c.toFun (b.band (0, s), 0) := fun s => by
    have := hedge 0 s
    rwa [hφ0, show edgePoint 0 = 1 by simp [edgePoint]] at this
  set C : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun w => if |4 * w.2| < 1 then Φ (z w, 4 * w.2) else p₀ w.2 with hC
  have hCp : ∀ u t, l / 2 < |4 * t| → |t| ≤ 3 / 4 → C (u, t) = p₀ t := fun u t ht _ => by
    simp only [hC]
    split_ifs with h
    · rw [hz_int u t fun h' => absurd (abs_le.2 h') (not_le.2 ht), hedge0, hp₀]
      obtain ⟨h₁, h₂⟩ := abs_lt.1 h
      simp only [← hfib (4 * t) ⟨h₁.le, h₂.le⟩, mul_div_cancel_left₀ t (four_ne_zero (α := ℝ))]
    · rfl
  have hzs : ContDiff ℝ ∞ z :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
      (contDiff_fst.smul (contDiff_edgePoint.comp (hθs.comp (contDiff_const.mul contDiff_snd))))
  have hCin : ∀ u t, |4 * t| < 1 → C =ᶠ[𝓝 (u, t)] fun w => Φ (z w, 4 * w.2) := fun u t ht =>
    ((continuous_const.mul continuous_snd).abs.continuousAt.eventually
      (gt_mem_nhds (show |4 * (u, t).2| < 1 from ht))).mono fun w hw => if_pos hw
  have hCout : ∀ u t, l / 2 < |4 * t| → |t| < 3 / 4 → C =ᶠ[𝓝 (u, t)] fun w => p₀ w.2 :=
    fun u t ht ht' => ((((continuous_const.mul continuous_snd).abs.continuousAt.eventually
      (lt_mem_nhds (show l / 2 < |4 * (u, t).2| from ht)))).and
      (continuous_snd.abs.continuousAt.eventually
        (gt_mem_nhds (show |(u, t).2| < 3 / 4 from ht')))).mono fun w hw =>
          hCp w.1 w.2 hw.1 hw.2.le
  have hcases : ∀ t : ℝ, |4 * t| < l ∨ l / 2 < |4 * t| := fun t =>
    (lt_or_ge |4 * t| l).imp id fun h => lt_of_lt_of_le (by linarith) h
  have hCs : ∀ u t, |t| < 3 / 4 → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ C (u, t) := fun u t ht => by
    rcases hcases t with h | h
    · exact ((hΦ.comp (hzs.prodMk (contDiff_const.mul contDiff_snd))).contMDiff.contMDiffAt
        ).congr_of_eventuallyEq (hCin u t (h.trans_le hl1))
    · exact ((hp₀s.comp contDiff_snd).contMDiff.contMDiffAt).congr_of_eventuallyEq
        (hCout u t h ht)
  obtain ⟨L, hL, hLper, hLC, hLγ⟩ := exists_loopFamily (I := 𝓡 3) (C := C) (lo := -(1 / 2))
    (δ := 1 / 8) (by norm_num)
    (fun u t ht => hCs u t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    fun u t ht => by
      have h1 : (1 : ℝ) < |4 * t| := by
        rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
      have h2 : (1 : ℝ) < |4 * (t + 1)| := by
        rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      simp only [hC, if_neg h1.not_gt, if_neg h2.not_gt, hp₀, p.periodic t]
  -- points of the piece across the band
  have hzball : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      z (u, t) ∈ ball 0 1 ∨ ∃ θ', z (u, t) = edgePoint θ' := fun u hu t => by
    by_cases hθ1 : edgePoint (θ (4 * t)) = 1
    · exact .inr ⟨θ (4 * t), by
        simp only [hz, hθ1]
        rw [← add_smul, sub_add_cancel, one_smul]⟩
    · rcases hu.2.eq_or_lt with rfl | h1
      · exact .inr ⟨θ (4 * t), by simp [hz]⟩
      rcases hu.1.eq_or_lt with rfl | h0
      · exact .inr ⟨0, by simp [hz, edgePoint]⟩
      refine .inl ?_
      rw [mem_ball_zero_iff]
      exact norm_combo_lt_of_ne (E := ℂ) (by simp) (norm_edgePoint _).le (Ne.symm hθ1)
        (sub_pos.2 h1) h0 (sub_add_cancel _ _)
  have hzclosed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, z (u, t) ∈ closedBall (0 : ℂ) 1 := fun u hu t => by
    rcases hzball u hu t with h | ⟨θ', h⟩
    · exact ball_subset_closedBall h
    · simp [h, norm_edgePoint]
  have hstrip : ∀ t, |4 * t| < l → 4 * t ∈ Icc (-δ) δ := fun t ht =>
    abs_le.1 (ht.le.trans (min_le_left _ _))
  have hmiss : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |4 * s| < l → l / 2 < |4 * t| →
      |t| ≤ 1 / 2 → Φ (z (u, s), 4 * s) = p₀ t → 4 * s = 4 * t := by
    intro u hu s t hs ht htI h
    rcases hzball u hu s with hb | ⟨θ', hθ'⟩
    · exact absurd (.inr ⟨t, h.symm⟩) (hΦout _ ⟨hb, hstrip s hs⟩)
    rw [hθ', hedge] at h
    have hp : b.band (φ θ', 4 * s) = p t := (Prod.ext_iff.1 (c.injective h)).1
    have hs1 : |4 * s| ≤ 1 := hs.le.trans hl1
    by_cases ht1 : |4 * t| ≤ 1
    · have := hfib (4 * t) (abs_le.1 ht1)
      rw [mul_div_cancel_left₀ t (four_ne_zero (α := ℝ))] at this
      exact (b.isAnnularBand.injective_mod _ _ (hp.trans this)).1
    · have ht2 : 1 / 4 < |t| := by
        rw [abs_mul, abs_of_pos (four_pos (α := ℝ))] at ht1
        linarith
      refine absurd ?_ (hoff (if 0 ≤ t then t else t + 1) ?_)
      · refine ⟨(φ θ', 4 * s), ⟨mem_univ _, abs_le.1 hs1⟩, hp.trans ?_⟩
        split_ifs
        exacts [rfl, (p.periodic t).symm]
      · split_ifs with h0
        · rw [abs_of_nonneg h0] at ht2 htI
          exact ⟨ht2, by linarith⟩
        · rw [abs_of_neg (not_le.1 h0)] at ht2 htI
          exact ⟨by linarith, by linarith⟩
  have hstage₂ : ∀ u ∈ Icc (0 : ℝ) 1, (∀ t, deriv (fun t => L (u, t)) t ≠ 0) ∧
      (∀ s t, L (u, s) = L (u, t) → ∃ k : ℤ, t = s + k) ∧
      Disjoint (range fun t => L (u, t)) K := fun u hu => by
    have hIco : ∀ t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1), |t| ≤ 1 / 2 := fun t ht =>
      abs_le.2 ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨γ, hγ⟩ := hLγ u (fun s hs t ht h => by
        simp only at h
        rcases hcases s with hs' | hs' <;> rcases hcases t with ht' | ht'
        · simp only [hC, if_pos (hs'.trans_le hl1), if_pos (ht'.trans_le hl1)] at h
          have := congrArg Prod.snd (hΦinj ⟨hzclosed u hu s, hstrip s hs'⟩
            ⟨hzclosed u hu t, hstrip t ht'⟩ h)
          simp only at this
          linarith
        · rw [hCp u t ht' (by linarith [hIco t ht]), hC] at h
          simp only [if_pos (hs'.trans_le hl1)] at h
          linarith [hmiss u hu s t hs' ht' (hIco t ht) h]
        · rw [hCp u s hs' (by linarith [hIco s hs]), hC] at h
          simp only [if_pos (ht'.trans_le hl1)] at h
          linarith [hmiss u hu t s ht' hs' (hIco s hs) h.symm]
        · rw [hCp u s hs' (by linarith [hIco s hs]), hCp u t ht' (by linarith [hIco t ht])] at h
          obtain ⟨k, hk⟩ := p.injective_mod s t (Prod.ext_iff.1 (c.injective h)).1
          have : |(k : ℝ)| < ((1 : ℤ) : ℝ) := by
            push_cast
            rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
          obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
          simpa using hk.symm)
      fun t ht => by
        have ht' : |t| < 3 / 4 := lt_of_le_of_lt (hIco t ht) (by norm_num)
        have hpull : ∀ {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, C =ᶠ[𝓝 (u, t)] f →
            (fun t => C (u, t)) =ᶠ[𝓝 t] fun t => f (u, t) := fun hf =>
          (continuous_const.prodMk continuous_id).continuousAt.eventually hf
        rw [mfderiv_eq_fderiv]
        show deriv (fun t => C (u, t)) t ≠ 0
        rcases hcases t with h | h
        · rw [(hpull (hCin u t (h.trans_le hl1))).deriv_eq]
          intro h0
          have hd : HasDerivAt (fun t : ℝ => (z (u, t), 4 * t))
              (deriv (fun t => z (u, t)) t, 4) t :=
            (((hzs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
              t).hasDerivAt).prodMk (by simpa using (hasDerivAt_id t).const_mul 4)
          have := ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).deriv
          rw [show (Φ ∘ fun t : ℝ => (z (u, t), 4 * t)) = fun t => Φ (z (u, t), 4 * t) from rfl,
            h0] at this
          have := congrArg Prod.snd
            (hΦimm _ ⟨hzclosed u hu t, hstrip t h⟩ (this.symm.trans (map_zero _).symm))
          simp at this
        · rw [(hpull (hCout u t h ht')).deriv_eq]
          intro h0
          have h1 : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t => (p t, (0 : ℝ))) t
              ((mfderiv 𝓘(ℝ) (𝓡 2) p.toFun t).prod 0) :=
            ((p.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
              (hasMFDerivAt_const _ _)
          have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) p₀ t _ :=
            ((hc.mdifferentiableAt (by simp)).hasMFDerivAt).comp t h1
          have h3 : mfderiv 𝓘(ℝ) (𝓡 3) p₀ t (1 : ℝ) = 0 := by rw [mfderiv_eq_fderiv]; exact h0
          rw [h2.mfderiv] at h3
          exact p.immersion t (congrArg Prod.fst ((bijective_differential
            (c.isLocalDiffeomorph (p t, 0)) (by simp)).1 (h3.trans (map_zero _).symm)))
    have he : (fun t => L (u, t)) = γ.toFun := funext fun t => (hγ t).symm
    refine ⟨fun t => ?_, fun s t h => γ.injective_mod s t (by rwa [hγ, hγ]), ?_⟩
    · rw [he]
      have := γ.immersion t
      rwa [mfderiv_eq_fderiv] at this
    · rw [disjoint_left, show (range fun t => L (u, t)) = range γ.toFun by rw [he],
        ← γ.periodic.image_Icc one_pos (-(1 / 2))]
      rintro _ ⟨t, ht, rfl⟩ hxK
      rw [hγ, (hLC u t ⟨ht.1, by linarith [ht.2]⟩).self_of_nhds] at hxK
      have hlevel : ∀ x : F, c.toFun (x, (0 : ℝ)) ∉ K := fun x hx => by
        obtain ⟨w, ⟨-, hw⟩, hw'⟩ := hKs hx
        exact (ne_of_gt (mem_Ioi.1 hw)) (Prod.ext_iff.1 (c.injective hw')).2
      rcases hcases t with h | h
      · simp only [hC, if_pos (h.trans_le hl1)] at hxK
        rcases hzball u hu t with hb | ⟨θ', hθ'⟩
        · exact hΦout _ ⟨hb, hstrip t h⟩ (.inl hxK)
        · rw [hθ', hedge] at hxK
          exact hlevel _ hxK
      · rw [hCp u t h (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)] at hxK
        exact hlevel _ hxK
  obtain ⟨A, hA, hAp, hAf, hA0, hA1⟩ := exists_family_concat (a := fun u t => L (u, t))
    (b₀ := fun u => a₁ (1 - u)) (K := K) (contMDiff_iff_contDiff.1 hL) hLper hstage₂
    (ha₁s.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
    (fun u t => by simp only [ha₁, p.periodic t]) (fun u _ => hstage₁ _) (by
      -- the spun curve is the twisted one
      have hkey : ∀ t ∈ Icc (-(1 / 2) : ℝ) (-(1 / 2) + 1), L (1, t) = a₁ 1 t := fun t ht => by
        rw [(hLC 1 t ht).self_of_nhds]
        have hexp : exp (1 * log l) = l := by rw [one_mul, exp_log hl]
        simp only [ha₁, hC]
        split_ifs with h
        · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
          rw [show z (1, t) = edgePoint (θ (4 * t)) by simp [hz], hedge, hφθ,
            show p t = e 1 (0, 4 * t / l) by
              simp only [he_def, hexp]
              rw [mul_div_cancel₀ _ hl.ne', ← hfib (4 * t) ⟨h₁.le, h₂.le⟩,
                mul_div_cancel_left₀ t (four_ne_zero (α := ℝ))],
            Band.twist_apply (he 1)]
          simp [Band.shear, he_def, exp_log hl, mul_div_cancel₀ _ hl.ne']
        · rw [not_lt] at h
          suffices hfix : Band.twist (e 1) n (p t) = p t by simp only [hp₀, hfix]
          by_cases hr : p t ∈ range (e 1)
          · obtain ⟨w, hw⟩ := hr
            rw [← hw, Band.twist_apply (he 1)]
            obtain ⟨m, hm⟩ := Band.exists_step_eq (s := w.2) fun hw2 => by
              have hin : |l * w.2| ≤ l / 2 := by
                rw [abs_mul, abs_of_pos hl]
                nlinarith [abs_le.2 ⟨hw2.1, hw2.2⟩]
              simp only [he_def, hexp] at hw
              have ht4 : |t| ≤ 1 / 2 := abs_le.2 ⟨ht.1, by linarith [ht.2]⟩
              rcases h.eq_or_lt with heq | hlt
              · have := hfib (4 * t) (abs_le.1 heq.ge)
                rw [mul_div_cancel_left₀ t (four_ne_zero (α := ℝ))] at this
                have := (b.isAnnularBand.injective_mod _ _ (hw.trans this)).1
                simp only at this
                rw [this, ← heq] at hin
                linarith
              · rw [abs_mul, abs_of_pos (four_pos (α := ℝ))] at hlt
                refine hoff (if 0 ≤ t then t else t + 1) ?_ ⟨_, ⟨mem_univ _,
                  abs_le.1 (hin.trans (by linarith))⟩, hw.trans ?_⟩
                · split_ifs with h0
                  · rw [abs_of_nonneg h0] at hlt ht4
                    exact ⟨by linarith, by linarith⟩
                  · rw [abs_of_neg (not_le.1 h0)] at hlt ht4
                    exact ⟨by linarith, by linarith⟩
                · split_ifs
                  exacts [rfl, (p.periodic t).symm]
            simp only [he_def, Band.shear, hm]
            have hper := b.isAnnularBand.apply_add_int w.1 (exp (1 * log l) * w.2) (n * m)
            push_cast at hper
            exact hper
          · rw [Band.twist_of_notMem hr]
      rw [sub_zero, ← (show Periodic (fun t => L (1, t)) 1 from hLper 1).image_Icc one_pos
        (-(1 / 2)), ← (show Periodic (a₁ 1) 1 from fun t => by simp only [ha₁, p.periodic t]
          ).image_Icc one_pos (-(1 / 2))]
      exact image_congr hkey)
  refine ⟨A, hA, hAp, hAf, hA0.trans ?_, hA1.trans ?_⟩
  · rw [show (fun x => c.toFun (x, (0 : ℝ))) '' p.range = range p₀ by
        rw [SimpleClosedCurve.range, ← range_comp]; rfl,
      ← (show Periodic (fun t => L (0, t)) 1 from hLper 0).image_Icc one_pos (-(1 / 2)),
      ← (show Periodic p₀ 1 from fun t => by simp only [hp₀, p.periodic t]).image_Icc one_pos
        (-(1 / 2))]
    refine image_congr fun t ht => ?_
    rw [(hLC 0 t ht).self_of_nhds]
    simp only [hC]
    split_ifs with h
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 h
      rw [show z (0, t) = 1 by simp [hz], hedge0, ← hfib _ ⟨h₁.le, h₂.le⟩,
        mul_div_cancel_left₀ t (four_ne_zero (α := ℝ))]
    · rfl
  · rw [hq, SimpleClosedCurve.range, ← range_comp, ← range_comp, sub_self]
    refine congrArg range (funext fun t => ?_)
    simp [ha₁, he_def]

end Canon.LayerCollar

end
