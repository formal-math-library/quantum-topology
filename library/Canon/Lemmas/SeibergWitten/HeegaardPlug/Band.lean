/-
The lines below the surface are those of a closed two-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SaddleLines

/-!
# The band below the surface

## Main definitions

* `SeibergWitten.HeegaardPlug.LowerSide.IsBend`: a change of the lines with its one-form.

## Main results

* `SeibergWitten.HeegaardPlug.LowerSide.exists_isBend`: the change exists.
* `SeibergWitten.HeegaardPlug.LowerSide.exists_band`: the bent lines with their one-form.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {time : M → ℝ}
  {line : OpenPartialHomeomorph (S × ℝ) M} {a b : Fin g → Circle → S}

/-- The lines after the change `B` are those of the form `μ + d h`, which is standard near the
saddles. -/
structure LowerSide.IsBend [IsManifold 𝓘(ℝ, ℂ) ∞ S] (L : LowerSide time line a)
    (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ)
    (B : OpenPartialHomeomorph (S × ℝ) (S × ℝ)) (h : S × ℝ → ℝ) (r : Fin g → ℝ) : Prop where
  isSmoothChart : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) B
  source_eq : B.source = {q ∈ line.source | 1 / 2 < q.2}
  target_eq : B.target = {q ∈ line.source | 1 / 2 < q.2}
  snd_eq (q : S × ℝ) : (B q).2 = q.2
  det_pos (q : S × ℝ) (hq : q ∈ B.source) : 0 < (show ℂ × ℝ →L[ℝ] ℂ × ℝ from
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) B q).det
  eventuallyEq (q : S × ℝ) (hq : q ∈ B.source)
    (h : (∀ i, q.1 ∉ (L.annulus i).target) ∨ 9 / 8 < q.2) : B =ᶠ[𝓝 q] id
  contMDiff : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h
  eventually_eq_zero (q : S × ℝ) (hq : (∀ i, q.1 ∉ (L.annulus i).target) ∨ 21 / 16 < q.2) :
    ∀ᶠ q' in 𝓝 q, h q' = 0
  pos (i : Fin g) : 0 < r i
  pullback_eq (i : Fin g) (q : ℂ × ℝ) (hq : q ∈ saddleDomain) (h0 : q.1 ≠ 0) (hr : ‖q.1‖ < r i) :
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (B.symm ∘ line.symm ∘ L.saddle i) (lineForm μ h) q =
      saddleForm q
  eq_self (i : Fin g) (q : S × ℝ) (hq : q ∈ B.source) (hi : q.1 ∈ range (a i)) : B q = q

/-- **The lines can be bent.** -/
theorem LowerSide.exists_isBend [RiemannSurface S] (L : LowerSide time line a)
    (hs : line.source = pageDomain a b ∅ (-1) 4)
    (ha : ∀ i, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} (hμ : IsSmoothForm 𝓘(ℝ, ℂ) μ)
    (hpos : ∀ i, ∀ p ∈ (L.annulus i).target, ∀ v : ℂ, v ≠ 0 → 0 < extDeriv 𝓘(ℝ, ℂ) μ p ![v, I * v])
    (hper : ∀ i, FurtherProofs.TautFoliation.arcIntegral (a i) μ 0 (2 * π) = 0) :
    ∃ B h r, L.IsBend μ B h r := by
  choose f k hf hk hk0 hkp hfk using fun i => exists_annulus_area (L.isSmoothChart_annulus i)
    (L.annulus_source i) (L.det_annulus i) (ha i).contMDiff (ha i).isEmbedding.injective
    (L.image_annulus i) hμ (hpos i) (hper i)
  choose e e' he he' hee hec r hr hkr using fun i => exists_bend (hk i) (hk0 i) (hkp i)
  obtain ⟨F, hF, hF0, hFf⟩ := L.exists_potential hf
  obtain ⟨B, hB, hBs, hBt, hBe, hBe'⟩ := L.exists_spread hs he he' (fun i q hq => (hee i q hq).1)
    (fun i q hq => (hee i q hq).2.1)
  have hh : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun q : S × ℝ => fade (5 / 16) (q.2 - 1) * F q.1 :=
    ((contDiff_fade _).contMDiff.comp (contMDiff_snd.sub contMDiff_const)).mul
      (hF.comp contMDiff_fst)
  refine ⟨B, fun q => fade (5 / 16) (q.2 - 1) * F q.1, fun i => min (r i) (1 / 8), hB, hBs, hBt,
    fun q => by rw [hBe, L.spread_snd], fun q hq => ?_, fun q hq h => ?_, hh, fun q h => ?_,
    fun i => lt_min (hr i) (by norm_num), fun i q hq h0 hqr => ?_, fun i q hq hi => ?_⟩
  · rw [hBs] at hq
    rw [hBe]
    exact L.det_mfderiv_spread hs he (fun i q hq => (hee i q hq).2.2.1) hq.1 hq.2
  · rw [hBs] at hq
    rw [hBe]
    rcases h with h | h
    · exact L.eventually_spread_eq_self hs he hq.1 hq.2 h
    · filter_upwards [line.open_source.mem_nhds hq.1, continuous_snd.continuousAt (lt_mem_nhds h)]
        with q' h1 h2
      have h3 : 9 / 8 < q'.2 := h2
      exact L.spread_eq_self hs he h1 (by linarith) (Or.inr h3.le)
  · rcases h with h | h
    · filter_upwards [continuous_fst.continuousAt (hF0 q.1 h)] with q' hq'
      rw [show F q'.1 = 0 from hq', mul_zero]
    · filter_upwards [continuous_snd.continuousAt (lt_mem_nhds h)] with q' hq'
      have h1 : 21 / 16 < q'.2 := hq'
      rw [fade_eq_zero (by norm_num) (by linarith), zero_mul]
  · have hr' : ‖q.1‖ < r i ∧ ‖q.1‖ < 1 / 8 := lt_min_iff.1 hqr
    have h1 : B.symm ∘ line.symm ∘ L.saddle i =ᶠ[𝓝 q]
        fun q => (L.annulus i (e' i (lineOf q)).1, (lineOf q).2) := by
      filter_upwards [isOpen_saddleDomain.mem_nhds hq, continuous_fst.continuousAt.eventually_ne h0]
        with q' hq' h0'
      have h2 := lineOf_mem_bandDomain hq' h0'
      have h3 : (lineOf q').1 ∈ (L.annulus i).source := (L.annulus_source i).symm ▸ h2.1
      rw [Function.comp_apply, Function.comp_apply, L.saddle_eq i q' hq' h0']
      refine (congrArg B.symm (line.left_inv (L.lineOf_mem_source hs hq' h0'))).trans ?_
      rw [hBe', L.spread_of_mem ((L.annulus i).map_source h3), (L.annulus i).left_inv h3]
    rw [pullback_eq_of_eventuallyEq _ h1]
    have h2 : ∀ᶠ q' in 𝓝 q, fade (5 / 16) ((lineOf q').2 - 1) *
        F (L.annulus i (e' i (lineOf q')).1) = f i (e' i (lineOf q')).1 := by
      filter_upwards [isOpen_saddleDomain.mem_nhds hq, continuous_fst.continuousAt.eventually_ne h0,
        continuous_fst.norm.continuousAt (gt_mem_nhds hr'.2)] with q' hq' h0' (hr1 : ‖q'.1‖ < 1 / 8)
      have h3 := lineOf_mem_bandDomain hq' h0'
      have h4 : |Real.log ‖(lineOf q').1‖| < 1 / 8 := by
        rw [log_norm_lineOf h0', abs_mul, abs_norm]
        have h5 : |q'.2| < 1 := (sq_lt_one_iff_abs_lt_one _).1 (by linarith [hq'.2])
        nlinarith [abs_nonneg q'.2, norm_nonneg q'.1]
      rw [hFf i _ ((he' i).mapsTo h3).1 (abs_log_lt (he i) (he' i) h3 (hee i _ h3).2.1 h4),
        fade_eq_one (by norm_num), one_mul]
      simp only [lineOf]
      nlinarith [sq_nonneg q'.2, norm_nonneg q'.1]
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ : ∃ u, (fun _ => u) = v :=
      ⟨v 0, funext fun j => congrArg v (Subsingleton.elim 0 j)⟩
    exact L.lineForm_eq_saddleForm (he' i) (fun q hq => (hee i q hq).2.2.2) (hf i) (hfk i) hh hq h0
      (hkr i q hq h0 hr'.1) h2 u
  · rw [hBs] at hq
    rw [← L.image_annulus i] at hi
    obtain ⟨θ, hθ, h1⟩ := hi
    have h2 : θ ∈ (L.annulus i).source :=
      (L.annulus_source i).symm ▸ sphere_subset_circleDomain hθ
    have h3 : q.1 ∈ (L.annulus i).target := h1 ▸ (L.annulus i).map_source h2
    have h4 : ‖(L.annulus i).symm q.1‖ = 1 := by
      rw [← h1, (L.annulus i).left_inv h2]
      exact mem_sphere_zero_iff_norm.1 hθ
    rw [hBe, L.spread_of_mem h3, hec i _ (L.mem_bandDomain hs hq.1 hq.2 h3) h4,
      (L.annulus i).right_inv h3]

/-- **The lines of a closed two-form below the surface.** -/
theorem LowerSide.exists_band [T2Space M] [IsManifold (𝓡 3) ∞ M] [RiemannSurface S]
    {o : Manifold.Orientation (𝓡 3) M} (L : LowerSide time line a)
    (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ time)
    (hline : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line)
    (hs : line.source = pageDomain a b ∅ (-1) 4) (ht : ∀ q ∈ line.source, time (line q) = q.2)
    (ho : IsPositiveLine o line) (ha : ∀ i, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)) {D : Set S}
    {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} (hμ : IsSmoothForm 𝓘(ℝ, ℂ) μ)
    (hpos : ∀ p ∉ D, ∀ v : ℂ, v ≠ 0 → 0 < extDeriv 𝓘(ℝ, ℂ) μ p ![v, I * v])
    (hD : ∀ i, Disjoint (L.annulus i).target D)
    (hper : ∀ i, FurtherProofs.TautFoliation.arcIntegral (a i) μ 0 (2 * π) = 0) :
    Nonempty (Band o time line a (⋃ i, (L.annulus i).target) D μ) := by
  obtain ⟨B, h, r, hB⟩ := L.exists_isBend hs ha hμ
    (fun i p hp => hpos p (disjoint_left.1 (hD i) hp)) hper
  -- the bent lines
  let G := B.trans line
  have hG : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) G := hB.isSmoothChart.trans hline
  have hBl : ∀ q ∈ B.source, B q ∈ line.source := fun q hq =>
    (hB.target_eq.subset (B.map_source hq)).1
  have hGs : ∀ q, q ∈ G.source ↔ q ∈ B.source := fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, hBl q hq⟩⟩
  have hGt : ∀ x ∈ line.target, 1 / 2 < time x → x ∈ G.target := by
    intro x hx hx'
    refine ⟨hx, ?_⟩
    have h1 := line.map_target hx
    have h2 := ht _ h1
    rw [line.right_inv hx] at h2
    change line.symm x ∈ B.target
    rw [hB.target_eq]
    exact ⟨h1, h2 ▸ hx'⟩
  have hGT : ∀ q ∈ G.source, time (G q) = q.2 := fun q hq =>
    (ht _ (hBl q hq.1)).trans (hB.snd_eq q)
  have hGo : IsPositiveLine o G := ho.trans hline hB.isSmoothChart hB.det_pos
  -- the saddles
  have hro : ∀ i, IsOpen {q : ℂ × ℝ | ‖q.1‖ < r i} := fun i =>
    isOpen_lt continuous_fst.norm continuous_const
  let σ : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M := fun i => (L.saddle i).restrOpen _ (hro i)
  have hσ : ∀ i, IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (σ i) := fun i =>
    (L.isSmoothChart_saddle i).restrOpen (hro i)
  have hσs : ∀ i, ∀ q, q ∈ (σ i).source ↔ q ∈ saddleDomain ∧ ‖q.1‖ < r i := fun i q => by
    rw [← L.saddle_source i]
    rfl
  have hσd : Pairwise fun i j => Disjoint (σ i).target (σ j).target := fun i j hij =>
    (L.disjoint_saddle hs ht hij).mono inter_subset_left inter_subset_left
  have hη := isSmoothForm_lineForm hμ hB.contMDiff
  -- the one-form
  have hσG : ∀ i, ∀ q ∈ (σ i).source, σ i q ∈ G.target → q.1 ≠ 0 := by
    intro i q hq hqG h0
    refine L.saddle_notMem_target hs ht (i := i) ((hσs i q).1 hq).1.2 ?_
    rw [← h0]
    exact hqG.1
  obtain ⟨θ, hθG, hθσ⟩ := exists_glued_form (f := G) (η := lineForm μ h) hσ hσd
      (χ := saddleForm) (by
    intro i q hq hqG
    have h0 := hσG i q hq hqG
    refine (pullback_comp_apply ((hG.symm.eventually_contMDiffAt hqG).self_of_nhds.mdifferentiableAt
      (by simp)) (((hσ i).eventually_contMDiffAt hq).self_of_nhds.mdifferentiableAt (by simp))
      _).symm.trans ?_
    exact hB.pullback_eq i q ((hσs i q).1 hq).1 h0 ((hσs i q).1 hq).2)
  have h0 : ∀ i, (0 : ℂ × ℝ) ∈ (σ i).source := fun i =>
    (hσs i 0).2 ⟨⟨by simp, by norm_num⟩, by simpa using hB.pos i⟩
  have hax : ∀ i, ∀ y : ℝ, y ^ 2 < 1 / 2 → ((0, y) : ℂ × ℝ) ∈ (σ i).source := fun i y hy =>
    (hσs i _).2 ⟨⟨by simp, hy⟩, by simpa using hB.pos i⟩
  refine ⟨{ bend := B
            form := θ
            saddle := σ
            isSmoothChart_bend := hB.isSmoothChart
            bend_source := hB.source_eq
            bend_target := hB.target_eq
            bend_snd := fun q _ => hB.snd_eq q
            bend_eq := fun q hq hN => (hB.eventuallyEq q hq (hN.imp
              (fun h i hi => h (mem_iUnion.2 ⟨i, hi⟩)) fun h => by linarith)).self_of_nhds
            bend_circle := hB.eq_self
            contDiff_form := fun x hx => ?_
            form_line := fun q hq hN => ?_
            extDeriv_line := fun q hq => (hG.pullback_extDeriv hη hθG ((hGs q).2 hq)).trans
              (congrFun (extDeriv_lineForm hμ hB.contMDiff) q)
            isSmoothChart_saddle := hσ
            saddle_source := h0
            time_saddle := fun i q hq => L.time_saddle i q ((hσs i q).1 hq).1
            form_saddle := fun i q hq v => ?_
            tendsto_saddle := fun i p => ?_
            pos := fun x hx hl hxD v hv => ?_ }⟩
  · by_cases hxl : x ∈ line.target
    · exact hG.contDiffWithinAt_formInChart hη hθG (hGt x hxl hx.1)
    · obtain ⟨i, y, hy, rfl⟩ := L.exists_saddle_eq x hx hxl
      exact (hσ i).contDiffWithinAt_formInChart isSmoothForm_saddleForm (hθσ i)
        ((σ i).map_source (hax i y hy))
  · have h1 : (∀ i, q.1 ∉ (L.annulus i).target) ∨ 11 / 8 ≤ q.2 :=
      hN.imp (fun h i hi => h (mem_iUnion.2 ⟨i, hi⟩)) id
    have h2 := hB.eventuallyEq q hq (h1.imp_right fun h => by linarith)
    have h3 : line =ᶠ[𝓝 q] G := h2.mono fun q' hq' => congrArg line hq'.symm
    have h4 : q ∈ G.source := (hGs q).2 hq
    refine (pullback_eq_of_eventuallyEq θ h3).trans ((pullback_apply_congr
      (hθG _ (G.map_source h4))).trans ((hG.pullback_pullback_symm h4).trans ?_))
    exact lineForm_of_eventually_eq_zero μ
      (hB.eventually_eq_zero q (h1.imp_right fun h => by linarith))
  · have h1 : pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (σ i) θ q = saddleForm q :=
      (pullback_apply_congr (hθσ i _ ((σ i).map_source hq))).trans
        ((hσ i).pullback_pullback_symm hq)
    exact congrArg (fun ν : (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ => ν fun _ => v) h1
  · have h1 : ∀ j, ∀ p ∈ range (a j), Tendsto (fun t => line (B (p, t))) (𝓝[>] 1) (𝓝 (σ j 0)) :=
      fun j p hp => (L.tendsto_line hp).congr' (by
        filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with t ht
        refine congrArg line (hB.eq_self j (p, t) ?_ hp).symm
        rw [hB.source_eq, hs]
        exact ⟨⟨notMem_empty _, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          fun h => absurd h (not_le.2 ht.1), fun h => absurd h (not_le.2 ht.2)⟩,
          by linarith [ht.1]⟩)
    refine ⟨fun h2 => ?_, h1 i p⟩
    by_contra hp
    by_cases h3 : ∃ j, p ∈ range (a j)
    · obtain ⟨j, hj⟩ := h3
      have hij : i ≠ j := fun h => hp (h ▸ hj)
      have h4 := tendsto_nhds_unique h2 (h1 j p hj)
      exact disjoint_left.1 (hσd hij) ((σ i).map_source (h0 i)) (h4 ▸ (σ j).map_source (h0 j))
    · have h4 : ((p, 1) : S × ℝ) ∈ B.source := by
        rw [hB.source_eq, hs]
        exact ⟨⟨notMem_empty _, ⟨by norm_num, by norm_num⟩, fun _ j hj => h3 ⟨j, hj⟩,
          fun h => absurd h (by norm_num)⟩, by norm_num⟩
      have h5 : Tendsto (fun t : ℝ => G (p, t)) (𝓝[>] 1) (𝓝 (G (p, 1))) :=
        ((G.continuousAt ((hGs _).2 h4)).tendsto.comp
          ((Continuous.prodMk_right p).tendsto 1)).mono_left nhdsWithin_le_nhds
      have h6 := tendsto_nhds_unique h2 h5
      refine L.saddle_notMem_target hs ht (i := i) (y := 0) (by norm_num) ?_
      rw [show L.saddle i (0, 0) = G (p, 1) from h6]
      exact (G.map_source ((hGs _).2 h4)).1
  · have hq1 : ∀ q ∈ G.source, q.1 ∈ D → line q = G q := fun q hq hqD =>
      congrArg line (hB.eventuallyEq q ((hGs q).1 hq) (Or.inl fun i hi =>
        disjoint_left.1 (hD i) hi hqD)).self_of_nhds.symm
    have key : ∀ q ∈ G.source, q.1 ∉ D → ∀ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (G q)),
        (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (G q) →
        0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time (G q) (v k)) *
          extDeriv (𝓡 3) θ (G q) ![v (k + 1), v (k + 2)] := fun q hq hqD =>
      hGo.sum_pos hG hq (hT.mdifferentiable (by simp) _)
        (mem_of_superset (G.open_source.mem_nhds hq) hGT)
        ((hG.pullback_extDeriv hη hθG hq).trans (congrFun (extDeriv_lineForm hμ hB.contMDiff) q))
        (by simpa using hpos q.1 hqD 1 one_ne_zero)
    by_cases hxl : x ∈ line.target
    · have hxG := hGt x hxl hx.1
      obtain ⟨q, hq, rfl⟩ : ∃ q ∈ G.source, G q = x := ⟨_, G.map_target hxG, G.right_inv hxG⟩
      exact key q hq (fun hqD => hxD q (hB.source_eq.subset hq.1).1 hqD (hq1 q hq hqD)) v hv
    · obtain ⟨i, y, hy, rfl⟩ := L.exists_saddle_eq x hx hxl
      have hy0 : ((0, y) : ℂ × ℝ) ≠ 0 := fun h => hl i (congrArg (L.saddle i) h)
      have hV : IsPreconnected (σ i).source := by
        have h1 : (σ i).source = ball 0 (min (1 / 4) (r i)) ×ˢ Ioo (-√(1 / 2)) √(1 / 2) := by
          ext q
          rw [hσs, mem_prod, mem_ball_zero_iff, lt_min_iff, mem_Ioo, ← Real.sq_lt]
          exact and_right_comm
        rw [h1]
        exact (convex_ball _ _).isPreconnected.prod isPreconnected_Ioo
      set ε : ℝ := min (1 / 4) (r i) / 2
      have hε : 0 < ε := half_pos (lt_min (by norm_num) (hB.pos i))
      have hε' : ε < 1 / 4 ∧ ε < r i :=
        lt_min_iff.1 (half_lt_self (lt_min (by norm_num) (hB.pos i)))
      have hn : ‖(ε : ℂ)‖ = ε := by rw [norm_real, Real.norm_eq_abs, abs_of_pos hε]
      have h1 : ((ε : ℂ), y) ∈ saddleDomain := ⟨hn.trans_lt hε'.1, hy⟩
      have h2 : ((ε : ℂ), y) ∈ (σ i).source := (hσs i _).2 ⟨h1, hn.trans_lt hε'.2⟩
      have h3 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
      have h4 := L.lineOf_mem_source (i := i) hs h1 h3
      have h5 : σ i ((ε : ℂ), y) =
          line (L.annulus i (lineOf ((ε : ℂ), y)).1, (lineOf ((ε : ℂ), y)).2) :=
        L.saddle_eq i _ h1 h3
      have h6 : σ i ((ε : ℂ), y) ∈ G.target := by
        rw [h5]
        refine hGt _ (line.map_source h4) ?_
        rw [ht _ h4]
        exact (lineOf_mem_bandDomain h1 h3).2.1
      obtain ⟨q, hq, h7⟩ : ∃ q ∈ G.source, G q = σ i ((ε : ℂ), y) :=
        ⟨_, G.map_target h6, G.right_inv h6⟩
      have h8 : q.1 ∉ D := fun hqD => by
        have h9 := congrArg Prod.fst (line.injOn (hB.source_eq.subset hq.1).1 h4
          ((hq1 q hq hqD).trans (h7.trans h5)))
        refine disjoint_left.1 (hD i) ((L.annulus i).map_source ?_) (h9 ▸ hqD)
        rw [L.annulus_source]
        exact (lineOf_mem_bandDomain h1 h3).1
      exact sum_pos_of_saddle (hσ i) Subset.rfl hV hT
        (fun q hq => L.time_saddle i q ((hσs i q).1 hq).1)
        (fun q hq => (hσ i).pullback_extDeriv isSmoothForm_saddleForm (hθσ i) hq) h2
        (fun h => h3 (congrArg Prod.fst h)) (hax i y hy) hy0 (h7 ▸ key q hq h8) v hv

end SeibergWitten.HeegaardPlug
