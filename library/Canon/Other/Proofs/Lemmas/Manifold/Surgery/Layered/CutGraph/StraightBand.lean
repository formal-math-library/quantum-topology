import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.GermBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Bands which straighten crossing curves

Finitely many curves cross a given curve in distinct points. The given curve is then the core of a
band in which every crossing curve is a fibre, run through at unit speed.

## Main results

* `Canon.exists_straightBand`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein.Torus

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] in
/-- A germ of coordinates or its reflection in the first axis preserves orientation. -/
private lemma exists_sign_preservesOrientationAt (o : ManifoldOrientation (𝓡 2) F)
    {κ : ℝ × ℝ → F} (hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ 0)
    (hb : Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      PreservesOrientationAt planeManifoldOrientation o (fun q => κ (q.1, σ * q.2)) 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  rcases preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := o) hb with h | h
  · exact ⟨1, .inl rfl, by simpa using h⟩
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdet : LinearMap.det L.toLinearMap < 0 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
  have hL : PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation) L 0 := by
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv, L.fderiv]
    refine (preservesOrientation_or_neg ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det L.toLinearMap).2 (isUnit_iff_ne_zero.2 hdet.ne)))
      planeOrientation planeOrientation).resolve_left fun h' => ?_
    rw [preservesOrientation_self_iff_det_pos] at h'
    linarith
  refine ⟨-1, .inr rfl, ?_⟩
  rw [show (fun q : ℝ × ℝ => κ (q.1, -1 * q.2)) = κ ∘ L from funext fun q => by simp [L]]
  exact PreservesOrientationAt.comp
    (by rw [map_zero]; exact preservesOrientationAt_neg_left_iff.2 h) hL
      (by rw [map_zero]; exact hs.mdifferentiableAt (by simp))
    L.differentiableAt.mdifferentiableAt

/-- Finitely many curves crossing a curve at distinct points are fibres of a band about it. -/
theorem exists_straightBand (o : ManifoldOrientation (𝓡 2) F) {ι : Type*} [Finite ι]
    (c : ι → SimpleClosedCurve (𝓡 2) F) {α : SimpleClosedCurve (𝓡 2) F} {U : Set F}
    (hU : IsOpen U) (hα : α.range ⊆ U) (ht : ∀ i, α.IsTransverse (c i))
    (hsep : ∀ i j, i ≠ j → Disjoint ((c i).range ∩ (c j).range) α.range) :
    ∃ e w, IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧ (∀ t, e (t, 0) = α t) ∧ e '' strip w ⊆ U ∧
      (∀ i t l, |l| < w → (e (t, l) ∈ (c i).range ↔ α t ∈ (c i).range)) ∧
      ∀ i t φ, c i φ = α t →
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ l, |l| < w → c i (φ + σ * l) = e (t, l) := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  set Z : Set ℝ := Ico (0 : ℝ) 1 ∩ ⋃ i, α.toFun ⁻¹' (c i).range with hZdef
  have hZ : Z.Finite := by
    rw [hZdef, inter_iUnion]
    exact finite_iUnion fun i => (finite_crossings o (ht i).symm 0 1).subset
      (inter_subset_inter_left _ Ico_subset_Icc_self)
  suffices key : ∀ S ⊆ Z, S.Finite → ∃ e w, IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧
      (∀ t, e (t, 0) = α t) ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
      ∀ t ∈ S, (∀ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∀ φ, c i φ = α t → ∀ᶠ l in 𝓝 0, c i (φ + σ * l) = e (t, l)) ∧
        ∀ i, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), e (t + q.1, q.2) ∈ (c i).range → q.1 = 0 by
    obtain ⟨e, w, he, hcore, -, hgerm⟩ := key Z subset_rfl hZ
    have hcoreU : ∀ t, e (t, 0) ∈ U := fun t => hcore t ▸ hα ⟨t, rfl⟩
    have hcl : ∀ i, IsClosed (c i).range := fun i => (c i).isCompact_range.isClosed
    have hcont : ∀ x, ContinuousAt e (x, 0) := fun x =>
      (he.contMDiffAt _ (mk_zero_mem_strip he.pos x)).continuousAt
    have hfr : ∀ (x s : ℝ), e (x, s) = e (Int.fract x, s) := fun x s => by
      conv_lhs => rw [← Int.fract_add_floor x]
      exact he.apply_add_int _ _ _
    have hαfr : ∀ x, α (Int.fract x) = α x := fun x => by
      rw [← hcore, ← hfr, hcore]
    -- near the core a fibre meets a curve only at its crossings
    have hev : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, e (x, l) ∈ U ∧
        ∀ i, e (x, l) ∈ (c i).range → α x ∈ (c i).range := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      have hswap : Tendsto (fun p : ℝ × ℝ => ((p.2, p.1) : ℝ × ℝ)) (𝓝 (0, x)) (𝓝 (x, 0)) :=
        (continuous_snd.prodMk continuous_fst).tendsto _
      refine (hswap.eventually ((hcont x).eventually (hU.mem_nhds (hcoreU x)))).and
        (eventually_all.2 fun i => ?_)
      by_cases hx : α x ∈ (c i).range
      · have hfx : Int.fract x ∈ Z :=
          ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, mem_iUnion.2 ⟨i, by
            rw [mem_preimage]; exact (hαfr x).symm ▸ hx⟩⟩
        have hsh : Tendsto (fun p : ℝ × ℝ => ((p.2 - x, p.1) : ℝ × ℝ)) (𝓝 (0, x)) (𝓝 0) :=
          ((continuous_snd.sub continuous_const).prodMk continuous_fst).tendsto' _ _ (by simp)
        filter_upwards [hsh.eventually ((hgerm _ hfx).2 i)] with p hp hmem
        have hpx : p.2 - x = 0 := hp (by
          rw [show Int.fract x + (p.2 - x) = p.2 - (⌊x⌋ : ℝ) by rw [Int.fract]; ring]
          rwa [← he.apply_add_int (p.2 - (⌊x⌋ : ℝ)) _ ⌊x⌋, sub_add_cancel])
        rwa [sub_eq_zero.1 hpx]
      · filter_upwards [hswap.eventually ((hcont x).eventually
          ((hcl i).isOpen_compl.mem_nhds (show e (x, 0) ∉ (c i).range by rwa [hcore])))]
          with p hp hmem
        exact absurd hmem hp
    choose! σ hσ hσl using fun t ht' i => (hgerm t ht').1 i
    have hfib : ∀ᶠ l in 𝓝 (0 : ℝ), ∀ t ∈ Z, ∀ i φ, c i φ = α t →
        c i (φ + σ t i * l) = e (t, l) := by
      refine (eventually_all_finite hZ).2 fun t ht' => eventually_all.2 fun i => ?_
      by_cases h : α t ∈ (c i).range
      · obtain ⟨φ₀, hφ₀⟩ := h
        filter_upwards [hσl t ht' i φ₀ hφ₀] with l hl φ hφ
        obtain ⟨m, rfl⟩ := (c i).injective_mod φ₀ φ (hφ₀.trans hφ.symm)
        rw [← hl, show φ₀ + m + σ t i * l = φ₀ + σ t i * l + m * 1 by ring]
        exact (c i).periodic.int_mul m _
      · exact .of_forall fun l φ hφ => absurd ⟨φ, hφ⟩ h
    obtain ⟨w', hw', hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hfib)
    have hball' : ∀ l, |l| < min w w' → dist l 0 < w' := fun l hl => by
      simpa [Real.dist_eq] using hl.trans_le (min_le_right _ _)
    have hin : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hmin : (0 : ℝ) < min w w' := lt_min he.pos hw'
    have hfibre : ∀ i t φ, c i φ = α t → Int.fract t ∈ Z ∧ ∀ l, |l| < min w w' →
        c i (φ + σ (Int.fract t) i * l) = e (t, l) := fun i t φ h => by
      have hfx : Int.fract t ∈ Z := ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
        mem_iUnion.2 ⟨i, φ, by rw [h, hαfr]⟩⟩
      refine ⟨hfx, fun l hl => ?_⟩
      rw [hfr t]
      exact (hball (hball' l hl)).2 _ hfx i φ (h.trans (hαfr t).symm)
    refine ⟨e, min w w', he.mono hmin (min_le_left _ _), hcore, ?_, fun i t l hl => ⟨fun h => ?_,
      fun ⟨φ, h⟩ => ⟨_, (hfibre i t φ h).2 l hl⟩⟩, fun i t φ h =>
      ⟨_, hσ _ (hfibre i t φ h).1 i, (hfibre i t φ h).2⟩⟩
    · rintro _ ⟨⟨x, l⟩, hl, rfl⟩
      rw [hfr]
      exact ((hball (hball' l hl)).1 _ (hin x)).1
    · rw [hfr] at h
      exact hαfr t ▸ ((hball (hball' l hl)).1 _ (hin t)).2 i h
  intro S hSZ hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨e, he, hcore, hpos⟩ := α.exists_band o planeOrientation
    exact ⟨e, 1, he.isBandOn one_pos, hcore, fun q _ => hpos q,
      fun t h => absurd h (notMem_empty t)⟩
  | @insert t₀ S h₀ hS ih =>
    obtain ⟨e, w, he, hcore, hpos, hgerm⟩ := ih ((subset_insert _ _).trans hSZ)
    obtain ⟨ht₀, i₀, φ₀, hφ₀⟩ : t₀ ∈ Ico (0 : ℝ) 1 ∧ ∃ i φ, c i φ = α t₀ := by
      simpa [hZdef, SimpleClosedCurve.range] using hSZ (mem_insert t₀ S)
    have huniq : ∀ i, α t₀ ∈ (c i).range → i = i₀ := fun i hi => by_contra fun hne =>
      disjoint_left.1 (hsep i i₀ hne) ⟨hi, φ₀, hφ₀⟩ ⟨t₀, rfl⟩
    obtain ⟨κ, r, hr, -, hax, hay, hκ⟩ := exists_cornerChart o (ht i₀) hφ₀.symm isOpen_univ
      (mem_univ (α t₀))
    obtain ⟨hκs, hκb, -⟩ := hκ 0 (Metric.mem_ball_self hr)
    obtain ⟨σ, hσ, hgpos⟩ := exists_sign_preservesOrientationAt o hκs hκb
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    set g : ℝ × ℝ → F := fun q => κ (q.1, σ * q.2) with hg
    have hgs : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g q := by
      have hL : Tendsto (fun q : ℝ × ℝ => ((q.1, σ * q.2) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).tendsto' _ _ (by simp)
      filter_upwards [hL.eventually (Metric.ball_mem_nhds 0 hr)] with q hq
      exact (hκ _ hq).1.comp q
        (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffAt
    have haxis : ∀ᶠ u in 𝓝 0, g (u, 0) = e (t₀ + u, 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with u hu
      rw [hg, hcore]
      simpa using hax u (by simpa [Real.dist_eq] using hu)
    obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ t ∈ S, 2 * ρ ≤ |t - t₀ - round (t - t₀)| := by
      have hpos' : ∀ t ∈ S, 0 < |t - t₀ - round (t - t₀)| := fun t ht' => by
        rw [abs_pos, sub_ne_zero]
        intro h
        have htI := (hSZ (mem_insert_of_mem _ ht')).1
        have hm : round (t - t₀) = 0 := int_eq_zero_of_abs_lt (m := round (t - t₀))
          (by rw [← h, abs_lt]; constructor <;> linarith [htI.1, htI.2, ht₀.1, ht₀.2])
        rw [hm, Int.cast_zero, sub_eq_zero] at h
        exact h₀ (h ▸ ht')
      have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ t ∈ S, 2 * ρ < |t - t₀ - round (t - t₀)| :=
        (eventually_all_finite hS).2 fun t ht' =>
          ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
            (gt_mem_nhds (hpos' t ht'))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
      exact ⟨ε / 2, by positivity, fun t ht' => (@hb (ε / 2)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith) t ht').le⟩
    obtain ⟨e', w', he', hcore', hpos', hnew, hold⟩ :=
      he.exists_insert_germ hpos hgs hgpos haxis hρ
    refine ⟨e', w', he', fun t => (hcore' t).trans (hcore t), hpos', fun t ht' => ?_⟩
    rcases mem_insert_iff.1 ht' with rfl | ht'
    · have hax' : Tendsto (fun l : ℝ => ((0, l) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
        (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
      refine ⟨fun i => ⟨σ, hσ, fun φ hφ => ?_⟩, fun i => ?_⟩
      · obtain rfl := huniq i ⟨φ, hφ⟩
        obtain ⟨m, rfl⟩ := (c i).injective_mod φ₀ φ (hφ₀.trans hφ.symm)
        filter_upwards [hax'.eventually hnew, Metric.ball_mem_nhds (0 : ℝ) hr] with l hl hlr
        rw [← add_zero t, hl, hg, show φ₀ + m + σ * l = φ₀ + σ * l + m * 1 by ring]
        refine ((c i).periodic.int_mul m _).trans (hay _ ?_).symm
        rcases hσ with rfl | rfl <;> simpa [Real.dist_eq] using hlr
      · by_cases hi : α t ∈ (c i).range
        · obtain rfl := huniq i hi
          have hL : Tendsto (fun q : ℝ × ℝ => ((q.1, σ * q.2) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
            (continuous_fst.prodMk (continuous_const.mul continuous_snd)).tendsto' _ _ (by simp)
          filter_upwards [hnew, hL.eventually (Metric.ball_mem_nhds 0 hr)] with q hq hqr hmem
          obtain ⟨u, hu⟩ := hmem
          exact (hκ _ hqr).2.2.2.2 u (hu.trans hq)
        · have hc : ContinuousAt (fun q : ℝ × ℝ => e' (t + q.1, q.2)) 0 :=
            ContinuousAt.comp' (by
              rw [show ((t + (0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2) : ℝ × ℝ) = (t, 0) by simp]
              exact (he'.contMDiffAt _ (mk_zero_mem_strip he'.pos t)).continuousAt)
              ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousAt
          filter_upwards [hc.eventually ((c i).isCompact_range.isClosed.isOpen_compl.mem_nhds
            (show e' (t + (0 : ℝ × ℝ).1, (0 : ℝ × ℝ).2) ∉ (c i).range by
              simpa [hcore', hcore] using hi))] with q hq hmem
          exact absurd hmem hq
    · obtain ⟨hσ', hcl⟩ := hgerm t ht'
      refine ⟨fun i => ?_, fun i => ?_⟩
      · obtain ⟨σ', hσ'', hl⟩ := hσ' i
        exact ⟨σ', hσ'', fun φ hφ => (hl φ hφ).mono fun l hl' =>
          hl'.trans (hold t l (le_trans (by linarith) (hfar t ht'))).symm⟩
      · filter_upwards [hcl i, Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with q hq hqr hmem
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hqr
        refine hq ?_
        rwa [← hold (t + q.1) q.2 ?_]
        have h₁ := round_le (t - t₀) (round (t + q.1 - t₀))
        have h₂ := abs_sub_le (t - t₀) (t + q.1 - t₀) (round (t + q.1 - t₀))
        rw [show t - t₀ - (t + q.1 - t₀) = -q.1 by ring, abs_neg] at h₂
        linarith [hfar t ht', hqr.1]

end Canon
