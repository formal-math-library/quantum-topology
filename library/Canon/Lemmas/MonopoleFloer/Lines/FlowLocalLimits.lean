/-
Local limits of flows on cylinders whose metrics converge.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FlowEquation
import Canon.Lemmas.MonopoleFloer.Lines.MovingPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FormSequence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# Local limits of flows on moving cylinders

A pair in temporal gauge on a cylinder is a path of pairs on the slices.  If its speed is bounded
and the monopole equations hold up to a bounded one-form, then its energy is bounded.  So such paths
have local limits if the metrics of the cylinders and the one-forms converge.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.hasLocalLimit_of_isSupClose`: the metrics of a family.
* `FurtherProofs.MonopoleKnot.DataPath.hasLocalLimit_of_isLineFlow`: **moving cylinders.**
-/

open scoped ContDiff Manifold Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable (D : SliceDatum)

/-- The energy of a pair in temporal gauge is bounded by its speed. -/
private theorem exists_energy_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : Λ → D.metric.cylinder.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set Λ}
    (hK : IsCompact K) {a a' c' c : ℝ} (ha : a < a') (hac : a ≤ c) (hc : c' < c) (R E : ℝ) :
    ∃ B, ∀ l ∈ K, ∀ z, IsSmoothFamily z → (∀ p ∈ Icc a c ×ˢ univ,
      ‖D.spinc.theory.equation (G l) (D.pathEquiv (0, z)) p‖ ≤ R) →
      ∫ r in a..c, fieldNorm D.frame 0 (timeDeriv 1 z r) ^ 2 ≤ E →
      ∫ p in Icc a' c' ×ˢ univ, (D.spinc.energyDensity (fun q => (D.pathEquiv (0, z) q).fst) p +
        ‖(D.pathEquiv (0, z) p).snd‖ ^ 4) ∂D.metric.cylinder.volume ≤ B := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  set V := D.metric.cylinder.volume with hV
  have hL : IsCompact (Icc a' c' ×ˢ (univ : Set D.Slice)) := isCompact_Icc.prod isCompact_univ
  have hQ : IsCompact (Icc a c ×ˢ (univ : Set D.Slice)) := isCompact_Icc.prod isCompact_univ
  have hLQ : Icc a' c' ×ˢ (univ : Set D.Slice) ⊆ interior (Icc a c ×ˢ univ) := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono (Icc_subset_Ioo ha hc) subset_rfl
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ⊤) hL.isClosed hLQ
  have hχc : HasCompactSupport χ := HasCompactSupport.intro hQ hχ0
  obtain ⟨C, hC⟩ := D.spinc.exists_integral_norm_spinor_pow_le hG hK χ.contMDiff hχc (R ^ 2)
  obtain ⟨b, hb, hbe⟩ := D.spinc.exists_energyDensity_le hG hK hL
  refine ⟨V.real (Icc a' c' ×ˢ univ) * (2 * b ^ 2 * R ^ 2) + (2 * b ^ 2 + 1) * C + b ^ 2 * E,
    fun l hl z hz hR hE => ?_⟩
  set v := D.pathEquiv (0, z)
  have hv : D.spinc.pairs.IsSmooth v := isSmooth_pathEquiv.2
    (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2))
  have hφ : Continuous fun p => ‖(v p).snd‖ := (MetricBundle.isSmooth_prod.1 hv).2.continuous_norm
  have hw : IsSmoothFamily (timeDeriv 1 z) := MonopoleFloer.isSmoothFamily_timeDeriv hz 1
  let g (p : ℝ × D.Slice) : ℝ :=
    ‖(timeDeriv 1 z p.1).2 p.2‖ ^ 2 + ∑ i, (timeDeriv 1 z p.1).1 p.2 i ^ 2
  have hg0 (p : ℝ × D.Slice) : 0 ≤ g p := by positivity
  have hg : Continuous g := (hw.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hw.1.continuous).pow 2)
  have hf : Continuous fun p => χ p ^ 4 * ‖(v p).snd‖ ^ 4 :=
    (χ.contMDiff.continuous.pow 4).mul (hφ.pow 4)
  have hf0 (p : ℝ × D.Slice) : 0 ≤ χ p ^ 4 * ‖(v p).snd‖ ^ 4 := by positivity
  have h1 : ∫ p, χ p ^ 4 * ‖(v p).snd‖ ^ 4 ∂V ≤ C := by
    refine hC l hl v hv ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun p => by positivity)
      ((continuous_const.mul ((χ.contMDiff.continuous.pow 4).mul (continuous_const.add
        (hφ.pow 2)))).integrable_of_hasCompactSupport (HasCompactSupport.intro hQ fun p hp => by
          simp [hχ0 p hp])) (.of_forall fun p => ?_)
    by_cases hp : p ∈ Icc a c ×ˢ univ
    · have h2 := pow_le_pow_left₀ (norm_nonneg _) (hR p hp) 2
      have h3 : 0 ≤ χ p ^ 4 := by positivity
      have h4 : 0 ≤ R ^ 2 * (χ p ^ 4 * ‖(v p).snd‖ ^ 2) := by positivity
      beta_reduce
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    · simp [hχ0 p hp]
  have h2 : ∫ p in Icc a c ×ˢ univ, g p ∂V ≤ E := by
    refine le_of_eq_of_le ?_ hE
    rw [hV, MetricFrame.volume_cylinder, setIntegral_prod, intervalIntegral.integral_of_le hac,
      integral_Icc_eq_integral_Ioc]
    · refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      beta_reduce
      rw [Measure.restrict_univ, fieldNorm_zero_sq]
      rfl
    · rw [← MetricFrame.volume_cylinder]
      exact hg.continuousOn.integrableOn_compact hQ
  have h3 (p : ℝ × D.Slice) (hp : p ∈ Icc a' c' ×ˢ univ) :
      D.spinc.energyDensity (fun q => (v q).fst) p + ‖(v p).snd‖ ^ 4 ≤
        2 * b ^ 2 * R ^ 2 + (2 * b ^ 2 + 1) * (χ p ^ 4 * ‖(v p).snd‖ ^ 4) + b ^ 2 * g p := by
    have h4 : χ p = 1 := hχ1.self_of_nhdsSet p hp
    have h5 := pow_le_pow_left₀ (norm_nonneg _) (hR p (interior_subset (hLQ hp))) 2
    have h6 := hbe l hl p hp v hv
    have h7 (i : Fin 3) : D.spinc.curvature (fun q => (v q).fst) 0 i.succ p =
        (timeDeriv 1 z p.1).1 p.2 i / 2 := by
      refine (curvature_toPath_zero D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
        (contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)) i).trans ?_
      have h8 := (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hz p.1 p.2).1 i).deriv
      rw [h8]
      exact (congrArg _ (frameDeriv_fun_const D.frame i (0 : ℝ) p.2)).trans (sub_zero _)
    have h8 (i : Fin 3) := add_nonneg (sq_nonneg ((timeDeriv 1 z p.1).1 p.2 i / 2))
      (sq_nonneg (2 * b * ((timeDeriv 1 z p.1).1 p.2 i / 2) +
        D.spinc.curvature (fun q => (v q).fst) (i + 1).succ (i + 2).succ p))
    have h9 := mul_le_mul_of_nonneg_left h5 (sq_nonneg b)
    have h10 : 0 ≤ b ^ 2 * ‖(timeDeriv 1 z p.1).2 p.2‖ ^ 2 := by positivity
    simp only [SpincBundle.energyDensity, SpincBundle.chargeDensity, h7, Fin.sum_univ_three,
      h4, g] at h6 ⊢
    linarith [h8 0, h8 1, h8 2]
  have hi {h : ℝ × D.Slice → ℝ} (hh : Continuous h) : IntegrableOn h (Icc a' c' ×ˢ univ) V :=
    hh.continuousOn.integrableOn_compact hL
  calc _ ≤ ∫ p in Icc a' c' ×ˢ univ, (2 * b ^ 2 * R ^ 2 +
          (2 * b ^ 2 + 1) * (χ p ^ 4 * ‖(v p).snd‖ ^ 4) + b ^ 2 * g p) ∂V :=
        integral_mono_of_nonneg (.of_forall fun p => add_nonneg
          (Finset.sum_nonneg fun i _ => by positivity) (by positivity)) (hi (by fun_prop))
            ((ae_restrict_mem hL.measurableSet).mono h3)
    _ = V.real (Icc a' c' ×ˢ univ) * (2 * b ^ 2 * R ^ 2) + (2 * b ^ 2 + 1) *
        ∫ p in Icc a' c' ×ˢ univ, χ p ^ 4 * ‖(v p).snd‖ ^ 4 ∂V +
          b ^ 2 * ∫ p in Icc a' c' ×ˢ univ, g p ∂V := by
        rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_add (hi (by fun_prop))
          (hi (by fun_prop)), setIntegral_const, smul_eq_mul, integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        gcongr
        · refine (setIntegral_le_integral (hf.integrable_of_hasCompactSupport
            (HasCompactSupport.intro hQ fun p hp => by simp [hχ0 p hp])) (.of_forall hf0)).trans h1
        · exact (setIntegral_mono_set (hg.continuousOn.integrableOn_compact hQ) (.of_forall hg0)
            (hLQ.trans interior_subset).eventuallyLE).trans h2

/-- One-forms on the slices which converge are values of the equations which converge. -/
private theorem tendstoSmoothlyAt_form {f : ℕ → ℝ × D.Slice → Fin 3 → ℝ}
    {f₀ : ℝ × D.Slice → Fin 3 → ℝ} {x : ℝ × D.Slice}
    (h : TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) atTop f f₀ x) :
    D.spinc.targets.TendstoSmoothlyAt atTop
      (fun n => D.pathEquiv (0, fun r => (fun y => f n (r, y), 0)))
      (D.pathEquiv (0, fun r => (fun y => f₀ (r, y), 0))) x := by
  let e (i : Fin 3) : ℝ × D.Slice → PairSpace :=
    D.pathEquiv (0, fun _ => (fun _ => Pi.single i 1, 0))
  have h1 (i : Fin 3) : D.spinc.targets.IsSmooth (e i) :=
    isSmooth_targets.2 (isSmooth_pathEquiv.2 (contMDiff_const (c := (0, Pi.single i 1, 0))))
  have h2 (f : ℝ × D.Slice → Fin 3 → ℝ) (p : ℝ × D.Slice) :
      D.pathEquiv (0, fun r => (fun y => f (r, y), 0)) p = ∑ i, f p i • e i p := by
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero p.2
    have h3 : toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 p.2 = 0 :=
      (hr 0).trans (zero_mul _)
    rw [Fin.sum_univ_three]
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun j => ?_) ?_)
    · refine Fin.cases ?_ (fun j => ?_) j
      · show (0 : ℝ) = f p 0 * 0 + f p 1 * 0 + f p 2 * 0
        ring
      · show f p j / 2 = f p 0 * ((Pi.single 0 1 : Fin 3 → ℝ) j / 2) +
          f p 1 * ((Pi.single 1 1 : Fin 3 → ℝ) j / 2) + f p 2 * ((Pi.single 2 1 : Fin 3 → ℝ) j / 2)
        fin_cases j <;> simp [div_eq_mul_inv]
    · show toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 p.2 = f p 0 •
        toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 p.2 + f p 1 •
        toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 p.2 + f p 2 •
        toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 p.2
      simp [h3]
  set k := D.metric.cylinder.index x
  have h3 (f : ℝ × D.Slice → Fin 3 → ℝ) (p : ℝ × D.Slice) :
      D.spinc.targets.read k (D.pathEquiv (0, fun r => (fun y => f (r, y), 0))) p =
        ∑ i, f p i • D.spinc.targets.read k (e i) p := by
    simp only [MetricBundle.read, h2, map_sum, map_smul]
  exact (h.comp₂ (tendstoNearM_const (D.metric.cylinder.isOpen_source k)
    (D.metric.cylinder.mem_source_index x) (contMDiffOn_pi_space.2 fun i => h1 i k))
      (Φ := fun a b => ∑ i, a i • b i) (by fun_prop)).congr univ_mem
        (.of_forall fun n p _ => h3 (f n) p) fun p _ => h3 f₀ p

/-- **Local limits of pairs in temporal gauge** whose speed is bounded, for metrics and one-forms
which converge. -/
theorem hasLocalLimit_of_isSupClose {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : Λ → D.metric.cylinder.Stretch} (hG : MetricFrame.IsSmoothFamily G) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) {a c : ℝ} {f : ℕ → ℝ × D.Slice → Fin 3 → ℝ}
    {f₀ : ℝ × D.Slice → Fin 3 → ℝ}
    (hf : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (f n))
    (hf₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ f₀)
    (h : ∀ K ⊆ Ioo a c ×ˢ univ, IsCompact K → ∀ k,
      IsSupClose (InstantonFloer.cylinderFrame D.frame) K k atTop f fun _ => f₀)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ n, IsSmoothFamily (z n))
    (heq : ∀ᶠ n in atTop, ∀ p ∈ Icc a c ×ˢ univ,
      D.spinc.theory.equation (G (l n)) (D.pathEquiv (0, z n)) p +
        D.pathEquiv (0, fun r => (fun y => f n (r, y), 0)) p = 0)
    {E : ℝ} (hE : ∀ᶠ n in atTop, ∫ r in a..c,
      fieldNorm D.frame 0 (timeDeriv 1 (z n) r) ^ 2 ≤ E) {x : ℝ × D.Slice} (hx : x.1 ∈ Ioo a c) :
    D.spinc.HasLocalLimit (fun n => D.pathEquiv (0, z n)) x := by
  have he := InstantonFloer.isLocalFrameOn_cylinderFrame D.isLocalFrameOn
  obtain ⟨a₂, ha₂, hax⟩ := exists_between hx.1
  obtain ⟨a₁, ha₁, ha₁₂⟩ := exists_between ha₂
  obtain ⟨c₂, hxc, hc₂⟩ := exists_between hx.2
  obtain ⟨c₁, hc₁₂, hc₁⟩ := exists_between hc₂
  have hac : a₁ ≤ c₁ := (ha₁₂.trans (hax.trans (hxc.trans hc₁₂))).le
  have hK : IsCompact (Icc a₁ c₁ ×ˢ (univ : Set D.Slice)) := isCompact_Icc.prod isCompact_univ
  have hK' : Icc a₁ c₁ ×ˢ (univ : Set D.Slice) ⊆ Ioo a c ×ˢ univ :=
    prod_mono (Icc_subset_Ioo ha₁ hc₁) subset_rfl
  have hKx : Icc a₂ c₂ ×ˢ (univ : Set D.Slice) ∈ 𝓝 x :=
    prod_mem_nhds (Icc_mem_nhds hax hxc) univ_mem
  obtain ⟨C, hC⟩ := (h _ hK' hK 0).eventually_le_limit he hf hf₀ hK
  obtain ⟨B, hB⟩ := D.exists_energy_le hG hl.isCompact_insert_range ha₁₂ hac hc₁₂ C E
  refine SpincBundle.hasLocalLimit_of_tendsto hG hl (fun n => isSmooth_pathEquiv.2
    (contMDiff_const.prodMk_space ((hz n).1.prodMk_space (hz n).2)))
    (isCompact_Icc.prod isCompact_univ) hKx (fun n => isSmooth_targets.2 (isSmooth_pathEquiv.2
      (contMDiff_const.prodMk_space ((hf n).prodMk_space contMDiff_const))))
      (D.tendstoSmoothlyAt_form (tendstoNearM_of_isSupClose he hf hf₀ hKx fun k => ?_))
        (fun n p => ⟨rfl, ?_⟩) (heq.mono fun n hn p hp => hn p ?_) (B := B) ?_
  · exact h _ (prod_mono (Icc_subset_Ioo ha₂ hc₂) subset_rfl) (isCompact_Icc.prod isCompact_univ) k
  · obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero p.2
    exact (hr 0).trans (zero_mul _)
  · exact ⟨⟨ha₂.le.trans hp.1.1, hp.1.2.trans hc₂.le⟩, hp.2⟩
  · filter_upwards [hC, heq, hE] with n h1 h2 h3
    refine hB (l n) (mem_insert_of_mem _ (mem_range_self n)) (z n) (hz n) (fun p hp => ?_)
      (le_trans ?_ h3)
    · rw [eq_neg_of_add_eq_zero_left (h2 p (prod_mono Ioo_subset_Icc_self subset_rfl (hK' hp))),
        norm_neg]
      refine (D.norm_pathEquiv_zero_le _ p).trans ?_
      have h4 : ‖f n p‖₊ ≤ C := enorm_le_coe.1 ((enorm_le_supSize hp).trans h1)
      exact (congrArg (‖f n p‖ + ·) norm_zero).trans_le ((add_zero _).trans_le h4)
    · have h4 := continuous_fieldNorm_sq D.isLocalFrameOn
        (MonopoleFloer.isSmoothFamily_timeDeriv (hz n) 1) 0
      exact intervalIntegral.integral_mono_interval ha₁.le hac hc₁.le
        (.of_forall fun _ => sq_nonneg _) (h4.intervalIntegrable a c)

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **Local limits of flows on moving cylinders** whose speed is bounded.  The frames are those at
the times `σ (l n)`, and small one-forms `b n` perturb the equations. -/
theorem hasLocalLimit_of_isLineFlow [MeasurableSpace Y] [BorelSpace Y] (t : V) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {σ : Λ → ℝ → V}
    (hσ : ContDiff ℝ ∞ fun q : Λ × ℝ => σ q.1 q.2) (hσ' : ∀ l, ContDiff ℝ ∞ (σ l)) {l : ℕ → Λ}
    {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {a c : ℝ} {b : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hb : ∀ n, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => b n q.1 q.2)
    (hb0 : TendsToPath (P.frame t) (Icc a c) (fun n r => (b n r, 0)) 0)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hzs : ∀ n, IsSmoothFamily (z n))
    (hz : ∀ᶠ n in atTop, (P.comp (hσ' (l n))).IsLineFlow
      (fun r _ => (P.form (σ (l n) r) + b n r, 0)) (Icc a c) (z n)) {E : ℝ}
    (hE : ∀ᶠ n in atTop, ∫ r in a..c, fieldNorm (P.frame t) 0
      (timeDeriv 1 (fun r => P.transfer (σ (l n) r) t (z n r)) r) ^ 2 ≤ E)
    {x : ℝ × Y} (hx : x.1 ∈ Ioo a c) : (P.datum t).spinc.HasLocalLimit
      (fun n => (P.datum t).pathEquiv (0, fun r => P.transfer (σ (l n) r) t (z n r))) x := by
  have he := InstantonFloer.isLocalFrameOn_cylinderFrame (P.isLocalFrameOn t)
  have hp : ContMDiff (𝓘(ℝ, Λ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : Λ × ℝ × Y => P.form (σ q.1 q.2.1) q.2.2 := P.contMDiff_form.comp
    ((hσ.comp_contMDiff (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
  have hp' (l : Λ) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun q : ℝ × Y => P.form (σ l q.1) q.2 := hp.comp (contMDiff_const.prodMk contMDiff_id)
  have hb' (n : ℕ) : IsSmoothFamily fun r => ((b n r, 0) : MonopoleFloer.Field Y) :=
    ⟨hb n, contMDiff_const⟩
  have h0 : IsSmoothFamily (0 : ℝ → MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 (K : Set (ℝ × Y)) (hK : K ⊆ Ioo a c ×ˢ univ) (hKc : IsCompact K) (k : ℕ) :
      IsSupClose (InstantonFloer.cylinderFrame (P.frame t)) K k atTop
        (fun n q => P.form (σ (l n) q.1) q.2 + b n q.1 q.2)
          fun _ q => P.form (σ l₀ q.1) q.2 + (0 : Fin 3 → ℝ) := by
    have hac := (hx.1.trans hx.2).le
    have h2 := hb0.isSupClose (P.isLocalFrameOn t) hb' h0 (left_mem_Icc.2 hac)
      (right_mem_Icc.2 hac) hKc hK k
    exact (isSupClose_of_contMDiff he hp hl hKc k).add he (fun n => hp' (l n)) (fun _ => hp' l₀) hb
      (fun _ => contMDiff_const) (h2.clm he (fun n => contMDiff_cylinderField (hb' n))
        (fun _ => contMDiff_cylinderField h0) (.fst ℝ (Fin 3 → ℝ) _))
  simp only [add_zero] at h1
  have h2 : ∀ᶠ n in atTop, ∀ q ∈ Icc a c ×ˢ (univ : Set Y), (P.datum t).spinc.theory.equation
      (P.stretchAlong t (hσ' (l n)))
        ((P.datum t).pathEquiv (0, fun r => P.transfer (σ (l n) r) t (z n r))) q +
        (P.datum t).pathEquiv (0, fun r => (fun y => P.form (σ (l n) r) y + b n r y, 0)) q = 0 :=
    hz.mono fun n hn q hq => hn.equation_eq_zero t hq.1 q.2
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact (P.datum t).hasLocalLimit_of_isSupClose (P.isSmoothFamily_stretchAlong t hσ hσ') hl
    (f := fun n q => P.form (σ (l n) q.1) q.2 + b n q.1 q.2) (f₀ := fun q => P.form (σ l₀ q.1) q.2)
    (fun n => (hp' (l n)).add (hb n)) (hp' l₀) h1
      (fun n => isSmoothFamily_transfer_comp (hσ' (l n)) contDiff_const (hzs n)) h2 hE hx

end DataPath

end FurtherProofs.MonopoleKnot
