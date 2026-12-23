/-
The volume lost at a surgery on necks.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Existence.Step.CapMetric
import Canon.Lemmas.Riemannian.Surgery.Necks.Volume

/-!
# The volume lost at a surgery

Each unit of axial length of a neck of scale `Q` contributes a volume of order `Q^(-n/2)`, so half
of a neck of quality `δ` has a volume of order `δ⁻¹ Q^(-n/2)`.  The core of a cap glued to the neck
has only a volume of order `Q^(-3/2)`.  Hence, for good necks, a surgery that discards one half of
each neck lowers the volume by at least `∑ Q^(-3/2)`.

* `Riemannian.Surgery.IsNeck.natCast_mul_le_volumeMeasure_half_neck`: the volume of a long half.
* `Riemannian.Surgery.IsCapped.exists_volumeMeasure_add_le`: the volume lost at a surgery.
-/

open scoped Manifold ContDiff RealInnerProductSpace Pointwise ENNReal
open Bundle MeasureTheory Set Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open MetricSurgery (surgered)

section Half

variable {n : ℕ}

/-- The band of axial length one at distance `k` inside the middle sphere. -/
private def band (n : ℕ) (k : ℕ) : Set (Space n) :=
  {x | Real.exp (-((k : ℝ) + 1)) < ‖x‖ ∧ ‖x‖ < Real.exp (-(k : ℝ))}

private theorem isOpen_band (n k : ℕ) : IsOpen (band n k) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The bands are scaled copies of the first. -/
private theorem volume_band (n k : ℕ) :
    volume (band n k) = ENNReal.ofReal (Real.exp (-(k : ℝ)) ^ n) * volume (band n 0) := by
  have h : band n k = Real.exp (-(k : ℝ)) • band n 0 := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (Real.exp_ne_zero _)]
    simp only [band, Set.mem_ofPred_eq, norm_smul, norm_inv, Real.norm_eq_abs, Real.abs_exp,
      ← div_eq_inv_mul, lt_div_iff₀ (Real.exp_pos _), div_lt_iff₀ (Real.exp_pos _),
      ← Real.exp_add]
    norm_num [add_comm]
  rw [h, Measure.addHaar_smul_of_nonneg _ (Real.exp_pos _).le, finrank_euclideanSpace_fin]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {ε Q : ℝ} {φ : Space n → M}

/-- **A half of a long neck has a large volume**: one multiple of `Q^(-n/2)` for each unit of
axial length. -/
theorem IsNeck.natCast_mul_le_volumeMeasure_half_neck (h : IsNeck g ε Q φ) (hε : ε ≤ 1) {N : ℕ}
    (hN : (N : ℝ) ≤ ε⁻¹) :
    (N : ℝ≥0∞) * (ENNReal.ofReal (√Q ^ n)⁻¹ *
        volume {x : Space n | Real.exp (-1) < ‖x‖ ∧ ‖x‖ < 1}) ≤
      Riemannian.volumeMeasure g (φ '' {x ∈ shell n ε⁻¹ | ‖x‖ < 1}) := by
  have h0 : {x : Space n | Real.exp (-1) < ‖x‖ ∧ ‖x‖ < 1} = band n 0 := by simp [band]
  have hsub : ∀ k < N, band n k ⊆ {x ∈ shell n ε⁻¹ | ‖x‖ < 1} := fun k hk x hx => by
    have hk' : (k : ℝ) + 1 ≤ ε⁻¹ := le_trans (by exact_mod_cast hk) hN
    have h1 : ‖x‖ < 1 := hx.2.trans_le (Real.exp_le_one_iff.2 (by simp))
    exact ⟨⟨(Real.exp_le_exp.2 (neg_le_neg hk')).trans_lt hx.1,
      h1.trans (Real.one_lt_exp_iff.2 (inv_pos.2 h.quality_pos))⟩, h1⟩
  have hshell : ∀ k < N, band n k ⊆ shell n ε⁻¹ := fun k hk x hx => (hsub k hk hx).1
  have hd : ((Finset.range N : Finset ℕ) : Set ℕ).PairwiseDisjoint fun k => φ '' band n k := by
    intro k hk l hl hkl
    refine (Set.disjoint_left.2 fun x hxk hxl => ?_).image h.injOn (hshell k (by simpa using hk))
      (hshell l (by simpa using hl))
    rcases lt_or_gt_of_ne hkl with hlt | hlt
    · exact absurd (hxl.2.trans_le (Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hlt))))
        hxk.1.not_gt
    · exact absurd (hxk.2.trans_le (Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast hlt))))
        hxl.1.not_gt
  have hm : ∀ k ∈ Finset.range N, MeasurableSet (φ '' band n k) := fun k hk =>
    (isOpen_band n k).measurableSet.image_of_continuousOn_injOn
      (h.contMDiffOn.continuousOn.mono (hshell k (Finset.mem_range.1 hk)))
      (h.injOn.mono (hshell k (Finset.mem_range.1 hk)))
  refine le_trans ?_ (measure_mono
    (iUnion₂_subset fun k hk => image_mono (hsub k (Finset.mem_range.1 hk))))
  rw [measure_biUnion_finset hd hm]
  refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun k hk =>
    h.le_volumeMeasure_image hε (isOpen_band n k).measurableSet (hshell k (Finset.mem_range.1 hk))
      (Real.exp_pos (-(k : ℝ))) fun x hx => hx.2.le)
  rw [Finset.sum_eq_card_nsmul (b := ENNReal.ofReal (√Q ^ n)⁻¹ * volume (band n 0)),
    Finset.card_range, nsmul_eq_mul, h0]
  intro k _
  rw [volume_band, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hQ := h.scale_pos
  rw [one_div, Real.sqrt_inv, Real.sqrt_mul hQ.le, Real.sqrt_sq (Real.exp_pos _).le, ← mul_pow,
    mul_inv, mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one, inv_pow]

end Half

variable {a b : ℝ}

/-- The metric on the core of a cap is a bounded multiple of `Q⁻¹` times the inner product. -/
private theorem exists_surgeredNeck_le (ha : 0 < a) (hab : a < b) :
    ∃ C > (0 : ℝ), ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      (ε Q : ℝ) (φ : Space 3 → M), IsNeck g ε Q φ → ε ≤ 1 → Real.exp (-ε⁻¹) < √a →
      ∀ z ∈ closedBall (0 : Space 3) 1, ∀ v, surgeredNeck g a b Q φ z v v ≤ C / Q * ⟪v, v⟫ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Space 3) 1).exists_bound_of_continuousOn
    ((StandardCap.isMetricOn_capCoord (E := Space 3)).contDiffOn.continuousOn.mono
      (subset_univ _))
  refine ⟨|B| + 3 / a, by positivity, fun g ε Q φ h hε hεa z hz v => ?_⟩
  have hQ := h.scale_pos
  have hv : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
  have hcap : StandardCap.capCoord z v v ≤ |B| * ⟪v, v⟫ := by
    rw [real_inner_self_eq_norm_sq, pow_two, ← mul_assoc]
    refine ((Real.le_norm_self _).trans ((StandardCap.capCoord z).le_opNorm₂ v v)).trans ?_
    gcongr
    exact (hB z hz).trans (le_abs_self B)
  suffices hs : surgered a b (fun w => Q • pullback g φ w) z v v ≤ (|B| + 3 / a) * ⟪v, v⟫ by
    show Q⁻¹ * _ ≤ _
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (inv_pos.2 hQ).le
  rcases le_or_gt (‖z‖ ^ 2) a with hza | hza
  · rw [MetricSurgery.surgered_of_le hab hza]
    exact hcap.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hv)
  · have hz1 : √a < ‖z‖ := (Real.sqrt_lt_sqrt ha.le hza).trans_eq (Real.sqrt_sq (norm_nonneg z))
    have hzs : z ∈ shell 3 ε⁻¹ := ⟨hεa.trans hz1,
      (mem_closedBall_zero_iff.1 hz).trans_lt (Real.one_lt_exp_iff.2 (inv_pos.2 h.quality_pos))⟩
    have hz0 : z ≠ 0 := ne_zero_of_mem_shell hzs
    have hc0 : 0 ≤ StandardCap.capCoord z v v := by
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · exact (StandardCap.isMetricOn_capCoord.pos z (mem_univ z) v hv0).le
    obtain ⟨hlow, hup⟩ := h.pullback_bounds hε hzs v
    have hG0 : 0 ≤ Q * pullback g φ z v v :=
      mul_nonneg hQ.le (le_trans (mul_nonneg (by positivity) hv) hlow)
    have hG : Q * pullback g φ z v v ≤ 3 / a * ⟪v, v⟫ := by
      refine (mul_le_mul_of_nonneg_left hup hQ.le).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hv
      rw [← mul_div_assoc, mul_div_mul_left _ _ hQ.ne']
      gcongr
    have hl0 : 0 ≤ MetricSurgery.capFactor z := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hl1 := MetricSurgery.capFactor_le_one z
    have hw0 : 0 ≤ MetricSurgery.weight a b z := Real.smoothTransition.nonneg _
    have hw1 : MetricSurgery.weight a b z ≤ 1 := Real.smoothTransition.le_one _
    have e : MetricSurgery.capFactor z * cylinder z v v = StandardCap.capCoord z v v := by
      rw [← MetricSurgery.capFactor_smul_cylinder hz0]
      rfl
    have hwl := mul_le_of_le_one_left hG0 (mul_le_one₀ hw1 hl0 hl1)
    simp only [surgered, add_apply, smul_apply, sub_apply, smul_eq_mul]
    nlinarith [mul_nonneg hw0 hc0]

/-- A piece of coordinates in which the metric is at most `C / Q` times the inner product. -/
private theorem volumeMeasure_image_le_of_pullback_le {B : Type*} [TopologicalSpace B]
    [ChartedSpace (Space 3) B] [IsManifold (𝓡 3) ∞ B] [T2Space B] [MeasurableSpace B]
    [BorelSpace B]
    {gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : B => TangentSpace (𝓡 3) x)}
    {ψ : Space 3 → B} {W S : Set (Space 3)} (hW : IsOpen W)
    (hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ W) (hS : MeasurableSet S) (hSW : S ⊆ W)
    (hinj : InjOn ψ S) {C Q : ℝ} (hC : 0 < C) (hQ : 0 < Q)
    (hle : ∀ z ∈ S, ∀ v, pullback gB ψ z v v ≤ C / Q * ⟪v, v⟫) :
    Riemannian.volumeMeasure gB (ψ '' S) ≤
      ENNReal.ofReal (√Q ^ 3)⁻¹ * (ENNReal.ofReal (√C ^ 3) * volume S) := by
  rw [volumeMeasure_image_eq_lintegral_gramDensity hW hψ (G := pullback gB ψ)
      (fun _ _ _ _ => rfl) hS hSW hinj]
  have h2 : ∀ z ∈ S, gramDensity (pullback gB ψ z) ≤ ENNReal.ofReal (√(C / Q) ^ 3) := fun z hz => by
    have h0 : ∀ v, 0 ≤ pullback gB ψ z v v := fun v =>
      Global.inner_apply_self_nonneg (h := gB) (ψ z) (mfderiv (𝓡 3) (𝓡 3) ψ z v)
    have hsymm : ∀ v w, pullback gB ψ z v w = pullback gB ψ z w v := fun v w =>
      gB.symm (ψ z) (mfderiv (𝓡 3) (𝓡 3) ψ z v) (mfderiv (𝓡 3) (𝓡 3) ψ z w)
    have h := Global.gramDensity_le_ofReal_mul (G := fun _ => innerSL ℝ) (c := C / Q)
      isMetricOn_innerSL (mem_univ z) hsymm (by positivity) h0
      fun v => (hle z hz v).trans_eq (congrArg _ (innerSL_apply_apply ℝ v v).symm)
    rwa [Flat.gramDensity_innerSL, mul_one] at h
  refine (setLIntegral_mono' hS h2).trans ?_
  rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.sqrt_div' _ hQ.le,
    div_pow, div_eq_inv_mul]

variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace B]
  [ChartedSpace (Space 3) B] [IsManifold (𝓡 3) ∞ B] [T2Space B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] {ι : Type*} [Finite ι]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : B => TangentSpace (𝓡 3) x)}
  {R : ℝ} {K : Set M} {j : B → M} {ψ : ι → Space 3 → B} {φ : ι → Space 3 → M} {r : ι → ℝ≥0∞}
  {U : ι → Set M}

omit [T2Space M] in
/-- What is off the caps is isometric to `K`, so a bound of each cap by one of disjoint pieces
outside `K` bounds the whole. -/
private theorem IsCapped.volumeMeasure_add_le [Nonempty B] (h : IsCapped R φ K j ψ) (hR : 1 < R)
    (hiso : ∀ x ∉ ⋃ i, ψ i '' closedBall 0 1, ∀ v w, g.inner (j x)
      (mfderiv (𝓡 3) (𝓡 3) j x v) (mfderiv (𝓡 3) (𝓡 3) j x w) = gB.inner x v w)
    (hU : ∀ i, MeasurableSet (U i)) (hd : Pairwise fun i k => Disjoint (U i) (U k))
    (hK : ∀ i, Disjoint K (U i))
    (hle : ∀ i, Riemannian.volumeMeasure gB (ψ i '' closedBall 0 1) + r i ≤
      Riemannian.volumeMeasure g (U i)) :
    Riemannian.volumeMeasure gB univ + ∑' i, r i ≤ Riemannian.volumeMeasure g univ := by
  obtain ⟨old, hsrc, htgt, hcoe, hold, -, -⟩ := h.exists_old hR
  have hmap := congrArg (fun μ : Measure B => μ univ)
    (Global.map_restrict_volumeMeasure (g := gB) (h := g) hold fun x hx v w => by
      rw [hcoe]
      exact hiso x (hsrc.subset hx) v w)
  have hae : AEMeasurable old.symm ((Riemannian.volumeMeasure g).restrict old.target) :=
    old.continuousOn_symm.aemeasurable old.open_target.measurableSet
  simp only [Measure.restrict_apply_univ, hsrc, htgt] at hmap
  rw [← measure_add_measure_compl (h.isClosed_caps hR).measurableSet, ← hmap,
    add_comm (Riemannian.volumeMeasure gB _), add_assoc]
  refine le_trans (add_le_add le_rfl (add_le_add (measure_iUnion_le _) le_rfl)) ?_
  rw [← ENNReal.tsum_add]
  refine le_trans (add_le_add le_rfl (ENNReal.tsum_le_tsum hle)) ?_
  rw [Measure.map_apply_of_aemeasurable (htgt ▸ hae) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, ← measure_iUnion hd hU, ← measure_union (disjoint_iUnion_right.2 hK)
    (MeasurableSet.iUnion hU)]
  exact measure_mono (subset_univ _)

/-- **A surgery loses volume.** For fixed `0 < a < b` there is a quality `δ₀` below which the
following holds for every surgery on necks that discards their inner halves: the volume after it
and `∑ Q^(-3/2)` over the necks are together at most the volume before it. -/
theorem IsCapped.exists_volumeMeasure_add_le (ha : 0 < a) (hab : a < b) :
    ∃ δ₀ > (0 : ℝ), ∀ {M B : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
      [TopologicalSpace B] [ChartedSpace (Space 3) B] [IsManifold (𝓡 3) ∞ B] [T2Space B]
      [CompactSpace B] [MeasurableSpace B] [BorelSpace B] {ι : Type*} [Finite ι]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {gB : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : B => TangentSpace (𝓡 3) x)}
      {δ : ℝ} {K : Set M} {j : B → M} {ψ : ι → Space 3 → B} {φ : ι → Space 3 → M} {Q : ι → ℝ},
      0 < δ → δ ≤ δ₀ → IsCapped (Real.exp δ⁻¹) φ K j ψ → (∀ i, IsNeck g δ (Q i) (φ i)) →
      InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ shell 3 δ⁻¹) →
      (∀ i, ∀ z ∈ shell 3 δ⁻¹, ‖z‖ < 1 → φ i z ∉ K) →
      (∀ x ∉ ⋃ i, ψ i '' closedBall 0 1, ∀ v w, g.inner (j x) (mfderiv (𝓡 3) (𝓡 3) j x v)
        (mfderiv (𝓡 3) (𝓡 3) j x w) = gB.inner x v w) →
      (∀ i, ∀ z ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
        pullback gB (ψ i) z = surgeredNeck g a b (Q i) (φ i) z) →
      Riemannian.volumeMeasure gB univ + ∑' i, ENNReal.ofReal (√(Q i) ^ 3)⁻¹ ≤
        Riemannian.volumeMeasure g univ := by
  obtain ⟨C, hC0, hC⟩ := exists_surgeredNeck_le ha hab
  set T : Set (Space 3) := {x | Real.exp (-1) < ‖x‖ ∧ ‖x‖ < 1}
  have hT : volume T ≠ 0 := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measure_ne_zero volume
      ⟨((Real.exp (-1) + 1) / 2) • Coord.vec 0, by
        have he : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
        have hv : ‖((Real.exp (-1) + 1) / 2) • Coord.vec (0 : Fin 3)‖ = (Real.exp (-1) + 1) / 2 := by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
            Real.norm_of_nonneg (by positivity)]
        exact ⟨lt_of_lt_of_eq (by linarith) hv.symm, hv.trans_lt (by linarith)⟩⟩
  have hTtop : volume T ≠ ⊤ :=
    ((measure_mono fun x hx => mem_ball_zero_iff.2 hx.2).trans_lt measure_ball_lt_top).ne
  set X : ℝ≥0∞ := ENNReal.ofReal (√C ^ 3) * volume (closedBall (0 : Space 3) 1) + 1
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (r := X / volume T) (ENNReal.div_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_closedBall_lt_top.ne, ENNReal.one_ne_top⟩) hT)
  have hX : X ≤ N * volume T := (ENNReal.div_le_iff hT hTtop).1 hN.le
  refine ⟨((N : ℝ) + 1 + |Real.log (√a)|)⁻¹, by positivity, ?_⟩
  intro M B _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι _ g gB δ K j ψ φ Q hδ0 hδ hcap hneck hinj hdisj hiso hpull
  have hδinv : (N : ℝ) + 1 + |Real.log (√a)| ≤ δ⁻¹ := (le_inv_comm₀ hδ0 (by positivity)).1 hδ
  have hδ1 : δ ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ (by
    linarith [abs_nonneg (Real.log √a), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
  have hδa : Real.exp (-δ⁻¹) < √a := by
    rw [← Real.exp_log (Real.sqrt_pos.2 ha)]
    exact Real.exp_lt_exp.2 (by linarith [neg_abs_le (Real.log √a), N.cast_nonneg (α := ℝ)])
  have hR : 1 < Real.exp δ⁻¹ := Real.one_lt_exp_iff.2 (inv_pos.2 hδ0)
  rcases isEmpty_or_nonempty B with hB | hB
  · have : IsEmpty ι := ⟨fun i => hB.false (ψ i 0)⟩
    simp [univ_eq_empty_iff.2 hB]
  refine hcap.volumeMeasure_add_le hR hiso
    (fun i => ((isOpen_shell 3 δ⁻¹).inter
        (isOpen_lt continuous_norm (continuous_const (y := (1 : ℝ))))).measurableSet.image_of_continuousOn_injOn
      ((hneck i).contMDiffOn.continuousOn.mono inter_subset_left)
      ((hneck i).injOn.mono inter_subset_left))
    (fun i k hik => Set.disjoint_left.2 ?_) (fun i => Set.disjoint_left.2 ?_) fun i => ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hik (Prod.mk.inj (hinj (x₁ := (k, w)) (x₂ := (i, z)) ⟨trivial, hw.1⟩ ⟨trivial, hz.1⟩
      hwz)).1.symm
  · rintro _ hxK ⟨z, hz, rfl⟩
    exact hdisj i z hz.1 hz.2 hxK
  · have hsub := Metric.closedBall_subset_ball (x := (0 : Space 3)) hR
    refine le_trans ?_ ((mul_le_mul' le_rfl hX).trans (le_of_eq_of_le (mul_left_comm _ _ _)
      ((hneck i).natCast_mul_le_volumeMeasure_half_neck hδ1
        (by linarith [abs_nonneg (Real.log √a)]))))
    rw [mul_add, mul_one]
    refine add_le_add ?_ le_rfl
    exact volumeMeasure_image_le_of_pullback_le Metric.isOpen_ball
      (fun z hz => (hcap.isLocalDiffeomorphOn_cap i ⟨z, hz⟩).contMDiffAt.contMDiffWithinAt)
      isClosed_closedBall.measurableSet hsub
      (fun z hz w hw hzw => (Prod.mk.inj (hcap.injOn_cap (x₁ := (i, z)) (x₂ := (i, w))
        ⟨trivial, hsub hz⟩ ⟨trivial, hsub hw⟩ hzw)).2) hC0 (hneck i).scale_pos
      fun z hz v => by
        rw [hpull i z (hsub hz)]
        exact hC g δ (Q i) (φ i) (hneck i) hδ1 hδa z hz v

end Riemannian.Surgery

end
