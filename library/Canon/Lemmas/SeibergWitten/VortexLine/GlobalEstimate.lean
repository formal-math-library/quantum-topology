/-
The linear estimate on a manifold with closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.CutoffEstimate
import Canon.Lemmas.SeibergWitten.VortexLine.TubeCutoff

/-!
# The linear estimate on a manifold with closed orbits

At a pair that is near vortices along closed orbits and is large elsewhere, the extended Hessian is
bounded below on the fields that are orthogonal to the zero modes of the vortices, and the zero
modes are variables of their own.

## Main result

* `SeibergWitten.VortexLine.exists_le_sliceOperator_add_mode`: the estimate.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.PlaneVortex SeibergWitten.LargeField
open FarTopology.InstantonClosed
open scoped ComplexConjugate ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Fintype ι] {T : ι → LinearTube e}

/-- The square of a finite sum. -/
theorem sq_le_of_le_add_sum {x x₀ : ℝ} {a : ι → ℝ} (h0 : 0 ≤ x) (h : x ≤ x₀ + ∑ i, a i) :
    x ^ 2 ≤ 2 * x₀ ^ 2 + 2 * Fintype.card ι * ∑ i, a i ^ 2 := by
  refine (pow_le_pow_left₀ h0 h 2).trans (add_sq_le.trans ?_)
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [Finset.card_univ] at this
  linarith

/-- The cut-off functions of disjoint tubes. -/
theorem sum_bump_eq_one
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {r : ℝ} (hr : 0 < r) {i : ι} (hr' : r ≤ (T i).radius) {y : Y} (hy : y ∈ (T i).image r) :
    ∑ j, (T j).bump r y = 1 := by
  have h1 := (T i).bump_eq_one hr hr' hy
  obtain ⟨p, hp, rfl⟩ := hy
  have hp' : ‖p.2‖ < (T i).radius := lt_of_lt_of_le hp hr'
  exact (sum_extend_apply hd (F := fun j p => (T j).cutoff (((T j).radius / (3 * r) : ℝ) * p.2))
    (fun _ _ => rfl) hp').trans (((T i).bump_apply hp').symm.trans h1)

/-- Near one of the orbits a sum of fields on disjoint tubes is the field on the tube there. -/
theorem bump_smul_sum_extend {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {r : ℝ} (hr : 0 < r) {i : ι} (hr' : 2 * r ≤ (T i).radius) {F : ι → ℝ × ℂ → W}
    (hF : ∀ t z, F i (t + (T i).period, z) = F i (t, z)) (y : Y) :
    (T i).bump r y • ∑ j, (T j).extend (F j) y = (T i).bump r y • (T i).extend (F i) y := by
  by_cases hy : y ∈ (T i).image (T i).radius
  · obtain ⟨p, hp, rfl⟩ := hy
    rw [sum_extend_apply hd hF hp, (T i).extend_apply hF hp]
  · rw [(T i).bump_eq_zero hr fun ⟨p, hp, h⟩ => hy ⟨p, lt_of_lt_of_le hp hr', h⟩, zero_smul,
      zero_smul]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ}

/-- The values of a finite sum. -/
theorem _root_.FarTopology.InstantonClosed.FrameFields.coe_sum (U : ι → FrameFields he SpinorPair) :
    ⇑(∑ i, U i) = ∑ i, ⇑(U i) :=
  map_sum (AddMonoidHom.mk' (fun v : FrameFields he SpinorPair => ⇑v) fun _ _ => rfl) U Finset.univ

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [Fintype ι] in
/-- The triangle inequality in square mean for finite sums. -/
theorem meanNorm_sum_le (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    {W : Type*} [NormedAddCommGroup W] {f : ι → Y → W} (hf : ∀ i, Continuous (f i))
    (s : Finset ι) : meanNorm e (∑ i ∈ s, f i) ≤ ∑ i ∈ s, meanNorm e (f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact meanNorm_zero.le
  | insert i s hi h =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (meanNorm_add_le he (hf i) ?_).trans (add_le_add le_rfl h)
    simpa only [← Finset.sum_fn] using continuous_finsetSum s fun i _ => hf i

/-- The values of a linear map on a difference in square mean. -/
theorem norm_map_sub_sum_le (L : FrameFields he SpinorPair →ₗ[ℝ] FrameFields he SpinorPair)
    (V : FrameFields he SpinorPair) (U : ι → FrameFields he SpinorPair) {m : ι → Y → SpinorPair}
    (hm : ∀ i, Continuous (m i)) : ‖L (V - ∑ i, U i)‖ ≤
      meanNorm e (fun y => L V y + ∑ i, m i y) + ∑ i, meanNorm e fun y => L (U i) y + m i y := by
  set f : ι → Y → SpinorPair := fun i y => L (U i) y + m i y with hf
  have h1 : ⇑(L (V - ∑ i, U i)) = fun y => (L V y + ∑ i, m i y) - (∑ i, f i) y := by
    rw [map_sub, map_sum, FrameFields.coe_sub, FrameFields.coe_sum]
    funext y
    simp only [hf, Pi.sub_apply, Finset.sum_apply, Finset.sum_add_distrib]
    abel
  have h2 : ∀ i, Continuous (f i) := fun i => (L (U i)).contMDiff.continuous.add (hm i)
  have h3 : Continuous (∑ i, f i) := by
    simpa only [← Finset.sum_fn] using continuous_finsetSum Finset.univ fun i _ => h2 i
  rw [FrameFields.norm_eq, h1]
  exact (meanNorm_sub_le he ((L V).contMDiff.continuous.add
    (continuous_finsetSum _ fun i _ => hm i)) h3).trans
      (add_le_add le_rfl (meanNorm_sum_le he h2 _))

/-- The norms of a field in terms of finitely many parts. -/
theorem sq_add_jetNorm_sq_le (V : FrameFields he SpinorPair) (U : ι → FrameFields he SpinorPair)
    (ρ : ℝ) {S : ι → ℝ} (hS : ∀ i, 0 ≤ S i) :
    ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2 + ∑ i, S i ≤
      2 * (ρ ^ 2 * ‖V - ∑ i, U i‖ ^ 2 + jetNorm e 1 (V - ∑ i, U i) ^ 2) +
        (2 * Fintype.card ι + 1) * ∑ i, (ρ ^ 2 * ‖U i‖ ^ 2 + jetNorm e 1 (U i) ^ 2 + S i) := by
  have h1 : ‖V‖ ≤ ‖V - ∑ i, U i‖ + ∑ i, ‖U i‖ := by
    calc ‖V‖ = ‖V - ∑ i, U i + ∑ i, U i‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  have h2 : jetNorm e 1 V ≤ jetNorm e 1 (V - ∑ i, U i) + ∑ i, jetNorm e 1 (U i) := by
    have h3 : ⇑V = ⇑(V - ∑ i, U i) + ∑ i, ⇑(U i) := by
      rw [← FrameFields.coe_sum, ← FrameFields.coe_add, sub_add_cancel]
    conv_lhs => rw [h3]
    refine (jetNorm_add_le he 1 (FrameFields.contMDiff _) ?_).trans
      (add_le_add le_rfl (jetNorm_sum_le he 1 _ fun i => (U i).contMDiff))
    rw [← FrameFields.coe_sum]
    exact FrameFields.contMDiff _
  have h3 := mul_le_mul_of_nonneg_left (sq_le_of_le_add_sum (norm_nonneg _) h1) (sq_nonneg ρ)
  have h4 := sq_le_of_le_add_sum (jetNorm_nonneg _ _) h2
  have h5 : 0 ≤ ∑ i, S i := Finset.sum_nonneg fun i _ => hS i
  have h6 : 0 ≤ ∑ i, ‖U i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h7 : 0 ≤ ∑ i, jetNorm e 1 (U i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) h5, mul_nonneg (sq_nonneg ρ) h6]

variable [T2Space Y]

/-- A continuous field on a tube that vanishes near the boundary is continuous on the manifold. -/
private theorem LinearTube.continuous_extend'
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (T : LinearTube e)
    {F : ℝ × ℂ → SpinorPair} (hF : Continuous F) (hl : ∀ t z, F (t + T.period, z) = F (t, z))
    {r : ℝ} (hr : r < T.radius) (h0 : ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → F p = 0) :
    Continuous (T.extend F) := by
  have hc : ContinuousOn (fun p : ℝ × ℂ => T p) {p | ‖p.2‖ < T.radius} :=
    T.contMDiffOn.continuousOn
  have ho : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius →
      𝓝 (T p) ≤ Filter.map (fun x : ℝ × ℂ => T x) (𝓝 p) := fun p hp => by
    have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < T.radius} :=
      isOpen_lt continuous_snd.norm continuous_const
    have hT : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T.toFun p :=
      T.contMDiffOn.contMDiffAt (hU.mem_nhds hp)
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T.toFun p := hT.mdifferentiableAt (by simp)
    have hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (extChartAt (𝓡 3) (T.toFun p)) (T.toFun p) := contMDiffAt_extChartAt
    have hg : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => extChartAt (𝓡 3) (T.toFun p) (T.toFun x)) p :=
      contMDiffAt_iff_contDiffAt.1 (hφ.comp p hT)
    have hA : HasFDerivAt (fun x : ℝ × ℂ => extChartAt (𝓡 3) (T.toFun p) (T.toFun x))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T.toFun p) p :=
      hd.hasMFDerivAt.2.hasFDerivAt (Filter.univ_mem' fun x => ⟨x, rfl⟩)
    have hA' : ⊤ ≤ LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T.toFun p).toLinearMap := by
      refine (he.generating (Set.mem_univ (T.toFun p))).trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [LinearMap.mem_range.2 ⟨_, T.mfderiv_line p hp⟩,
        LinearMap.mem_range.2 ⟨_, T.mfderiv_one p hp⟩, LinearMap.mem_range.2 ⟨_, T.mfderiv_I p hp⟩]
    have hm : Filter.map (fun x : ℝ × ℂ => extChartAt (𝓡 3) (T.toFun p) (T.toFun x)) (𝓝 p) =
        𝓝 (extChartAt (𝓡 3) (T.toFun p) (T.toFun p)) :=
      (hg.hasStrictFDerivAt' hA (by simp)).map_nhds_eq_of_surj (top_le_iff.1 hA')
    have hS := extChartAt_source_mem_nhds (I := 𝓡 3) (T.toFun p)
    intro s hs
    have h1 : T.toFun ⁻¹' s ∩ T.toFun ⁻¹' (extChartAt (𝓡 3) (T.toFun p)).source ∈ 𝓝 p :=
      Filter.inter_mem (Filter.mem_map.1 hs) (hT.continuousAt.preimage_mem_nhds hS)
    have h2 := Filter.image_mem_map
      (m := fun x : ℝ × ℂ => extChartAt (𝓡 3) (T.toFun p) (T.toFun x)) h1
    rw [hm] at h2
    filter_upwards [hφ.continuousAt.preimage_mem_nhds h2, hS] with y hy hy'
    obtain ⟨x, hx, h⟩ := hy
    have h3 : T.toFun x = y := (extChartAt (𝓡 3) (T.toFun p)).injOn hx.2 hy' h
    rw [← h3]
    exact hx.1
  have hper : ∀ z : ℂ, ‖z‖ < T.radius → Function.Periodic (fun t : ℝ => T (t, z)) T.period :=
    fun z hz t => (T.eq_iff (t + T.period, z) (t, z) hz hz).2 ⟨rfl, -1, by simp⟩
  have hz : ∀ x, x ∉ T.image T.radius → T.extend F x = 0 := fun x hx => by
    first
    | exact T.extend_eq_zero hx
    | exact T.extend_of_notMem hx
    | (unfold LinearTube.extend; exact dif_neg hx)
    | (unfold LinearTube.extend; exact if_neg hx)
    | (unfold LinearTube.extend; exact Set.indicator_of_notMem hx _)
    | (unfold LinearTube.extend
       exact Function.extend_apply' _ _ _ fun ⟨a, h⟩ => hx ⟨a.1, a.2, h⟩)
    | simp [LinearTube.extend, hx]
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ T.image T.radius
  · obtain ⟨p, hp, rfl⟩ := hy
    have hp' : ‖p.2‖ < T.radius := hp
    have h1 : (T.extend F ∘ fun x : ℝ × ℂ => T x) =ᶠ[𝓝 p] F := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp'] with x hx
      exact T.extend_apply hl hx
    show Filter.Tendsto (T.extend F) (𝓝 (T p)) (𝓝 (T.extend F (T p)))
    rw [T.extend_apply hl hp']
    exact (Filter.tendsto_map'_iff.2 ((hF.tendsto p).congr' h1.symm)).mono_left (ho p hp')
  · have hK : IsClosed ((fun p : ℝ × ℂ => T p) ''
        (Set.Icc 0 T.period ×ˢ Metric.closedBall (0 : ℂ) r)) :=
      ((isCompact_Icc.prod (isCompact_closedBall 0 r)).image_of_continuousOn
        (hc.mono fun p hp => (mem_closedBall_zero_iff.1 hp.2).trans_lt hr)).isClosed
    have h1 : T.extend F =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ =>
        hy ⟨p, (mem_closedBall_zero_iff.1 hp.2).trans_lt hr, h⟩] with x hx
      by_cases hx' : x ∈ T.image T.radius
      · obtain ⟨⟨t, z⟩, hp, rfl⟩ := hx'
        rw [T.extend_apply hl hp]
        refine h0 _ ((le_total r ‖z‖).resolve_right fun h => hx ?_)
        obtain ⟨s, hs, h2⟩ := (hper z (h.trans_lt hr)).exists_mem_Ico₀ T.period_pos t
        exact ⟨(s, z), ⟨⟨hs.1, hs.2.le⟩, mem_closedBall_zero_iff.2 h⟩, h2.symm⟩
      · exact hz x hx'
    exact continuousAt_const.congr h1.symm

/-- **The extended Hessian of a field that is cut off near a closed orbit**, with a field of zero
modes there. -/
theorem LinearTube.exists_meanNorm_bump_sq_le {T : LinearTube e} (q α : ℂ → ℂ)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ C, 0 ≤ C ∧ ∀ {R ρ : ℝ}, 0 < R → 0 < ρ → 2 * (R / ρ) < T.radius →
      ∀ {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {U V : FrameFields he SpinorPair}
        {f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {m : Y → SpinorPair},
      (∀ y, U y = T.bump (R / ρ) y • V y) → IsModePath κ q α f → (∀ t, f (t + T.period) = f t) →
      Continuous m → (∀ y, T.bump (R / ρ) y • m y =
        T.bump (R / ρ) y • T.extend (T.firstField ρ f) y) →
      meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw U y +
          T.extend (T.firstField ρ f) y) ^ 2 ≤
        3 * meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw V y + m y) ^ 2 +
          C * (outerPart κ q α R + 1 / R ^ 2) *
            (ρ ^ 2 * ‖V‖ ^ 2 + ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2) := by
  obtain ⟨D, hD, hD'⟩ := T.exists_norm_frameDeriv_bump_le he
  refine ⟨3 + 27 * D ^ 2, by positivity,
    fun {R ρ} hR hρ hr {w} hw {U V f m} hU hf hfl hm hmT => ?_⟩
  have hA := T.contMDiff_bump he (div_pos hR hρ) hr
  have h1 := (T.meanNorm_one_sub_bump_firstField_sq_le he hf hfl hρ hR
    (by linarith [div_pos hR hρ])).2
  obtain rfl : U = .mk he (fun y => T.bump (R / ρ) y • V y) (hA.smul V.contMDiff) :=
    FrameFields.ext' (funext hU)
  have hc : Continuous (T.extend (T.firstField ρ f)) := T.continuous_extend' he
    (T.continuous_firstField hf.continuous) (fun t z => T.firstField_add_period hfl t z)
      (by linarith [T.radius_pos] : 2 * T.radius / 3 < T.radius) fun p hp => T.firstField_eq_zero hp
  have h2 := meanNorm_sliceOperator_smul_add_le hn hw hA V hm hc
    (div_nonneg hD (div_pos hR hρ).le) (fun y => abs_le.2
      ⟨by linarith [(T.bump_mem_Icc (r := R / ρ) y).1], (T.bump_mem_Icc y).2⟩)
        (hD' _ (div_pos hR hρ) hr)
  have h3 : ∀ y, T.extend (T.firstField ρ f) y - T.bump (R / ρ) y • m y =
      (1 - T.bump (R / ρ) y) • T.extend (T.firstField ρ f) y := fun y => by
    rw [hmT, sub_smul, one_smul]
  simp only [h3] at h2
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg h2 2).trans ?_
  have h4 : ∀ x y z : ℝ, (x + y + 3 * z) ^ 2 ≤ 3 * x ^ 2 + (3 * y ^ 2 + 27 * z ^ 2) :=
    fun x y z => by nlinarith [sq_nonneg (x - y), sq_nonneg (x - 3 * z), sq_nonneg (y - 3 * z)]
  rw [mul_assoc 3]
  refine (h4 _ _ _).trans (add_le_add le_rfl ?_)
  have h5 : 27 * (D / (R / ρ) * ‖V‖) ^ 2 = 27 * D ^ 2 * (1 / R ^ 2 * (ρ ^ 2 * ‖V‖ ^ 2)) := by
    field_simp
  have hO := outerPart_nonneg (κ := κ) (q := q) (α := α) R
  have hS : 0 ≤ ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2 :=
    intervalIntegral.integral_nonneg T.period_pos.le fun _ _ => integral_nonneg fun _ => sq_nonneg _
  generalize ∫ t in 0..T.period, ∫ z, ‖f t z‖ ^ 2 = S at h1 hS ⊢
  have h6 : outerPart κ q α R * S ≤ (outerPart κ q α R + 1 / R ^ 2) * (ρ ^ 2 * ‖V‖ ^ 2 + S) :=
    mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)) hS
      (by positivity)
  have h7 : 1 / R ^ 2 * (ρ ^ 2 * ‖V‖ ^ 2) ≤
      (outerPart κ q α R + 1 / R ^ 2) * (ρ ^ 2 * ‖V‖ ^ 2 + S) :=
    mul_le_mul (le_add_of_nonneg_left hO) (le_add_of_nonneg_right hS) (by positivity)
      (by positivity)
  rw [h5]
  linarith [h1.trans h6, mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 27 * D ^ 2)]

variable {q α : ι → ℂ → ℂ}

/-- The linear estimate near vortices along closed orbits in terms of the square mean of the zero
modes. -/
theorem exists_le_sliceOperator_add_firstField (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsVortex κ (q i) (α i)) (hq : ∀ i, ∃ C, ∀ z, ‖q i z‖ ≤ C)
    (hO : ∀ i, Filter.Tendsto (outerPart κ (q i) (α i)) Filter.atTop (𝓝 0))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ R, R₀ ≤ R → ∃ c ρ₀, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w) (V : FrameFields he SpinorPair)
      (f : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)),
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * R / ρ → ‖extendedSection (0, w) (T i p) -
        vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2‖ ≤ ε * ρ) →
      (∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → ρ * √(2 * κ) / 2 ≤ ‖w.2 y‖ ∧ ‖w.1 y‖ ≤ ε * ρ ∧
        ∀ k, ‖frameDeriv e k w.2 y‖ ≤ ε * ρ ^ 2) →
      (∀ i, IsModePath κ (q i) (α i) (f i) ∧ ∀ t, f i (t + (T i).period) = f i t) →
      (∀ i, ∀ m ∈ zeroModes κ (q i) (α i), ∀ t, ∫ z in Metric.ball 0 (T i).radius,
        inner ℂ (m (ρ * z)) ((T i).cutoff z • firstPart (V (T i (t, z)))) = 0) →
      c * (ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2 +
          ∑ i, ∫ t in 0..(T i).period, ∫ z, ‖f i t z‖ ^ 2) ≤
        meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw V y +
          ∑ i, (T i).extend ((T i).firstField ρ (f i)) y) ^ 2 := by
  choose ε c K hε hc hK hL using fun i => (hT i).exists_le_bump (h i) hκ (hq i) (hO i) hn
  choose D hD hD' using fun i => (T i).exists_meanNorm_bump_sq_le (κ := κ) (q i) (α i) hn
  obtain ⟨ε₀, c₀, s₀, hε₀, hc₀, hM⟩ := exists_le_sliceOperator_of_massive (he := he) hn hu0
  have hκ2 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  have hx : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a := fun h =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT h) fun _ h => h.2
  have hx0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨ε', hε', h1, h2, h3⟩ := (hx0.and ((hx (mul_pos hε₀ hκ2)).and
    ((hx (by positivity : 0 < ε₀ * (2 * κ))).and
      (Filter.eventually_all.2 fun i => hx (hε i))))).exists
  obtain ⟨c', hc', h4, h5, h6⟩ := (hx0.and ((hx hc₀).and
    ((hx (by positivity : 0 < c₀ * (2 * κ))).and
      (Filter.eventually_all.2 fun i => hx (hc i))))).exists
  set n := (Fintype.card ι : ℝ)
  set δ : ℝ → ℝ := fun R => ∑ i, outerPart κ (q i) (α i) R + 1 / R ^ 2 with hδ
  have h7 : Filter.Tendsto (fun R => ((6 * n + 1) * ∑ i, D i + (2 * n + 1) * ∑ i, K i) * δ R)
      Filter.atTop (𝓝 0) := by
    have := ((tendsto_finsetSum Finset.univ fun i _ => hO i).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Filter.tendsto_pow_atTop (α := ℝ) two_ne_zero))).const_mul
          ((6 * n + 1) * ∑ i, D i + (2 * n + 1) * ∑ i, K i)
    simpa [hδ] using this
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (1 : ℝ)).and
    (h7.eventually (ge_mem_nhds (half_pos hc'))))
  refine ⟨ε', R₀, hε', fun R hR => ?_⟩
  obtain ⟨hR1, hδR⟩ := hR₀ R hR
  have h8 : ∀ i, ∀ᶠ ρ in Filter.atTop, 2 * (R / ρ) < (T i).radius := fun i => by
    have := ((tendsto_const_nhds (x := R)).div_atTop Filter.tendsto_id).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (T i).radius_pos)
  obtain ⟨ρ₀, hρ₀⟩ := Filter.eventually_atTop.1 (((Filter.eventually_all.2 fun i => hL i R hR1).and
    (Filter.eventually_all.2 h8)).and ((Filter.eventually_gt_atTop (0 : ℝ)).and
      (Filter.eventually_ge_atTop (s₀ / √(2 * κ)))))
  refine ⟨c' / (2 * (4 + 3 * n * (6 * n + 1))), ρ₀, by positivity,
    fun ρ hρ w hw V f hwv hwo hf h0 => ?_⟩
  obtain ⟨⟨hL, hρr⟩, hρ0, hρs⟩ := hρ₀ ρ hρ
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRρ : 0 < R / ρ := by positivity
  set S : ι → ℝ := fun i => ∫ t in 0..(T i).period, ∫ z, ‖f i t z‖ ^ 2
  have hS : ∀ i, 0 ≤ S i := fun i => intervalIntegral.integral_nonneg (T i).period_pos.le
    fun _ _ => integral_nonneg fun _ => sq_nonneg _
  set m : ι → Y → SpinorPair := fun i => (T i).extend ((T i).firstField ρ (f i))
  have hml := fun i => (T i).firstField_add_period (ρ := ρ) (hf i).2
  have hms : ∀ i, Continuous (m i) := fun i =>
    (T i).continuous_extend' he ((T i).continuous_firstField (hf i).1.continuous)
      (fun t z => hml i t z) (by linarith [(T i).radius_pos] : 2 * (T i).radius / 3 < (T i).radius)
        fun p hp => (T i).firstField_eq_zero hp
  set U : ι → FrameFields he SpinorPair := fun i => .mk he (fun y => (T i).bump (R / ρ) y • V y)
    (((T i).contMDiff_bump he hRρ (hρr i)).smul V.contMDiff)
  set g : ι → ℝ := fun i => meanNorm e fun y => sliceOperator hn isSmoothMap_zero hw (U i) y + m i y
  set F := meanNorm e fun y => sliceOperator hn isSmoothMap_zero hw V y + ∑ i, m i y
  set X := ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2 + ∑ i, S i
  have hO0 : ∀ i, 0 ≤ outerPart κ (q i) (α i) R := fun i => outerPart_nonneg R
  have hOi : ∀ i, outerPart κ (q i) (α i) R ≤ ∑ j, outerPart κ (q j) (α j) R := fun i =>
    Finset.single_le_sum (fun j _ => hO0 j) (Finset.mem_univ i)
  have hR2 : 0 ≤ 1 / R ^ 2 := by positivity
  have hδ0 : 0 ≤ δ R := add_nonneg (Finset.sum_nonneg fun i _ => hO0 i) hR2
  have hSi : ∀ i, S i ≤ ∑ j, S j := fun i =>
    Finset.single_le_sum (fun j _ => hS j) (Finset.mem_univ i)
  have hg : ∀ i, g i ^ 2 ≤ 3 * F ^ 2 + D i * δ R * X := fun i => by
    refine (hD' i hR0 hρ0 (hρr i) hw (V := V) (m := fun y => ∑ j, m j y) (fun _ => rfl) (hf i).1
      (hf i).2 (continuous_finsetSum _ fun j _ => hms j) fun y =>
        bump_smul_sum_extend hd hRρ (hρr i).le (hml i) y).trans (add_le_add le_rfl ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (hOi i) le_rfl) (hD i))
      (by linarith [hSi i, sq_nonneg (jetNorm e 1 V)]) (add_nonneg (by positivity) (hS i))
      (mul_nonneg (hD i) hδ0)
  have hI : ∀ i, c' * (ρ ^ 2 * ‖U i‖ ^ 2 + jetNorm e 1 (U i) ^ 2 + S i) ≤ g i ^ 2 + K i * δ R * X :=
    fun i => by
    refine (mul_le_mul_of_nonneg_right (h6 i) (add_nonneg (by positivity) (hS i))).trans
      ((hL i w hw (U i) V (f i) (fun p hp => (hwv i p hp).trans
        (mul_le_mul_of_nonneg_right (h3 i) hρ0.le)) (fun _ => rfl) (hf i).1 (hf i).2 (h0 i)).trans
          (add_le_add le_rfl ?_))
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hOi i).trans (le_add_of_nonneg_right hR2)) (hK i))
      (by linarith [hS i, hSi i]) (by positivity) (mul_nonneg (hK i) hδ0)
  set V₀ := V - ∑ i, U i
  have hV0 : ∀ i, ∀ y ∈ (T i).image (R / ρ), V₀ y = 0 := fun i y hy => by
    show V y - (∑ j, U j) y = 0
    rw [FrameFields.coe_sum, Finset.sum_apply]
    show V y - ∑ j, (T j).bump (R / ρ) y • V y = 0
    rw [← Finset.sum_smul, sum_bump_eq_one hd hRρ (by linarith [hρr i]) hy, one_smul, sub_self]
  have hP : c' * (ρ ^ 2 * ‖V₀‖ ^ 2 + jetNorm e 1 V₀ ^ 2) ≤ (F + ∑ i, g i) ^ 2 := by
    have h9 := hM (ρ * √(2 * κ)) ((div_le_iff₀ hκ2).1 hρs) w hw V₀ fun y hy => ?_
    · refine le_trans ?_ (h9.trans (pow_le_pow_left₀ (norm_nonneg _)
        (norm_map_sub_sum_le _ V U hms) 2))
      have h11 : (ρ * √(2 * κ)) ^ 2 = 2 * κ * ρ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
      rw [h11]
      linarith [mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ ρ ^ 2 * ‖V₀‖ ^ 2),
        mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ jetNorm e 1 V₀ ^ 2)]
    · obtain ⟨h10, h11, h12⟩ := hwo y fun i h => hy (hV0 i y h)
      refine ⟨h10, h11.trans ?_, fun k => (h12 k).trans ?_⟩
      · linarith [mul_le_mul_of_nonneg_right h1 hρ0.le]
      · rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ρ)]
  have hX : X ≤ 2 * (ρ ^ 2 * ‖V₀‖ ^ 2 + jetNorm e 1 V₀ ^ 2) +
      (2 * n + 1) * ∑ i, (ρ ^ 2 * ‖U i‖ ^ 2 + jetNorm e 1 (U i) ^ 2 + S i) :=
    sq_add_jetNorm_sq_le V U ρ hS
  have h9 := sq_le_of_le_add_sum (add_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) : 0 ≤ F + ∑ i, g i) le_rfl
  have h10 : ∑ i, g i ^ 2 ≤ n * (3 * F ^ 2) + (∑ i, D i) * δ R * X := by
    refine (Finset.sum_le_sum fun i _ => hg i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_mul,
      Finset.sum_mul]
  have h11 : c' * ∑ i, (ρ ^ 2 * ‖U i‖ ^ 2 + jetNorm e 1 (U i) ^ 2 + S i) ≤
      ∑ i, g i ^ 2 + (∑ i, K i) * δ R * X := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hI i
  have h12 := mul_le_mul_of_nonneg_left hX hc'.le
  have h13 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 6 * n + 1)
  have h14 := mul_le_mul_of_nonneg_left h11 (by positivity : 0 ≤ 2 * n + 1)
  have h15 := mul_le_mul_of_nonneg_right hδR (add_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hS i) : 0 ≤ X)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **The linear estimate** near vortices along closed orbits. -/
theorem exists_le_sliceOperator_add_mode (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsVortex κ (q i) (α i)) (hq : ∀ i, ∃ C, ∀ z, ‖q i z‖ ≤ C) {n : ι → ℕ}
    (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (q i) (α i)))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ y, u y ≠ 0) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ R, R₀ ≤ R → ∃ c ρ₀, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (w : MonopoleFloer.Field Y)
      (hw : IsSmoothField w) (V : FrameFields he SpinorPair) (s : ∀ i, ℝ → Fin (n i) → ℂ),
      (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < 2 * R / ρ → ‖extendedSection (0, w) (T i p) -
        vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2‖ ≤ ε * ρ) →
      (∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → ρ * √(2 * κ) / 2 ≤ ‖w.2 y‖ ∧ ‖w.1 y‖ ≤ ε * ρ ∧
        ∀ k, ‖frameDeriv e k w.2 y‖ ≤ ε * ρ ^ 2) →
      (∀ i, Continuous (s i) ∧ ∀ t, s i (t + (T i).period) = s i t) →
      (∀ i t j, ∫ z in Metric.ball 0 (T i).radius,
        inner ℂ ((m i j : ℂ → EuclideanSpace ℂ (Fin 2)) (ρ * z))
          ((T i).cutoff z • firstPart (V (T i (t, z)))) = 0) →
      c * (ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2 + ∑ i, ∫ t in 0..(T i).period, ‖s i t‖ ^ 2) ≤
        meanNorm e (fun y => sliceOperator hn isSmoothMap_zero hw V y + ∑ i, (T i).extend
          ((T i).firstField ρ fun t => ∑ j, s i t j • m i j) y) ^ 2 := by
  obtain ⟨ε, R₀, hε, hE⟩ := exists_le_sliceOperator_add_firstField hT hd hκ h hq
    (fun i => tendsto_outerPart (m i)) hn hu0
  choose M hM hM1 _ using fun i => exists_le_integral_norm_sq_sum (m i)
  have hx : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a := fun h =>
    Filter.mem_of_superset (Ioc_mem_nhdsGT h) fun _ h => h.2
  have hx0 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨M', h1, h2, h3⟩ := (hx0.and ((hx one_pos).and
    (Filter.eventually_all.2 fun i => hx (hM i)))).exists
  refine ⟨ε, R₀, hε, fun R hR => ?_⟩
  obtain ⟨c, ρ₀, hc, hc'⟩ := hE R hR
  refine ⟨c * M', ρ₀, by positivity, fun ρ hρ w hw V s hwv hwo hs h0 => ?_⟩
  have hf := fun i => IsModePath.of_basis (m i) (hs i).1
  refine le_trans ?_ (hc' ρ hρ w hw V _ hwv hwo (fun i => ⟨hf i, fun t => by simp only [(hs i).2]⟩)
    fun i a ha t => LinearTube.setIntegral_inner_eq_zero he V.contMDiff (m i) (h0 i t) ha)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h4 : M' * ∑ i, ∫ t in 0..(T i).period, ‖s i t‖ ^ 2 ≤ ∑ i, ∫ t in 0..(T i).period,
      ∫ z, ‖(∑ j, s i t j • (m i j : ℂ → EuclideanSpace ℂ (Fin 2))) z‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (T i).period_pos.le
      ((((hs i).1.norm.pow 2).const_mul _).intervalIntegrable _ _)
      ((hf i).continuous_integral.intervalIntegrable _ _) fun t _ => ?_
    refine (mul_le_mul_of_nonneg_right (h3 i) (sq_nonneg _)).trans ((hM1 i _).trans_eq ?_)
    simp only [Finset.sum_apply, Pi.smul_apply]
  linarith [mul_le_mul_of_nonneg_right h2
    (by positivity : 0 ≤ ρ ^ 2 * ‖V‖ ^ 2 + jetNorm e 1 V ^ 2)]

end SeibergWitten.VortexLine
