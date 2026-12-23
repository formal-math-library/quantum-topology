/-
Stokes' formula on one product of coordinates, with the faces.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceLimit

/-!
# Stokes' formula near collisions

For closed forms bounded on trees, a compactly supported weight on configurations grouped into
clusters: the product of the forms times the weight is integrable, so is the flux of the
differential of the weight, and the variation in the parameter is minus the faces minus the
integral of this flux.

## Main results

* `Manifold3.KKT.integrable_sliceDensity`
* `Manifold3.KKT.local_stokes`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi.PointClusters
open scoped Topology ENNReal Interval ContDiff

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {γ : BlockMap cl → Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U K : Set (Fin m → R3)} {W : (Fin m → R3) → ℝ}

omit [DecidableEq ι] in
/-- The integral of a nonnegative function over configurations is bounded if in the parameters
of every tree its Jacobian times it is bounded. -/
theorem exists_setLIntegral_le_of_bound [DecidableEq ι] (hKb : Bornology.IsBounded K)
    (hKm : MeasurableSet K)
    (hdiam : ∀ w ∈ K, ∀ a b : Option (Fin m), cl a = cl b → ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
    {X : Type*} (g : X → (Fin m → R3) → ℝ≥0∞)
    (hg : ∀ S ∈ clusterTrees cl, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y, ∀ q ∈ treeSector S K,
      ENNReal.ofReal |(fderiv ℝ (treePoints S) q).det| * g y (treePoints S q) ≤ C) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y, ∫⁻ x in K ∩ separatedSet cl, g y x ≤ C := by
  classical
  have := Fintype.ofFinite (clusterTrees cl)
  choose C hC hle using fun S : clusterTrees cl => hg S.1 S.2
  choose R hR hsub using fun S : clusterTrees cl => exists_coordBox_subset S.1 hKb
  refine ⟨∑ S, C S * volume (coordBox m (R S)), ENNReal.sum_ne_top.2 fun S _ =>
    ENNReal.mul_ne_top (hC S) (isCompact_coordBox _).measure_lt_top.ne, fun y => ?_⟩
  refine (setLIntegral_le_sum_trees hKm hdiam (g y)).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun S _ => ?_
  refine (setLIntegral_mono' (measurableSet_treeSector S.2.1 hKm) (hle S y)).trans ?_
  rw [setLIntegral_const]
  exact mul_le_mul' le_rfl (measure_mono (hsub S))

omit [DecidableEq ι] in
/-- Almost all configurations are distinct inside the clusters. -/
theorem ae_separatedSet : ∀ᵐ x : Fin m → R3, x ∈ separatedSet cl := by
  simp only [separatedSet, mem_ofPred_eq]
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
  by_cases hab : a = b
  · exact Eventually.of_forall fun x h => absurd hab h
  set f : BlockMap (fun _ : Option (Fin m) => (0 : ℕ)) :=
    ⟨id, fun _ => rfl, fun _ => rfl, fun _ => le_rfl⟩
  have h := volume_crossSet f (c := (a, b)) hab
  refine (ae_iff.2 (measure_mono_null ?_ h)).mono fun x hx _ _ => hx
  intro x hx
  simp only [mem_ofPred_eq, not_not] at hx
  show pairVector (a, b) (f.scaleMap 0 x) = 0
  rw [show f.scaleMap 0 x = x from funext fun v => by
    simp [BlockMap.scaleMap, f, position_apply], pairVector_apply, hx, sub_self]

variable (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) (hWU : tsupport W ⊆ U)
  (hdiam : ∀ w ∈ tsupport W, ∀ a b : Option (Fin m), cl a = cl b →
    ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
  (hC1 : ∀ h ∈ T, ∀ t, ∀ x ∈ U, x ∈ separatedSet cl → ContDiffAt ℝ 1 (β h) (t, x))
  (hbdd : IsTreeBounded cl T β I (tsupport W))
include hW hWc hWU hdiam hC1 hbdd

omit hWU hC1 in
/-- The weighted product and the flux of the differential of the weight have bounded absolute
integrals. -/
theorem exists_bound_sliceDensity : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ I,
    ∫⁻ x, ‖W x * sliceDensity hp hT β (t, x)‖ₑ ≤ C ∧
      ∫⁻ x, ‖fluxDensity hp hT β (t, x) (fderiv ℝ W x)‖ₑ ≤ C := by
  have hK := hWc.isCompact
  obtain ⟨Cw, hCw⟩ := hW.continuous.bounded_above_of_compact_support hWc
  have hone : ∀ S ∈ clusterTrees cl, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t : I, ∀ q ∈ treeSector S (tsupport W),
      ENNReal.ofReal |(fderiv ℝ (treePoints S) q).det| *
        (‖W (treePoints S q) * sliceDensity hp hT β (t, treePoints S q)‖ₑ +
          ‖fluxDensity hp hT β (t, treePoints S q) (fderiv ℝ W (treePoints S q))‖ₑ) ≤ C := by
    intro S hS
    obtain ⟨C, hC⟩ := hbdd S hS
    obtain ⟨R, -, hR⟩ := exists_coordBox_subset S hK.isBounded
    obtain ⟨Cd, hCd⟩ := (isCompact_coordBox (m := m) R).exists_bound_of_continuousOn
      (f := fun q => ∑ c, |fderiv ℝ W (treePoints S q)
        (fderiv ℝ (treePoints S) q (screenVector c))|)
      (continuous_finsetSum _ fun c _ =>
        (((hW.continuous_fderiv one_ne_zero).comp (contDiff_treePoints hS.1).continuous).clm_apply
          (((contDiff_treePoints hS.1).continuous_fderiv (by simp)).clm_apply
            continuous_const)).abs).continuousOn
    set P : ℝ := Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |C| ^ T.card
    refine ⟨ENNReal.ofReal (|Cw| * P + P * |Cd|), ENNReal.ofReal_ne_top, fun t q hq => ?_⟩
    simp only [Real.enorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_add, ← abs_mul, ← abs_mul, mul_left_comm, ← sliceDensity_treeForms hp hT β,
      ← fluxDensity_treeForms hp hT β]
    refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul ((hCw _).trans (le_abs_self _))
        (abs_sliceDensity_le hp hT (treeForms S β) (hC t t.2 q hq)) (abs_nonneg _) (abs_nonneg _)
    · refine (abs_fluxDensity_le hp hT (treeForms S β) (hC t t.2 q hq) _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact (le_abs_self _).trans ((hCd q (hR q hq)).trans (le_abs_self _))
  obtain ⟨C, hC, hle⟩ := exists_setLIntegral_le_of_bound hK.isBounded hK.measurableSet hdiam
    (fun (t : I) x => ‖W x * sliceDensity hp hT β (t.1, x)‖ₑ +
      ‖fluxDensity hp hT β (t.1, x) (fderiv ℝ W x)‖ₑ) hone
  refine ⟨C, hC, fun t ht => ?_⟩
  have key : ∀ g : (Fin m → R3) → ℝ≥0∞,
      (∀ x, x ∉ tsupport W → g x = 0) →
      (∀ x, g x ≤ ‖W x * sliceDensity hp hT β (t, x)‖ₑ +
        ‖fluxDensity hp hT β (t, x) (fderiv ℝ W x)‖ₑ) → ∫⁻ x, g x ≤ C := by
    intro g h0 hg
    refine le_trans ?_ (hle ⟨t, ht⟩)
    rw [← lintegral_indicator (hK.measurableSet.inter ?_)]
    swap
    · have : separatedSet cl = ⋂ a, ⋂ b, {x : Fin m → R3 |
          a ≠ b → cl a = cl b → a.elim 0 x ≠ b.elim 0 x} := by
        ext x; simp [separatedSet]
      rw [this]
      refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
      simp only [← position_apply]
      by_cases hab : a ≠ b ∧ cl a = cl b
      · rw [show {x : Fin m → R3 | a ≠ b → cl a = cl b → position a x ≠ position b x} =
          {x | position a x ≠ position b x} from Set.ext fun x =>
            ⟨fun h => h hab.1 hab.2, fun h _ _ => h⟩]
        exact (isOpen_ne_fun (position a).continuous (position b).continuous).measurableSet
      · rw [show {x : Fin m → R3 | a ≠ b → cl a = cl b → position a x ≠ position b x} = univ from
          Set.eq_univ_of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hab]
        exact MeasurableSet.univ
    refine lintegral_mono_ae ((ae_separatedSet (cl := cl)).mono fun x hx => ?_)
    by_cases hxK : x ∈ tsupport W
    · rw [indicator_of_mem (show x ∈ tsupport W ∩ separatedSet cl from ⟨hxK, hx⟩)]
      exact hg x
    · simp [h0 x hxK]
  refine ⟨key _ (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) fun x =>
    le_self_add, key _ (fun x hx => ?_) fun x => le_add_self⟩
  have h0 : fderiv ℝ W x = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [h0, fluxDensity, fluxForm_apply]

variable (hU : IsOpen U)
include hU

omit hWc hdiam hbdd hU in
/-- The two functions are measurable. -/
theorem aestronglyMeasurable_sliceDensity (t : ℝ) :
    AEStronglyMeasurable (fun x => W x * sliceDensity hp hT β (t, x)) volume ∧
      AEStronglyMeasurable (fun x => fluxDensity hp hT β (t, x) (fderiv ℝ W x)) volume := by
  set S : Set (Fin m → R3) := {x | ∀ c ∈ clusterPairs cl, pairVector c x ≠ 0} with hS
  have hSo : IsOpen S := by
    simp only [hS, ofPred_forall]
    exact isOpen_biInter_finset fun c _ => isOpen_ne.preimage (pairVector c).continuous
  have hsep : ∀ x, x ∈ S ↔ x ∈ separatedSet cl := fun x => by
    simp [hS, separatedSet, mem_clusterPairs, pairVector_apply, sub_eq_zero]
  have hae : ∀ᵐ x : Fin m → R3, x ∈ S :=
    (ae_separatedSet (cl := cl)).mono fun x hx => (hsep x).2 hx
  have hcβ : ∀ x ∈ U, x ∈ S → ∀ h ∈ T, ContinuousAt (fun y => β h (t, y)) x :=
    fun x hx hxS h hh => ((hC1 h hh t x hx ((hsep x).1 hxS)).continuousAt).comp
      (continuous_const.prodMk continuous_id).continuousAt
  constructor
  · suffices h : ContinuousOn (fun x => W x * sliceDensity hp hT β (t, x)) S by
      have h1 := h.aestronglyMeasurable (μ := volume) hSo.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (s := S) hae] at h1
    intro x hxS
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hx : x ∈ tsupport W
    · refine hW.continuous.continuousAt.mul ?_
      simp only [sliceDensity, edgeForm_apply, formsAt_apply]
      exact tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul (tendsto_finsetProd _
        fun h hh => (((hcβ x (hWU hx) hxS h hh).clm_apply continuousAt_const).clm_apply
          continuousAt_const).tendsto)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  · suffices h : ContinuousOn (fun x => fluxDensity hp hT β (t, x) (fderiv ℝ W x)) S by
      have h1 := h.aestronglyMeasurable (μ := volume) hSo.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (s := S) hae] at h1
    intro x hxS
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hx : x ∈ tsupport W
    · exact continuousAt_fluxDensity hp hT (γ := fun y => (t, y))
        (hcβ x (hWU hx) hxS) (hW.continuous_fderiv one_ne_zero).continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv (𝕜 := ℝ)] with y hy
      simp [hy, fluxDensity, fluxForm_apply]

omit hU in
/-- **The weighted product is integrable**, and so is the flux of the weight. -/
theorem integrable_sliceDensity {t : ℝ} (ht : t ∈ I) :
    Integrable (fun x => W x * sliceDensity hp hT β (t, x)) ∧
      Integrable fun x => fluxDensity hp hT β (t, x) (fderiv ℝ W x) := by
  obtain ⟨C, hC, hle⟩ := exists_bound_sliceDensity hp hT hW hWc hdiam hbdd
  obtain ⟨h1, h2⟩ := aestronglyMeasurable_sliceDensity hp hT hW hWU hC1 (cl := cl) t
  exact ⟨⟨h1, lt_of_le_of_lt (hle t ht).1 hC.lt_top⟩, ⟨h2, lt_of_le_of_lt (hle t ht).2 hC.lt_top⟩⟩

open scoped Classical in
/-- **Stokes' formula near collisions.** -/
theorem local_stokes [Fintype (BlockMap cl)]
    (hclosed : ∀ h ∈ T, ∀ t, ∀ x ∈ U, x ∈ separatedSet cl → ∀ a u v,
      fderiv ℝ (β h) (t, x) a u v + fderiv ℝ (β h) (t, x) u v a +
        fderiv ℝ (β h) (t, x) v a u = 0)
    (hlim : ∀ f : BlockMap cl, f.Nontrivial → f.HasScaledLimit T β (γ f) I U)
    {a b : ℝ} (hab : uIcc a b ⊆ I) :
    (∫ x, W x * sliceDensity hp hT β (b, x)) - (∫ x, W x * sliceDensity hp hT β (a, x)) =
      -(∫ t in a..b, ∑ f ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := cl)),
          ∫ q, f.faceDensity hp hT W (γ f) t q) -
        ∫ t in a..b, ∫ x, fluxDensity hp hT β (t, x) (fderiv ℝ W x) := by
  obtain ⟨C, hC, hle⟩ := exists_bound_sliceDensity hp hT hW hWc hdiam hbdd
  have hcont : ∀ h ∈ T, ∀ t, ∀ x ∈ U, x ∈ separatedSet cl → ContinuousAt (β h) (t, x) :=
    fun h hh t x hx hs => (hC1 h hh t x hx hs).continuousAt
  have hcut := tendsto_intervalIntegral_cutoffIntegrand hp hT hU hW.continuous hWc hWU hdiam hcont
    hbdd hlim hab
  -- the part of the differential of the weight
  set D : ℝ → ℝ → (Fin m → R3) → ℝ := fun ε t x =>
    cutoff cl ε x * fluxDensity hp hT β (t, x) (fderiv ℝ W x) with hD
  have hDcont : ∀ ε, 0 < ε → Continuous (fun q : ℝ × (Fin m → R3) => D ε q.1 q.2) := by
    intro ε hε
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : x ∈ tsupport W
    swap
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        ((notMem_tsupport_iff_eventuallyEq.1 hx).fderiv (𝕜 := ℝ))] with q hq
      simp [hD, hq, fluxDensity, fluxForm_apply]
    by_cases hs : x ∈ separatedSet cl
    · exact ((contDiff_cutoff cl ε).continuous.comp continuous_snd).continuousAt.mul
        (continuousAt_fluxDensity hp hT (γ := fun q : ℝ × (Fin m → R3) => (q.1, q.2))
          (fun h hh => hcont h hh t x (hWU hx) hs)
          ((hW.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt)
    · simp only [separatedSet, mem_ofPred_eq, not_forall] at hs
      obtain ⟨u, v, huv, hcl, heq⟩ := hs
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        (cutoff_eventuallyEq_zero hε (c := (u, v)) ((mem_clusterPairs cl).2 ⟨huv, hcl⟩)
          (by rw [pairVector_apply, not_not.1 heq, sub_self, norm_zero]; exact hε))] with q hq
      simp [hD, hq]
  have hDsupp : ∀ ε t x, x ∉ tsupport W → D ε t x = 0 := fun ε t x hx => by
    rw [hD]
    simp only
    rw [(notMem_tsupport_iff_eventuallyEq.1 hx).fderiv_eq (f := fun _ => (0 : ℝ))]
    simp [fluxDensity, fluxForm_apply]
  have hDlim : Tendsto (fun ε => ∫ t in a..b, ∫ x, D ε t x) (𝓝[>] 0)
      (𝓝 (∫ t in a..b, ∫ x, fluxDensity hp hT β (t, x) (fderiv ℝ W x))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C.toReal)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Continuous.aestronglyMeasurable ?_
      exact (continuous_parametric_integral_of_continuous (μ := volume) (f := fun t x => D ε t x)
        (hDcont ε hε) hWc.isCompact).congr fun t =>
          setIntegral_eq_integral_of_forall_compl_eq_zero (hDsupp ε t)
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun t ht => ?_
      refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hC ?_)
      refine (lintegral_mono fun x => ?_).trans (hle t (hab (uIoc_subset_uIcc ht))).2
      rw [ofReal_norm, hD, enorm_mul]
      refine mul_le_of_le_one_left zero_le ?_
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (cutoff_nonneg _ _ _)]
      exact ENNReal.ofReal_le_one.2 (cutoff_le_one _ _ _)
    · refine Eventually.of_forall fun t ht => ?_
      have hi := (integrable_sliceDensity hp hT hW hWc hWU hdiam hC1 hbdd
        (hab (uIoc_subset_uIcc ht))).2
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => ‖fluxDensity hp hT β (t, x) (fderiv ℝ W x)‖)
        (Eventually.of_forall fun ε =>
          (contDiff_cutoff cl ε).continuous.aestronglyMeasurable.mul hi.1)
        (Eventually.of_forall fun ε => Eventually.of_forall fun x => ?_) hi.norm ?_
      · rw [norm_mul, Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _ _)
      · filter_upwards [ae_separatedSet (cl := cl)] with x hx
        simpa using (tendsto_cutoff (cl := cl) fun c hc h => by
          obtain ⟨u, v⟩ := c
          obtain ⟨huv, hcl⟩ := (mem_clusterPairs cl).1 hc
          exact hx u v huv hcl (sub_eq_zero.1 (by rwa [pairVector_apply] at h))).mul_const
            (fluxDensity hp hT β (t, x) (fderiv ℝ W x))
  -- the left side
  have hleft : ∀ s ∈ I, Tendsto (fun ε => ∫ x, cutoff cl ε x * W x * sliceDensity hp hT β (s, x))
      (𝓝[>] 0) (𝓝 (∫ x, W x * sliceDensity hp hT β (s, x))) := by
    intro s hs
    have hi := (integrable_sliceDensity hp hT hW hWc hWU hdiam hC1 hbdd hs).1
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖W x * sliceDensity hp hT β (s, x)‖)
      (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε =>
        Eventually.of_forall fun x => ?_) hi.norm ?_
    · simp only [mul_assoc]
      exact (contDiff_cutoff cl ε).continuous.aestronglyMeasurable.mul hi.1
    · rw [mul_assoc, norm_mul, Real.norm_of_nonneg (cutoff_nonneg _ _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _ _ _)
    · filter_upwards [ae_separatedSet (cl := cl)] with x hx
      simp only [mul_assoc]
      simpa using (tendsto_cutoff (cl := cl) fun c hc h => by
        obtain ⟨u, v⟩ := c
        obtain ⟨huv, hcl⟩ := (mem_clusterPairs cl).1 hc
        exact hx u v huv hcl (sub_eq_zero.1 (by rwa [pairVector_apply] at h))).mul_const
          (W x * sliceDensity hp hT β (s, x))
  refine tendsto_nhds_unique ((hleft b (hab right_mem_uIcc)).sub (hleft a (hab left_mem_uIcc)))
    (Tendsto.congr' ?_ (hcut.neg.sub hDlim))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  replace hε : (0 : ℝ) < ε := hε
  -- the support of the weight times the cutoff
  have hφ : ContDiff ℝ 1 fun x => cutoff cl ε x * W x :=
    ((contDiff_cutoff cl ε).of_le (by simp)).mul hW
  have hφc : HasCompactSupport fun x => cutoff cl ε x * W x := hWc.mul_left
  have hφs : ∀ x ∈ tsupport (fun x => cutoff cl ε x * W x), x ∈ U ∧ x ∈ separatedSet cl := by
    intro x hx
    refine ⟨hWU (tsupport_mul_subset_right hx), fun u v huv hcl heq => ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [cutoff_eventuallyEq_zero hε (c := (u, v)) ((mem_clusterPairs cl).2 ⟨huv, hcl⟩)
      (show ‖pairVector (u, v) x‖ < ε by rw [pairVector_apply, heq, sub_self, norm_zero]; exact hε)]
      with y hy
    simp [hy]
  rw [integral_mul_sliceDensity_sub hp hT hφ hφc
    (fun h hh t x hx => hC1 h hh t x (hφs x hx).1 (hφs x hx).2)
    (fun h hh t x hx => hclosed h hh t x (hφs x hx).1 (hφs x hx).2) a b]
  have hsplit : ∀ t, (∫ x, fluxDensity hp hT β (t, x) (fderiv ℝ (fun x => cutoff cl ε x * W x) x)) =
      (∫ x, cutoffIntegrand hp hT cl β W t ε x) + ∫ x, D ε t x := by
    intro t
    have hci : Continuous (cutoffIntegrand hp hT cl β W t ε) :=
      continuous_cutoffIntegrand hp hT hW.continuous hε fun h hh x hx hs =>
        (hcont h hh t x (hWU hx) hs).comp (continuous_const.prodMk continuous_id).continuousAt
    have hDi : Integrable (D ε t) :=
      ((hDcont ε hε).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hWc.isCompact fun x hx =>
          by_contra fun h => hx (hDsupp ε t x h))
    rw [← integral_add (hci.integrable_of_hasCompactSupport hWc.mul_right) hDi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [fderiv_fun_mul ((contDiff_cutoff cl ε).differentiable (by simp) x)
      (hW.differentiable one_ne_zero x)]
    simp only [cutoffIntegrand, hD, fluxDensity, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, fluxForm_add, fluxForm_smul, AlternatingMap.add_apply,
      AlternatingMap.smul_apply, smul_eq_mul]
    exact add_comm _ _
  simp only [hsplit]
  rw [intervalIntegral.integral_add
    ((continuous_integral_cutoffIntegrand hp hT hW.continuous hWc hWU hcont hε).intervalIntegrable
      a b)
    (((continuous_parametric_integral_of_continuous (μ := volume) (f := fun t x => D ε t x)
      (hDcont ε hε) hWc.isCompact).congr fun t =>
        setIntegral_eq_integral_of_forall_compl_eq_zero (hDsupp ε t)).intervalIntegrable a b),
    neg_add, sub_eq_add_neg]

end Manifold3.KKT

end
