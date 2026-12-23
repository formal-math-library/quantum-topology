/-
The flux of the cutoff, dominated in tree coordinates.
-/
import Canon.Lemmas.Jacobi.PointClusters.Extension
import Canon.Lemmas.Manifold3.KKT.Stokes.Cutoff
import Canon.Lemmas.Manifold3.KKT.Stokes.RatioWindow
import Canon.Lemmas.Manifold3.KKT.Stokes.TreeCoords

/-!
# The flux of the cutoff

If the forms pulled back to the parameters of the trees are bounded, the absolute integral of the
flux of the differential of the cutoff is bounded, whatever the scale, and its part where some
pair is at an intermediate distance, far more than the scale and still small, tends to zero.

## Main definitions

* `Manifold3.KKT.IsTreeBounded`: the hypothesis.
* `Manifold3.KKT.intermediateSet`: the configurations with a pair at an intermediate distance.

## Main results

* `Manifold3.KKT.exists_lintegral_cutoff_flux_le`
* `Manifold3.KKT.exists_lintegral_intermediate_le`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Jacobi.PointClusters Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  {ι : Type*} [DecidableEq ι]

/-- On the parameters of every tree with configurations in `K` the pulled-back forms are bounded,
uniformly for parameters in `I`. -/
def IsTreeBounded (cl : Option (Fin m) → ι) (T : Finset (Fin m × Fin 3))
    (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (I : Set ℝ) (K : Set (Fin m → R3)) : Prop :=
  ∀ S ∈ clusterTrees cl, ∃ C : ℝ, ∀ t ∈ I, ∀ q ∈ treeSector S K, ∀ h ∈ T, ∀ u v,
    |treeForms S β h (t, q) u v| ≤ C * ‖u‖ * ‖v‖

/-- The configurations with a pair of one cluster at a distance between `ε / δ` and `δ`. -/
def intermediateSet (cl : Option (Fin m) → ι) (δ ε : ℝ) : Set (Fin m → R3) :=
  {x | ∃ c ∈ clusterPairs cl, ε < δ * ‖pairVector c x‖ ∧ ‖pairVector c x‖ < δ}

variable {cl : Option (Fin m) → ι}

theorem measurableSet_intermediateSet (δ ε : ℝ) : MeasurableSet (intermediateSet cl δ ε) := by
  have h : intermediateSet cl δ ε = ⋃ c ∈ clusterPairs cl,
      {x | ε < δ * ‖pairVector c x‖} ∩ {x | ‖pairVector c x‖ < δ} := by
    ext x
    simp only [intermediateSet, mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun c _ =>
    ((isOpen_lt continuous_const (continuous_const.mul (pairVector c).continuous.norm)).inter
      (isOpen_lt (pairVector c).continuous.norm continuous_const)).measurableSet

variable (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
  {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {K : Set (Fin m → R3)}

/-- The absolute value of the flux of the differential of the cutoff. -/
def cutoffFlux (cl : Option (Fin m) → ι)
    (β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t ε : ℝ) (x : Fin m → R3) : ℝ≥0∞ :=
  ‖fluxDensity hp hT β (t, x) (fderiv ℝ (cutoff cl ε) x)‖ₑ

omit hp hT in
/-- Two points of one tree differ by a scale times a smooth function bounded below. -/
theorem exists_pair_factor {S : Tree m} (hS : S ∈ clusterTrees cl)
    {c : Option (Fin m) × Option (Fin m)} (hc : c ∈ clusterPairs cl) :
    ∃ (k : Fin m) (g : (Fin m → R3) → R3), S.parent k ≠ none ∧ ContDiff ℝ ∞ g ∧
      (∀ q, pairVector c (treePoints S q) = S.scale q k • g q) ∧
      ∀ q, S.Admissible q → (1 / 3 : ℝ) ^ (m + 1) ≤ ‖g q‖ := by
  obtain ⟨a, b⟩ := c
  obtain ⟨hab, hcl⟩ := (mem_clusterPairs cl).1 hc
  obtain ⟨k, g, hk, -, hg, hid, hbd⟩ :=
    S.exists_factor hS.1 b a ((hS.2 b a).2 hcl.symm) hab.symm
  refine ⟨k, g, hk, hg, fun q => ?_, fun q hq => le_trans ?_ (hbd q hq)⟩
  · rw [pairVector_apply, ← point_eq_elim, ← point_eq_elim, hid]
  · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have hlvl : ∀ x : Option (Fin m), S.lvl x ≤ m + 1 := fun x => by
      cases x with
      | none => simp
      | some v => simp only [Tree.lvl_some]; omega
    exact max_le (hlvl b) (hlvl a)

/-- The bounds in the parameters of one tree. -/
theorem exists_sector_bounds {S : Tree m} (hS : S ∈ clusterTrees cl)
    (hK : Bornology.IsBounded K) (hKm : MeasurableSet K) (hbdd : IsTreeBounded cl T β I K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ G : ℝ → ℝ≥0∞, Tendsto G (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε, 0 < ε → ∀ t ∈ I, ∫⁻ q in treeSector S K,
        ENNReal.ofReal |(fderiv ℝ (treePoints S) q).det| *
          cutoffFlux hp hT cl β t ε (treePoints S q) ≤ C) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ε, 0 < ε → ∀ t ∈ I,
        ∫⁻ q in treeSector S K ∩ treePoints S ⁻¹' intermediateSet cl δ ε,
          ENNReal.ofReal |(fderiv ℝ (treePoints S) q).det| *
            cutoffFlux hp hT cl β t ε (treePoints S q) ≤ G δ := by
  classical
  obtain ⟨C₀, hC₀⟩ := hbdd S hS
  obtain ⟨Cb, hCb0, hCb⟩ := abs_fderiv_cutoff_le (cl := cl)
  obtain ⟨R, hR, hRbox⟩ := exists_coordBox_subset S hK
  choose k g hk hg hid hbd using fun c : clusterPairs cl => exists_pair_factor hS c.2
  set c₀ : ℝ := (1 / 3) ^ (m + 1)
  have hc₀ : 0 < c₀ := pow_pos (by norm_num) _
  set A : ℝ := 2 / c₀ with hA
  have hA0 : 0 < A := div_pos two_pos hc₀
  obtain ⟨C₁, hC₁⟩ := (isCompact_coordBox (m := m) R).exists_bound_of_continuousOn
    (f := fun q => ∑ c, (‖g c q‖ + ‖fderiv ℝ (g c) q‖))
    (continuous_finsetSum _ fun c _ =>
      (hg c).continuous.norm.add ((hg c).continuous_fderiv (by simp)).norm).continuousOn
  have hg1 : ∀ q ∈ treeSector S K, ∀ c, ‖g c q‖ ≤ |C₁| ∧ ‖fderiv ℝ (g c) q‖ ≤ |C₁| := by
    intro q hq c
    have h := (hC₁ q (hRbox q hq)).trans (le_abs_self C₁)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun c _ => by positivity)] at h
    have hle := (Finset.single_le_sum (f := fun c => ‖g c q‖ + ‖fderiv ℝ (g c) q‖)
      (fun c _ => by positivity) (Finset.mem_univ c)).trans h
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hle,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hle⟩
  set P : ℝ := Fintype.card (Equiv.Perm (Fin m × Fin 3)) * |C₀| ^ T.card
  set C₂ : ℝ := P * (Fintype.card (Fin m × Fin 3) * (Cb * |C₁| * max A 1)) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  -- the window of one pair
  set win : ℝ → clusterPairs cl → Set (Fin m → R3) := fun ε c =>
    {q | ε ≤ ‖pairVector c.1 (treePoints S q)‖ ∧ ‖pairVector c.1 (treePoints S q)‖ ≤ 2 * ε}
    with hwin
  set F : ℝ → clusterPairs cl → (Fin m → R3) → ℝ≥0∞ := fun ε c q =>
    1 + ∑ l ∈ ratioSet S (k c), windowWeight S (k c) l A ε q with hF
  have hscale : ∀ ε q c, q ∈ treeSector S K → q ∈ win ε c → S.scale q (k c) ≤ A * ε := by
    intro ε q c hq hw
    have h := hw.2
    rw [hid, norm_smul, Real.norm_of_nonneg (S.scale_pos hq.1.1 _).le] at h
    rw [hA, div_mul_eq_mul_div, le_div_iff₀ hc₀]
    exact (mul_le_mul_of_nonneg_left (hbd c q hq.1) (S.scale_pos hq.1.1 _).le).trans h
  -- the pointwise bound
  have hpt : ∀ ε, 0 < ε → ∀ t ∈ I, ∀ q ∈ treeSector S K,
      ENNReal.ofReal |(fderiv ℝ (treePoints S) q).det| *
          cutoffFlux hp hT cl β t ε (treePoints S q) ≤
        ENNReal.ofReal C₂ * ∑ c, (win ε c).indicator (F ε c) q := by
    intro ε hε t ht q hq
    set w : clusterPairs cl → ℝ := fun c => if q ∈ win ε c then
      1 + ∑ l ∈ ratioSet S (k c), otherRatios S (k c) l q / ε else 0 with hw
    have hoth : ∀ c l, 0 ≤ otherRatios S (k c) l q / ε := fun c l =>
      div_nonneg (otherRatios_pos S hq.1.1 _ _).le hε.le
    have hw0 : ∀ c, 0 ≤ w c := fun c => by
      simp only [hw]
      split_ifs
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => hoth c l)
      · exact le_rfl
    have hdiff : ∀ c : clusterPairs cl, HasFDerivAt
        (fun q => pairVector c.1 (treePoints S q))
        (S.scale q (k c) • fderiv ℝ (g c) q +
          (fderiv ℝ (fun q => S.scale q (k c)) q).smulRight (g c q)) q := fun c => by
      rw [show (fun q => pairVector c.1 (treePoints S q)) = fun q => S.scale q (k c) • g c q from
        funext (hid c)]
      exact (((S.contDiff_scale (k c)).differentiable (by simp)) q).hasFDerivAt.fun_smul
        (((hg c).differentiable (by simp)) q).hasFDerivAt
    have hstep : ∀ a, |(fderiv ℝ (cutoff cl ε) (treePoints S q))
        (fderiv ℝ (treePoints S) q (screenVector a))| ≤ ∑ c, Cb * |C₁| * max A 1 * w c := by
      intro a
      refine (hCb hε _ _).trans ?_
      rw [← Finset.sum_coe_sort (clusterPairs cl)]
      refine Finset.sum_le_sum fun c _ => ?_
      have hder : pairVector c.1 (fderiv ℝ (treePoints S) q (screenVector a)) =
          S.scale q (k c) • fderiv ℝ (g c) q (screenVector a) +
            fderiv ℝ (fun q => S.scale q (k c)) q (screenVector a) • g c q := by
        have e := ((pairVector c.1).hasFDerivAt.comp q
          ((contDiff_treePoints hS.1).differentiable (by simp) q).hasFDerivAt).unique (hdiff c)
        exact DFunLike.congr_fun e (screenVector a)
      simp only [hw]
      split_ifs with h1 h2 h2
      · rw [hder]
        have hs := (S.scale_pos hq.1.1 (k c)).le
        have hsA := hscale ε q c hq h2
        have hgb := hg1 q hq c
        calc Cb / ε * ‖S.scale q (k c) • fderiv ℝ (g c) q (screenVector a) +
              fderiv ℝ (fun q => S.scale q (k c)) q (screenVector a) • g c q‖
            ≤ Cb / ε * (A * ε * |C₁| +
                (∑ l ∈ ratioSet S (k c), otherRatios S (k c) l q) * |C₁|) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCb0 hε.le)
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_of_nonneg hs]
                refine mul_le_mul hsA ?_ (norm_nonneg _) (mul_nonneg hA0.le hε.le)
                exact ((fderiv ℝ (g c) q).le_opNorm_of_le (norm_screenVector a).le).trans
                  (by rw [mul_one]; exact hgb.2)
              · rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul (abs_fderiv_scale_le S hq.1.1 _ a) hgb.1 (norm_nonneg _)
                  (Finset.sum_nonneg fun l _ => (otherRatios_pos S hq.1.1 _ _).le)
          _ = Cb * |C₁| * (A + ∑ l ∈ ratioSet S (k c), otherRatios S (k c) l q / ε) := by
              rw [← Finset.sum_div]
              field_simp
          _ ≤ Cb * |C₁| * max A 1 *
              (1 + ∑ l ∈ ratioSet S (k c), otherRatios S (k c) l q / ε) := by
              rw [mul_assoc (Cb * |C₁|), mul_add (max A 1), mul_one]
              refine mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) ?_) (by positivity)
              exact le_mul_of_one_le_left (Finset.sum_nonneg fun l _ => hoth c l) (le_max_right _ _)
      · exact absurd h1 h2
      · exact absurd h2 h1
      · simp
    have hreal : |(fderiv ℝ (treePoints S) q).det| *
        |fluxDensity hp hT β (t, treePoints S q) (fderiv ℝ (cutoff cl ε) (treePoints S q))| ≤
        C₂ * ∑ c, w c := by
      rw [← abs_mul, ← fluxDensity_treeForms]
      refine (abs_fluxDensity_le hp hT (treeForms S β) (hC₀ t ht q hq) _).trans
        (le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hstep a)
          (by positivity)) (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hC₂]
      ring
    rw [cutoffFlux, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_mul hC₂0, ENNReal.ofReal_sum_of_nonneg fun c _ => hw0 c]
    refine mul_le_mul' le_rfl (Finset.sum_le_sum fun c _ => ?_)
    simp only [hw]
    split_ifs with h
    · rw [indicator_of_mem h, ENNReal.ofReal_add zero_le_one
        (Finset.sum_nonneg fun l _ => hoth c l), ENNReal.ofReal_one,
        ENNReal.ofReal_sum_of_nonneg fun l _ => hoth c l]
      refine add_le_add le_rfl (Finset.sum_le_sum fun l hl => le_of_eq ?_)
      rw [windowWeight, indicator_of_mem]
      refine ⟨hq.1.1 l ((mem_ratioSet S).1 hl).1, otherRatios_pos S hq.1.1 _ _, ?_⟩
      rw [← scale_eq_mul_otherRatios S hl]
      exact hscale ε q c hq h
    · simp
  have hFm : ∀ ε c, Measurable (F ε c) := fun ε c =>
    measurable_const.add (Finset.measurable_sum _ fun l _ => measurable_windowWeight S _ _ _ _)
  have hwm : ∀ ε c, MeasurableSet (win ε c) := fun ε c =>
    ((isClosed_le continuous_const
      ((pairVector c.1).continuous.comp (contDiff_treePoints hS.1).continuous).norm).inter
      (isClosed_le ((pairVector c.1).continuous.comp (contDiff_treePoints hS.1).continuous).norm
        continuous_const)).measurableSet
  have hsub : treeSector S K ⊆ coordBox m R := hRbox
  set N : ℝ≥0∞ := (ENNReal.ofReal (2 * R))⁻¹ * ENNReal.ofReal A
  have hN : N ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by simp [hR])) ENNReal.ofReal_ne_top
  have hvol : volume (coordBox m R) ≠ ⊤ := (isCompact_coordBox R).measure_lt_top.ne
  refine ⟨ENNReal.ofReal C₂ * ∑ c, (volume (coordBox m R) +
      (ratioSet S (k c)).card * (N * volume (coordBox m R))), ?_, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun c _ =>
      ENNReal.add_ne_top.2 ⟨hvol, ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hN hvol)⟩)
  -- the small sets
  set small : ℝ → clusterPairs cl → Set (Fin m → R3) := fun δ c' =>
    {q | 0 < S.scale q (k c') ∧ S.scale q (k c') < δ / c₀} with hsmall
  set B : ℝ → clusterPairs cl → clusterPairs cl → Fin m → Set (Fin m → R3) := fun δ c' c l =>
    if l ∈ ratioSet S (k c') then
      {q | 0 < S.between q (k c') (k c) ∧ S.between q (k c') (k c) < δ * (A * |C₁|)}
    else small δ c' with hB
  have hsm : ∀ δ c', MeasurableSet (small δ c') := fun δ c' =>
    ((isOpen_lt continuous_const (S.contDiff_scale _).continuous).inter
      (isOpen_lt (S.contDiff_scale _).continuous continuous_const)).measurableSet
  have hBm : ∀ δ c' c l, MeasurableSet (B δ c' c l) := fun δ c' c l => by
    simp only [hB]
    split_ifs
    · exact ((isOpen_lt continuous_const (S.contDiff_between _ _).continuous).inter
        (isOpen_lt (S.contDiff_between _ _).continuous continuous_const)).measurableSet
    · exact hsm δ c'
  refine ⟨fun δ => ENNReal.ofReal C₂ * ∑ c', ∑ c, (volume (coordBox m R ∩ small δ c') +
    ∑ l ∈ ratioSet S (k c), N * volume (coordBox m R ∩ B δ c' c l)), ?_, ?_, ?_⟩
  · have hz : ∀ f : (Fin m → R3) → ℝ, Continuous f → ∀ a : ℝ, 0 ≤ a → Tendsto
        (fun δ => volume (coordBox m R ∩ {q | 0 < f q ∧ f q < δ * a})) (𝓝[>] 0) (𝓝 0) := by
      intro f hf a ha
      rcases ha.eq_or_lt with rfl | ha'
      · refine tendsto_const_nhds.congr fun δ => ?_
        rw [show {q | 0 < f q ∧ f q < δ * 0} = ∅ from
          eq_empty_of_forall_notMem fun q hq => by
            rw [mul_zero] at hq; exact lt_asymm hq.1 hq.2]
        simp
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      have hmul : Tendsto (fun δ : ℝ => δ * a) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact mul_pos hδ ha'
      exact hmul.eventually (exists_small_positive hf.measurable
        (measurableSet_coordBox R) hvol (η := η) hη.ne')
    have hzs : ∀ c', Tendsto (fun δ => volume (coordBox m R ∩ small δ c')) (𝓝[>] 0) (𝓝 0) :=
      fun c' => by
        simpa [hsmall, div_eq_mul_inv] using
          hz _ (S.contDiff_scale (k c')).continuous c₀⁻¹ (inv_nonneg.2 hc₀.le)
    have hzB : ∀ c' c l, Tendsto (fun δ => volume (coordBox m R ∩ B δ c' c l)) (𝓝[>] 0) (𝓝 0) :=
      fun c' c l => by
        simp only [hB]
        split_ifs
        · exact hz _ (S.contDiff_between _ _).continuous _ (by positivity)
        · exact hzs c'
    have hsum : Tendsto (fun δ => ∑ c', ∑ c, (volume (coordBox m R ∩ small δ c') +
        ∑ l ∈ ratioSet S (k c), N * volume (coordBox m R ∩ B δ c' c l))) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun c' _ => tendsto_finsetSum Finset.univ fun c _ =>
        (hzs c').add (tendsto_finsetSum (ratioSet S (k c)) fun l _ =>
          ENNReal.Tendsto.const_mul (hzB c' c l) (Or.inr hN))
      simpa using h
    simpa using ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.ofReal_ne_top (r := C₂)))
  · intro ε hε t ht
    refine (setLIntegral_mono' (measurableSet_treeSector hS.1 hKm) (hpt ε hε t ht)).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => (hFm ε c).indicator (hwm ε c))]
    refine mul_le_mul' le_rfl ?_
    rw [lintegral_finsetSum _ fun c _ => (hFm ε c).indicator (hwm ε c)]
    refine Finset.sum_le_sum fun c _ => ?_
    refine (lintegral_mono fun q => indicator_le_self _ _ q).trans
      ((lintegral_mono_set hsub).trans ?_)
    rw [hF, lintegral_add_left measurable_const,
      lintegral_finsetSum _ fun l _ => measurable_windowWeight S _ _ _ _, setLIntegral_one]
    refine add_le_add le_rfl ((Finset.sum_le_card_nsmul _ _ (N * volume (coordBox m R))
      fun l _ => ?_).trans_eq (by rw [nsmul_eq_mul]))
    have := setLIntegral_windowWeight_le S (k c) l hR hε (A := A) (B := univ) MeasurableSet.univ
      (fun _ _ => Iff.rfl)
    rwa [inter_univ] at this
  -- the intermediate part
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * (|C₁| * A * 2 ^ m) < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (((continuous_mul_const (|C₁| * A * 2 ^ m)).tendsto' 0 0 (zero_mul _)).eventually_lt_const
        zero_lt_one)
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ1 hδ0
  intro ε hε t ht
  replace hδ0 : (0 : ℝ) < δ := hδ0
  set bad : Set (Fin m → R3) := treeSector S K ∩ treePoints S ⁻¹' intermediateSet cl δ ε
  have hbadm : MeasurableSet bad := (measurableSet_treeSector hS.1 hKm).inter
    ((contDiff_treePoints hS.1).continuous.measurable (measurableSet_intermediateSet δ ε))
  have hmem : ∀ q ∈ bad, ∀ c, q ∈ win ε c → ∃ c', q ∈ small δ c' ∧
      ∀ l ∈ ratioSet S (k c), q ∈ B δ c' c l := by
    rintro q ⟨hq, x, hx, hx1, hx2⟩ c hw
    set c' : clusterPairs cl := ⟨x, hx⟩
    set j := k c'
    have hsj := S.scale_pos hq.1.1 j
    rw [hid c', norm_smul, Real.norm_of_nonneg hsj.le] at hx1 hx2
    have hlow : ε < δ * (S.scale q j * |C₁|) := hx1.trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg1 q hq c').1 hsj.le) hδ0.le)
    have hup : S.scale q j < δ / c₀ := by
      rw [lt_div_iff₀ hc₀]
      exact (mul_le_mul_of_nonneg_left (hbd c' q hq.1) hsj.le).trans_lt hx2
    have hsk := hscale ε q c hq hw
    refine ⟨c', ⟨hsj, hup⟩, fun l hl => ?_⟩
    simp only [hB]
    split_ifs with hlj
    · refine ⟨S.between_pos hq.1.1 _ _, ?_⟩
      rcases le_or_gt (S.rank j) (S.rank (k c)) with hjk | hjk
      · rw [S.scale_eq_mul_between q hjk] at hsk
        have h1 : S.scale q j * S.between q j (k c) < S.scale q j * (δ * (A * |C₁|)) :=
          hsk.trans_lt ((mul_lt_mul_of_pos_left hlow hA0).trans_le (le_of_eq (by ring)))
        exact lt_of_mul_lt_mul_left h1 hsj.le
      · exfalso
        have hb : S.between q (k c) j ≤ 2 ^ m := by
          refine ((Finset.prod_le_prod (fun n hn =>
            (hq.1.1 n (Finset.mem_filter.1 hn).2.1).le) fun n hn =>
            (hq.1.2.1 n (Finset.mem_filter.1 hn).2.1).1).trans_eq
            (Finset.prod_const (2 : ℝ))).trans ?_
          exact pow_le_pow_right₀ one_le_two ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
        have h1 : ε < δ * (A * ε * 2 ^ m * |C₁|) := hlow.trans_le (by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hδ0.le
          rw [S.scale_eq_mul_between q hjk.le]
          exact mul_le_mul hsk hb (S.between_pos hq.1.1 _ _).le (mul_nonneg hA0.le hε.le))
        have h2 : δ * (A * ε * 2 ^ m * |C₁|) = δ * (|C₁| * A * 2 ^ m) * ε := by ring
        rw [h2] at h1
        exact absurd h1 (not_lt.2 (mul_le_of_le_one_left hε.le hδ1.le))
    · exact ⟨hsj, hup⟩
  refine (setLIntegral_mono' hbadm fun q hq => hpt ε hε t ht q hq.1).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => (hFm ε c).indicator (hwm ε c))]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_finsetSum _ fun c _ => (hFm ε c).indicator (hwm ε c), Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  have hle : ∀ q ∈ bad, (win ε c).indicator (F ε c) q ≤
      ∑ c', ((small δ c').indicator 1 q +
        ∑ l ∈ ratioSet S (k c), (B δ c' c l).indicator (windowWeight S (k c) l A ε) q) := by
    intro q hq
    by_cases hw : q ∈ win ε c
    · obtain ⟨c', hs, hl⟩ := hmem q hq c hw
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ c'))
      rw [indicator_of_mem hw, indicator_of_mem hs, hF]
      exact congrArg _ (Finset.sum_congr rfl fun l hl' => (indicator_of_mem (hl l hl') _).symm)
    · rw [indicator_of_notMem hw]
      exact zero_le
  have hm1 : ∀ c' l, Measurable ((B δ c' c l).indicator (windowWeight S (k c) l A ε)) :=
    fun c' l => (measurable_windowWeight S _ _ _ _).indicator (hBm δ c' c l)
  refine (setLIntegral_mono' hbadm hle).trans ((lintegral_mono_set
    (inter_subset_left.trans hsub)).trans ?_)
  have hm2 : ∀ c', Measurable fun q => (small δ c').indicator (1 : (Fin m → R3) → ℝ≥0∞) q +
      ∑ l ∈ ratioSet S (k c), (B δ c' c l).indicator (windowWeight S (k c) l A ε) q := fun c' =>
    (measurable_const.indicator (hsm δ c')).add (Finset.measurable_sum _ fun l _ => hm1 c' l)
  rw [lintegral_finsetSum _ fun c' _ => hm2 c']
  refine Finset.sum_le_sum fun c' _ => ?_
  rw [lintegral_add_left (show Measurable ((small δ c').indicator (1 : (Fin m → R3) → ℝ≥0∞)) from
      measurable_const.indicator (hsm δ c')),
    lintegral_finsetSum _ fun l _ => hm1 c' l]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun l _ => ?_)
  · rw [setLIntegral_indicator (hsm δ c'), inter_comm, Pi.one_def, setLIntegral_one]
  · rw [setLIntegral_indicator (hBm δ c' c l), inter_comm]
    refine setLIntegral_windowWeight_le S (k c) l hR hε (hBm δ c' c l) fun q r => ?_
    simp only [hB]
    split_ifs with h
    · simp only [mem_ofPred_eq, between_update S ((mem_ratioSet S).1 h).2]
    · simp only [hsmall, mem_ofPred_eq, scale_update S h]

/-- The differential of the cutoff vanishes at configurations not distinct inside the clusters. -/
theorem cutoffFlux_eq_zero {ε : ℝ} (hε : 0 < ε) {x : Fin m → R3} (hx : x ∉ separatedSet cl)
    (t : ℝ) : cutoffFlux hp hT cl β t ε x = 0 := by
  simp only [separatedSet, mem_ofPred_eq, not_forall] at hx
  obtain ⟨a, b, hab, hcl, heq⟩ := hx
  have h0 : fderiv ℝ (cutoff cl ε) x = 0 := by
    rw [(cutoff_eventuallyEq_zero hε (c := (a, b)) ((mem_clusterPairs cl).2 ⟨hab, hcl⟩)
      (by rw [pairVector_apply, not_not.1 heq, sub_self, norm_zero]; exact hε)).fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  rw [cutoffFlux, h0, fluxDensity, fluxForm_apply]
  simp

variable (hKb : Bornology.IsBounded K) (hKm : MeasurableSet K)
  (hdiam : ∀ w ∈ K, ∀ a b : Option (Fin m), cl a = cl b → ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
  (hbdd : IsTreeBounded cl T β I K)
include hKb hKm hdiam hbdd

/-- **The flux of the cutoff has bounded integral.** -/
theorem exists_lintegral_cutoff_flux_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε, 0 < ε → ∀ t ∈ I,
    ∫⁻ x in K, cutoffFlux hp hT cl β t ε x ≤ C := by
  classical
  have := Fintype.ofFinite (clusterTrees cl)
  choose C hC G hG h1 h2 using fun S : clusterTrees cl =>
    exists_sector_bounds hp hT S.2 hKb hKm hbdd
  refine ⟨∑ S, C S, ENNReal.sum_ne_top.2 fun S _ => hC S, fun ε hε t ht => ?_⟩
  have hsupp : ∫⁻ x in K, cutoffFlux hp hT cl β t ε x ≤
      ∫⁻ x in K ∩ separatedSet cl, cutoffFlux hp hT cl β t ε x := by
    rw [← lintegral_indicator hKm]
    refine (lintegral_mono fun x => ?_).trans (lintegral_indicator_le _ _)
    by_cases hx : x ∈ K
    · by_cases hs : x ∈ separatedSet cl
      · simp [hx, hs]
      · simp [hx, cutoffFlux_eq_zero hp hT hε hs t]
    · simp [hx]
  refine hsupp.trans ((setLIntegral_le_sum_trees hKm hdiam _).trans ?_)
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun S _ => h1 S ε hε t ht

/-- **The part at intermediate distances is small.** -/
theorem exists_lintegral_intermediate_le : ∃ G : ℝ → ℝ≥0∞, Tendsto G (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ ε, 0 < ε → ∀ t ∈ I,
      ∫⁻ x in K ∩ intermediateSet cl δ ε, cutoffFlux hp hT cl β t ε x ≤ G δ := by
  classical
  have := Fintype.ofFinite (clusterTrees cl)
  choose C hC G hG h1 h2 using fun S : clusterTrees cl =>
    exists_sector_bounds hp hT S.2 hKb hKm hbdd
  refine ⟨fun δ => ∑ S, G S δ, by simpa using tendsto_finsetSum Finset.univ fun S _ => hG S, ?_⟩
  filter_upwards [eventually_all.2 h2] with δ hδ
  intro ε hε t ht
  set f : (Fin m → R3) → ℝ≥0∞ :=
    (intermediateSet cl δ ε).indicator (cutoffFlux hp hT cl β t ε) with hf
  have hsupp : ∫⁻ x in K ∩ intermediateSet cl δ ε, cutoffFlux hp hT cl β t ε x ≤
      ∫⁻ x in K ∩ separatedSet cl, f x := by
    rw [← lintegral_indicator (hKm.inter (measurableSet_intermediateSet δ ε))]
    refine (lintegral_mono fun x => ?_).trans (lintegral_indicator_le _ _)
    by_cases hx : x ∈ K ∩ intermediateSet cl δ ε
    · by_cases hs : x ∈ separatedSet cl
      · simp [hf, hx.1, hx.2, hs]
      · simp [hx.1, hx.2, cutoffFlux_eq_zero hp hT hε hs t]
    · rw [indicator_of_notMem hx]
      exact zero_le
  refine hsupp.trans ((setLIntegral_le_sum_trees hKm hdiam _).trans ?_)
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun S _ => le_trans (le_of_eq ?_) (hδ S ε hε t ht)
  rw [inter_comm, ← setLIntegral_indicator
    ((contDiff_treePoints S.2.1).continuous.measurable (measurableSet_intermediateSet δ ε))]
  refine lintegral_congr fun q => ?_
  by_cases hq : treePoints S.1 q ∈ intermediateSet cl δ ε
  · simp [hf, hq]
  · simp [hf, hq]

end Manifold3.KKT

end
