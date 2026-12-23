import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Split
import Canon.Other.Proofs.Lemmas.Manifold.Torus.SelfMap
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Strip
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Region

/-!
# Curves in the cylinder over the torus

A curve on the torus of degree zero along the meridian lifts to the cylinder `S¹ × ℝ`, where it is
a level of a shear. So its degree along the longitude is a unit, a smooth curve runs beside it, and
its complement in the torus is connected, being the image of the gap between the curve and its
translate.

## Main results

* `Canon.eq_one_or_of_injective_cylinder`: the degree of an embedded circle of the cylinder.
* `Canon.exists_smooth_parallel`: the smooth curve beside it.
* `Canon.isConnected_compl_range_torusStripMap`: the connected complement.
-/

noncomputable section

open Set Function Topology Real Metric
open scoped unitInterval ContDiff

namespace Canon

/-- The strip coordinates along the longitude. -/
lemma torusStripMap_zero_one (x : Circle × ℝ) :
    torusStripMap 0 1 x = (x.1, Circle.exp (2 * π * x.2)) := by
  simp [torusStripMap]

lemma torusStripMap_zero_one_eq_iff {x y : Circle × ℝ} :
    torusStripMap 0 1 x = torusStripMap 0 1 y ↔ x.1 = y.1 ∧ ∃ k : ℤ, y.2 = x.2 + k := by
  simp only [torusStripMap_zero_one, Prod.ext_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩
  · exact (Circle.exp_eq_exp.2 ⟨k, by rw [hk]; ring⟩).symm

/-- A map of the circle that is a power times an exponential is homotopic to that power. -/
lemma homotopic_zpow_of_eq_exp_mul {f : C(Circle, Circle)} {θ : C(Circle, ℝ)} {n : ℤ}
    (h : ∀ z, f z = Circle.exp (θ z) * z ^ n) :
    f.Homotopic ⟨fun z => z ^ n, by fun_prop⟩ :=
  ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * θ p.2) * p.2 ^ n, by fun_prop⟩,
    fun z => by simp [h], fun z => by simp⟩⟩

/-- A homeomorphism of the circle has degree one or minus one. -/
lemma eq_one_or_of_homotopic_zpow (h : Circle ≃ₜ Circle) {n : ℤ}
    (hn : (h : C(Circle, Circle)).Homotopic ⟨fun z => z ^ n, by fun_prop⟩) : n = 1 ∨ n = -1 := by
  obtain ⟨θ, l, hl⟩ := exists_eq_exp_mul_zpow (h.symm : C(Circle, Circle))
  have hid := hn.comp (homotopic_zpow_of_eq_exp_mul hl)
  have h1 : (1 : ℤ) = l * n := Circle.eq_of_homotopic_zpow (fun z => by simp)
    (fun z => by simp [zpow_mul]) hid
  exact Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one_right _ h1.symm)

/-- An embedded circle of the cylinder of degree other than zero is a level of a shear. -/
theorem exists_level_shear (J : C(Circle, Circle × ℝ)) (hJ : Injective J) {θ : C(Circle, ℝ)}
    {n : ℤ} (hn : n ≠ 0) (hθ : ∀ z, (J z).1 = Circle.exp (θ z) * z ^ n) :
    ∃ lo hi m : ℝ, m ∈ Ioo lo hi ∧ ∃ g : Circle × ℝ ≃ₜ Circle × ℝ,
      IsBandShear lo hi g ∧ g '' (univ ×ˢ {m}) = range J := by
  obtain ⟨a, ha⟩ := (isCompact_range (by fun_prop : Continuous fun z => (J z).2)).bddBelow
  obtain ⟨b, hb⟩ := (isCompact_range (by fun_prop : Continuous fun z => (J z).2)).bddAbove
  have hmem : ∀ z, (J z).2 ∈ Ioo (a - 1) (b + 1) := fun z => by
    have := ha (mem_range_self z); have := hb (mem_range_self z); constructor <;> linarith
  have hnull : ¬ J.Nullhomotopic := fun h => by
    obtain ⟨y, hy⟩ := h.comp_right (ContinuousMap.fst : C(Circle × ℝ, Circle))
    have hf : (ContinuousMap.fst.comp J).Homotopic ⟨fun z => z ^ n, by fun_prop⟩ :=
      homotopic_zpow_of_eq_exp_mul hθ
    exact hn (Circle.eq_zero_of_nullhomotopic_zpow (fun _ => rfl) ⟨y, hf.symm.trans hy⟩)
  obtain ⟨m, hm, g, hg, hgJ⟩ := exists_isBandShear_image_level
    (by linarith [(hmem 1).1, (hmem 1).2] : a - 1 < b + 1) J hJ hmem hnull
  exact ⟨_, _, m, hm, g, hg, hgJ⟩

/-- An embedded circle of the cylinder has degree one, minus one or zero. -/
theorem eq_one_or_of_injective_cylinder (J : C(Circle, Circle × ℝ)) (hJ : Injective J)
    {θ : C(Circle, ℝ)} {n : ℤ} (hn : n ≠ 0) (hθ : ∀ z, (J z).1 = Circle.exp (θ z) * z ^ n) :
    n = 1 ∨ n = -1 := by
  obtain ⟨lo, hi, m, hm, g, hg, hgJ⟩ := exists_level_shear J hJ hn hθ
  have hlev : ∀ z, (g.symm (J z)).2 = m := fun z => by
    obtain ⟨x, ⟨-, hx⟩, he⟩ := hgJ.superset (mem_range_self z)
    rw [← he, g.symm_apply_apply]
    exact hx
  let q : Circle → Circle := fun z => (g.symm (J z)).1
  have hq : ∀ z, J z = g (q z, m) := fun z => by
    rw [← hlev z, Prod.mk.eta, g.apply_symm_apply]
  have hqb : Bijective q := by
    refine ⟨fun a b h => hJ (by rw [hq, hq, h]), fun v => ?_⟩
    obtain ⟨z, hz⟩ := hgJ.subset ⟨(v, m), ⟨trivial, rfl⟩, rfl⟩
    exact ⟨z, congrArg Prod.fst (g.injective ((hq z).symm.trans hz))⟩
  have hqc : Continuous q := by fun_prop
  let Q : Circle ≃ₜ Circle := hqc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hqb)
  refine eq_one_or_of_homotopic_zpow Q (.trans ?_ (homotopic_zpow_of_eq_exp_mul
    (f := ContinuousMap.fst.comp J) hθ))
  refine ⟨⟨⟨fun p => (g (q p.2, (1 - (p.1 : ℝ)) * lo + (p.1 : ℝ) * m)).1, by fun_prop⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · show (g (q z, _)).1 = q z
    simp [hg.apply_of_le (q z, lo) le_rfl]
  · show (g (q z, _)).1 = (J z).1
    simp [hq z]

/-- A thin band above an embedded circle of the torus is not folded by the torus. -/
theorem exists_injective_band {J : Circle → Circle × ℝ}
    (hπ : Injective fun z => torusStripMap 0 1 (J z)) {g : Circle × ℝ ≃ₜ Circle × ℝ} {m : ℝ}
    (hgJ : g '' (univ ×ˢ {m}) = range J) :
    ∃ η > (0 : ℝ), ∀ x y : Circle × ℝ, x.2 ∈ Icc m (m + η) → y.2 ∈ Icc m (m + η) →
      torusStripMap 0 1 (g x) = torusStripMap 0 1 (g y) → x = y := by
  set K : Set (Circle × ℝ) := univ ×ˢ Icc m (m + 1) with hK
  set Bad : Set ((Circle × ℝ) × (Circle × ℝ)) := (K ×ˢ K) ∩ ({p | (g p.1).1 = (g p.2).1} ∩
    (fun p => (g p.2).2 - (g p.1).2) ⁻¹' (((↑) : ℤ → ℝ) '' {k | k ≠ 0})) with hBad
  have hKc : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hBc : IsCompact Bad := (hKc.prod hKc).inter_right
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)).preimage
        (by fun_prop)))
  obtain ⟨η, hη, hη1, hB⟩ : ∃ η > (0 : ℝ), η ≤ 1 ∧
      ∀ p ∈ Bad, η < max (p.1.2 - m) (p.2.2 - m) := by
    rcases Bad.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, by simp [h]⟩
    obtain ⟨⟨x, y⟩, hxy, hmin⟩ := hBc.exists_isMinOn h
      (f := fun p => max (p.1.2 - m) (p.2.2 - m)) (by fun_prop : Continuous _).continuousOn
    have hpos : 0 < max (x.2 - m) (y.2 - m) := by
      by_contra! hle
      obtain ⟨⟨⟨-, hx⟩, -, hy⟩, he, k, hk0, hk⟩ := hxy
      simp only [] at hx hy hk
      have hxm : x.2 = m := le_antisymm (by linarith [(max_le_iff.1 hle).1]) hx.1
      have hym : y.2 = m := le_antisymm (by linarith [(max_le_iff.1 hle).2]) hy.1
      obtain ⟨a, ha⟩ := hgJ.subset (mem_image_of_mem g (⟨trivial, hxm⟩ : x ∈ univ ×ˢ {m}))
      obtain ⟨b, hb⟩ := hgJ.subset (mem_image_of_mem g (⟨trivial, hym⟩ : y ∈ univ ×ˢ {m}))
      obtain rfl : a = b := hπ (torusStripMap_zero_one_eq_iff.2
        ⟨by rw [ha, hb]; exact he, k, by rw [ha, hb, hk]; ring⟩)
      rw [← ha, ← hb, sub_self] at hk
      exact hk0 (by exact_mod_cast hk)
    refine ⟨min 1 (max (x.2 - m) (y.2 - m) / 2), lt_min one_pos (half_pos hpos), min_le_left _ _,
      fun p hp => ?_⟩
    have := hmin hp
    simp only [mem_ofPred_eq] at this
    linarith [min_le_right 1 (max (x.2 - m) (y.2 - m) / 2)]
  refine ⟨η, hη, fun x y hx hy he => ?_⟩
  obtain ⟨h1, k, hk⟩ := torusStripMap_zero_one_eq_iff.1 he
  rcases eq_or_ne k 0 with rfl | hk0
  · exact g.injective (Prod.ext h1 (by simpa using hk.symm))
  · have hp : (x, y) ∈ Bad := ⟨⟨⟨trivial, hx.1, by linarith [hx.2]⟩,
      trivial, hy.1, by linarith [hy.2]⟩, h1, k, hk0, by show (k : ℝ) = (g y).2 - (g x).2; rw [hk]; ring⟩
    exact absurd (hB _ hp) (not_lt.2 (max_le (by linarith [hx.2]) (by linarith [hy.2])))

/-- Beside an embedded circle of the torus of bidegree `(±1, 0)`, lifted to the cylinder, runs a
smooth one of bidegree `(1, 0)` that misses it. -/
theorem exists_smooth_parallel (J : C(Circle, Circle × ℝ))
    (hπ : Injective fun z => torusStripMap 0 1 (J z)) {θ : C(Circle, ℝ)} {n : ℤ} (hn : n ≠ 0)
    (hθ : ∀ z, (J z).1 = Circle.exp (θ z) * z ^ n) :
    ∃ (J' : C(Circle, Circle × ℝ)) (θ' : C(Circle, ℝ)) (L : ℝ → ℝ × ℝ),
      (Injective fun z => torusStripMap 0 1 (J' z)) ∧
      (∀ z w, torusStripMap 0 1 (J' z) ≠ torusStripMap 0 1 (J w)) ∧
      (∀ z, (J' z).1 = Circle.exp (θ' z) * z) ∧ ContDiff ℝ ∞ L ∧ (∀ t, deriv L t ≠ 0) ∧
      ∀ t, J' (Circle.exp (2 * π * t)) = (Circle.exp (2 * π * (L t).1), (L t).2) := by
  obtain ⟨lo, hi, m, hm, g, hg, hgJ⟩ :=
    exists_level_shear J (fun a b h => hπ (congrArg (torusStripMap 0 1) h)) hn hθ
  obtain ⟨η, hη, hηinj⟩ := exists_injective_band hπ hgJ
  -- the band in polar coordinates
  let Pi : ℂ → Circle × ℝ := fun z => (circleDir z, Real.log ‖z‖)
  have hPi : ∀ x, Pi (expPolarPoint x) = x := fun x =>
    Prod.ext (circleDir_expPolarPoint x) (by simp [Pi, norm_expPolarPoint])
  set V : Set ℂ := expPolarPoint '' (univ ×ˢ Ioo m (m + η)) with hV
  have hV0 : ∀ z ∈ V, z ≠ 0 := by
    rintro _ ⟨x, -, rfl⟩ h
    exact (Real.exp_pos x.2).ne' (by rw [← norm_expPolarPoint, h, norm_zero])
  have hPic : ContinuousOn Pi {z | z ≠ 0} :=
    continuousOn_circleDir.prodMk (continuous_norm.continuousOn.log fun z hz =>
      norm_ne_zero_iff.2 hz)
  have hGc : ContinuousOn (fun z => expPolarPoint (g (Pi z))) V :=
    (isOpenEmbedding_expPolarPoint.continuous.comp g.continuous).comp_continuousOn
      (hPic.mono hV0)
  have hGi : InjOn (fun z => expPolarPoint (g (Pi z))) V := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    simp only [hPi] at h
    rw [g.injective (isOpenEmbedding_expPolarPoint.injective h)]
  set μ : ℝ := m + η / 2 with hμdef
  have hμ : μ ∈ Ioo m (m + η) := by constructor <;> linarith
  set C : Set ℂ := expPolarPoint '' (univ ×ˢ {μ}) with hC
  obtain ⟨g', ⟨S, hS, hSV, hSe⟩, hg'c, hg'i, him, O, hO, hOV, hCO, hreg⟩ :=
    exists_regular_near_union (K := ∅)
      (isOpenEmbedding_expPolarPoint.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)) hGc hGi
      isOpen_empty (empty_subset _) (fun _ h => h.elim) (by simp) (empty_subset _)
      ((isCompact_univ.prod isCompact_singleton).image isOpenEmbedding_expPolarPoint.continuous)
      (image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hμ)))
  simp only [empty_union] at hCO
  have himV : ∀ z ∈ V, ∃ x ∈ (univ : Set Circle) ×ˢ Ioo m (m + η),
      g' z = expPolarPoint (g x) := fun z hz => by
    obtain ⟨w, ⟨x, hx, rfl⟩, hw⟩ := him.subset (mem_image_of_mem g' hz)
    exact ⟨x, hx, hw.symm.trans (by simp only [hPi])⟩
  have hne : ∀ z ∈ V, g' z ≠ 0 := fun z hz h => by
    obtain ⟨x, -, hx⟩ := himV z hz
    exact (Real.exp_pos (g x).2).ne' (by rw [← norm_expPolarPoint, ← hx, h, norm_zero])
  have hPig : ContinuousOn (fun z => Pi (g' z)) V := hPic.comp hg'c hne
  have hmemV : ∀ z : Circle, ∀ s ∈ Ioo m (m + η), expPolarPoint (z, s) ∈ V := fun z s hs =>
    mem_image_of_mem _ ⟨trivial, hs⟩
  let J' : C(Circle, Circle × ℝ) := ⟨fun z => Pi (g' (expPolarPoint (z, μ))),
    hPig.comp_continuous (isOpenEmbedding_expPolarPoint.continuous.comp (by fun_prop))
      fun z => hmemV z μ hμ⟩
  have hJ' : ∀ z, ∃ x ∈ (univ : Set Circle) ×ˢ Ioo m (m + η),
      g' (expPolarPoint (z, μ)) = expPolarPoint (g x) ∧ J' z = g x := fun z => by
    obtain ⟨x, hx, he⟩ := himV _ (hmemV z μ hμ)
    exact ⟨x, hx, he, by show Pi _ = g x; rw [he, hPi]⟩
  have hinj : Injective fun z => torusStripMap 0 1 (J' z) := fun a b h => by
    obtain ⟨x, hx, hxe, hxJ⟩ := hJ' a
    obtain ⟨y, hy, hye, hyJ⟩ := hJ' b
    simp only [hxJ, hyJ] at h
    obtain rfl := hηinj x y (Ioo_subset_Icc_self hx.2) (Ioo_subset_Icc_self hy.2) h
    exact congrArg Prod.fst (isOpenEmbedding_expPolarPoint.injective
      (hg'i (hmemV a μ hμ) (hmemV b μ hμ) (hxe.trans hye.symm)))
  have hdisj : ∀ z w, torusStripMap 0 1 (J' z) ≠ torusStripMap 0 1 (J w) := fun z w h => by
    obtain ⟨x, hx, -, hxJ⟩ := hJ' z
    obtain ⟨y, ⟨-, hy⟩, hyJ⟩ := hgJ.superset (mem_range_self w)
    rw [hxJ, ← hyJ] at h
    rw [mem_singleton_iff] at hy
    have := hηinj x y (Ioo_subset_Icc_self hx.2) (by rw [hy]; exact ⟨le_rfl, by linarith⟩) h
    exact (hx.2.1).ne' (this ▸ hy)
  -- its degree: near the lower edge of the band nothing was changed
  obtain ⟨b, hb, hbS⟩ : ∃ b ∈ Ioo m (m + η), ∀ z : Circle, expPolarPoint (z, b) ∉ S := by
    set T : Set ℝ := insert μ ((fun z => Real.log ‖z‖) '' S) with hT
    have hTc : IsCompact T := (hS.image_of_continuousOn (continuous_norm.continuousOn.log
      fun z hz => norm_ne_zero_iff.2 (hV0 z (hSV hz)))).insert μ
    obtain ⟨a, ha, hmin⟩ := hTc.exists_isLeast ⟨μ, mem_insert _ _⟩
    have ham : a ∈ Ioo m (m + η) := by
      rcases ha with rfl | ⟨z, hz, rfl⟩
      · exact hμ
      · obtain ⟨x, hx, rfl⟩ := hSV hz
        simpa [norm_expPolarPoint] using hx.2
    refine ⟨(m + a) / 2, ⟨by linarith [ham.1], by linarith [ham.1, ham.2]⟩, fun z hz => ?_⟩
    have := hmin (mem_insert_of_mem μ (mem_image_of_mem (fun z => Real.log ‖z‖) hz))
    simp only [norm_expPolarPoint, Real.log_exp] at this
    linarith [ham.1]
  have hdeg : (ContinuousMap.fst.comp J').Homotopic (ContinuousMap.id Circle) := by
    have hseg : ∀ p : I × Circle, (1 - (p.1 : ℝ)) * μ + p.1 * b ∈ Ioo m (m + η) := fun p => by
      have := (convex_Ioo m (m + η)) hμ hb (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
      simpa using this
    refine ContinuousMap.Homotopic.trans (g := ⟨fun z => (g (z, b)).1, by fun_prop⟩) ?_ ?_
    · refine ⟨⟨⟨fun p => (Pi (g' (expPolarPoint (p.2, (1 - (p.1 : ℝ)) * μ + p.1 * b)))).1,
        continuous_fst.comp (hPig.comp_continuous (isOpenEmbedding_expPolarPoint.continuous.comp
          (by fun_prop)) fun p => hmemV _ _ (hseg p))⟩, fun z => ?_, fun z => ?_⟩⟩
      · simp [J']
      · simp [hSe _ (hbS z), hPi]
    · exact ⟨⟨⟨fun p => (g (p.2, (1 - (p.1 : ℝ)) * b + p.1 * lo)).1, by fun_prop⟩,
        fun z => by simp, fun z => by simp [hg.apply_of_le (z, lo) le_rfl]⟩⟩
  obtain ⟨θ', k, hk⟩ := exists_eq_exp_mul_zpow (ContinuousMap.fst.comp J')
  obtain rfl : k = 1 := Circle.eq_of_homotopic_zpow (fun z => rfl) (fun z => by simp)
    ((homotopic_zpow_of_eq_exp_mul hk).symm.trans hdeg)
  -- a logarithm of the smooth curve
  let c : ℝ → ℂ := fun t => (Real.exp μ : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)
  have hc : ∀ t, expPolarPoint (Circle.exp (2 * π * t), μ) = c t := fun t => by
    simp [c, expPolarPoint, Circle.coe_exp, Complex.real_smul]
  have hcd : ∀ t, HasDerivAt c (c t * ((2 * π : ℝ) * Complex.I)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I)
        ((2 * π : ℝ) * Complex.I) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
    simpa [c, mul_assoc] using (h1.cexp).const_mul (Real.exp μ : ℂ)
  have hcC : ∀ t, c t ∈ C := fun t => ⟨(Circle.exp (2 * π * t), μ), ⟨trivial, rfl⟩, hc t⟩
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)
  have hcn : ∀ t, c t * ((2 * π : ℝ) * Complex.I) ≠ 0 := fun t => by simp [c, Real.pi_ne_zero]
  let w : ℝ → ℂ := fun t => g' (c t)
  have hwd : ∀ t, ContDiffAt ℝ ∞ w t ∧ deriv w t ≠ 0 := fun t => by
    have hr := hreg _ (hCO (hcC t))
    refine ⟨hr.contDiffAt.comp t hcs.contDiffAt, ?_⟩
    show deriv (g' ∘ c) t ≠ 0
    rw [(hr.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hcd t)).deriv]
    exact fun h => hcn t (hr.bijective.1 (h.trans (map_zero _).symm))
  have hwV : ∀ t, c t ∈ V := fun t => hc t ▸ hmemV _ μ hμ
  have hw0 : ∀ t, w t ≠ 0 := fun t => hne _ (hwV t)
  have hwc : Continuous w :=
    continuous_iff_continuousAt.2 fun t => (hwd t).1.continuousAt
  obtain ⟨a₀, ha₀⟩ : ∃ a, Complex.exp a = w 0 := ⟨_, Complex.exp_log (hw0 0)⟩
  obtain ⟨ℓ, ⟨-, hℓ⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun t => (⟨w t, hw0 t⟩ : {z : ℂ // z ≠ 0}), hwc.subtype_mk _⟩ 0 a₀ (Subtype.ext ha₀)
  have hℓ' : ∀ t, Complex.exp (ℓ t) = w t := fun t => congrArg Subtype.val (congrFun hℓ t)
  have hℓd : ∀ t, ContDiffAt ℝ ∞ ℓ t ∧ deriv ℓ t ≠ 0 := fun t => by
    have hexp : IsRegularAt Complex.exp (ℓ t) :=
      IsRegularAt.of_complex Complex.contDiff_exp.contDiffAt (by simp [Complex.exp_ne_zero])
    obtain ⟨ψ, hψ, -, hl, -⟩ := hexp.exists_inverse
    have he : ℓ =ᶠ[𝓝 t] ψ ∘ w := by
      filter_upwards [(ℓ.continuous.tendsto t).eventually hl] with s hs
      rw [comp_apply, ← hℓ' s, hs]
    rw [hℓ' t] at hψ
    refine ⟨(hψ.contDiffAt.comp t (hwd t).1).congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq, (hψ.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hwd t).1.differentiableAt (by simp)).hasDerivAt).deriv]
    exact fun h => (hwd t).2 (hψ.bijective.1 (h.trans (map_zero _).symm))
  let P : ℂ →L[ℝ] ℝ × ℝ := ((2 * π)⁻¹ • Complex.imCLM).prod Complex.reCLM
  refine ⟨J', θ', fun t => P (ℓ t), hinj, hdisj, fun z => by simpa using hk z,
    P.contDiff.comp (contDiff_iff_contDiffAt.2 fun t => (hℓd t).1), fun t => ?_, fun t => ?_⟩
  · show deriv (P ∘ ℓ) t ≠ 0
    rw [(P.hasFDerivAt.comp_hasDerivAt t
      ((hℓd t).1.differentiableAt (by simp)).hasDerivAt).deriv]
    intro h
    refine (hℓd t).2 (Complex.ext ?_ ?_)
    · simpa [P] using congrArg Prod.snd h
    · simpa [P, Real.pi_ne_zero] using congrArg Prod.fst h
  · show Pi (g' (expPolarPoint (Circle.exp (2 * π * t), μ))) = _
    rw [hc, show g' (c t) = w t from rfl, ← hℓ' t]
    have : Complex.exp (ℓ t) = expPolarPoint (Circle.exp (ℓ t).im, (ℓ t).re) := by
      conv_lhs => rw [← Complex.re_add_im (ℓ t), Complex.exp_add]
      simp [expPolarPoint, Circle.coe_exp, Complex.real_smul]
    rw [this, hPi]
    simp [P]
    congr 1
    field_simp

/-- The complement of an embedded circle of the torus of bidegree `(±1, 0)` is connected. -/
theorem isConnected_compl_range_torusStripMap (J : C(Circle, Circle × ℝ))
    (hπ : Injective fun z => torusStripMap 0 1 (J z)) {θ : C(Circle, ℝ)} {n : ℤ} (hn : n ≠ 0)
    (hθ : ∀ z, (J z).1 = Circle.exp (θ z) * z ^ n) :
    IsConnected (range fun z => torusStripMap 0 1 (J z))ᶜ := by
  have hJ : Injective J := fun a b h => hπ (congrArg (torusStripMap 0 1) h)
  obtain ⟨lo, hi, m, hm, g, hg, hgJ⟩ := exists_level_shear J hJ hn hθ
  let sh : ℝ → Circle × ℝ ≃ₜ Circle × ℝ := fun c =>
    (Homeomorph.refl Circle).prodCongr (Homeomorph.addRight c)
  have hsh : ∀ c x, sh c x = (x.1, x.2 + c) := fun c x => rfl
  set A : Set (Circle × ℝ) := g '' (univ ×ˢ Ioi m) with hA
  set B : Set (Circle × ℝ) := g '' (univ ×ˢ Iio m) with hB
  have hABR : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ range J := fun x => by
    rcases lt_trichotomy (g.symm x).2 m with h | h | h
    · exact .inr (.inl ⟨_, ⟨trivial, h⟩, g.apply_symm_apply x⟩)
    · exact .inr (.inr (hgJ ▸ ⟨_, ⟨trivial, h⟩, g.apply_symm_apply x⟩))
    · exact .inl ⟨_, ⟨trivial, h⟩, g.apply_symm_apply x⟩
  -- the translate of the circle is above it
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f := fun z => (J z).2) (by fun_prop : Continuous _).continuousOn
  have hR : range (fun z => sh 1 (J z)) ⊆ A := by
    have hp : IsPreconnected (range fun z => sh 1 (J z)) := isPreconnected_range (by fun_prop)
    have hsub : range (fun z => sh 1 (J z)) ⊆ A ∪ B := by
      rintro _ ⟨z, rfl⟩
      rcases hABR (sh 1 (J z)) with h | h | ⟨w, hw⟩
      · exact .inl h
      · exact .inr h
      · obtain rfl : w = z := (hπ (torusStripMap_zero_one_eq_iff.2
          ⟨(congrArg Prod.fst hw).symm, 1, by rw [hw, hsh]; simp⟩)).symm
        have := congrArg Prod.snd hw
        simp [hsh] at this
    refine hp.subset_left_of_subset_union (g.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      (g.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) ?_ hsub ⟨_, ⟨z₀, rfl⟩, ?_⟩
    · exact (disjoint_image_iff g.injective).2 (disjoint_left.2 fun x hx hx' =>
        (lt_trans (show m < x.2 from hx.2) (show x.2 < m from hx'.2)).false)
    · -- the ray above the highest point
      set p := sh 1 (J z₀) with hp0
      have hray : IsPreconnected ({p.1} ×ˢ Ici p.2 : Set (Circle × ℝ)) :=
        isPreconnected_singleton.prod isPreconnected_Ici
      refine hray.subset_left_of_subset_union (g.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
        (g.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) ((disjoint_image_iff g.injective).2
          (disjoint_left.2 fun x hx hx' => (lt_trans (show m < x.2 from hx.2)
            (show x.2 < m from hx'.2)).false)) ?_
        ⟨(p.1, max p.2 hi), (show _ ∈ ({p.1} ×ˢ Ici p.2 : Set (Circle × ℝ)) from
          ⟨rfl, le_max_left p.2 hi⟩), ?_⟩
        (show p ∈ ({p.1} ×ˢ Ici p.2 : Set (Circle × ℝ)) from ⟨rfl, le_refl p.2⟩)
      · rintro x ⟨-, hx⟩
        rcases hABR x with h | h | ⟨w, rfl⟩
        · exact .inl h
        · exact .inr h
        · have h1 : (J w).2 ≤ (J z₀).2 := hz₀ (mem_univ w)
          have h2 : (J z₀).2 + 1 ≤ (J w).2 := hx
          linarith
      · obtain ⟨Q, hQ⟩ := hg.exists_top
        refine ⟨(Q.symm p.1, max p.2 hi), ⟨trivial, lt_of_lt_of_le hm.2 (le_max_right _ _)⟩, ?_⟩
        rw [hQ _ (le_max_right _ _)]
        simp
  -- straighten both
  let J₂ : C(Circle, Circle × ℝ) := ⟨fun z => g.symm (sh 1 (J z)), by fun_prop⟩
  obtain ⟨b₂, hb₂⟩ := (isCompact_range (by fun_prop : Continuous fun z => (J₂ z).2)).bddAbove
  have hJ₂m : ∀ z, (J₂ z).2 ∈ Ioo m (max b₂ hi + 1) := fun z => by
    refine ⟨?_, by linarith [hb₂ (mem_range_self z), le_max_left b₂ hi]⟩
    obtain ⟨x, hx, he⟩ := hR (mem_range_self z)
    show m < (g.symm (sh 1 (J z))).2
    rw [← he, g.symm_apply_apply]
    exact hx.2
  have hJ₂n : ¬ J₂.Nullhomotopic := fun h => by
    have := (h.comp_right (g : C(Circle × ℝ, Circle × ℝ))).comp_right
      (ContinuousMap.fst : C(Circle × ℝ, Circle))
    have hJ1 : (ContinuousMap.fst.comp J).Nullhomotopic := by
      convert this using 1
      ext z
      simp [J₂, hsh]
    obtain ⟨y, hy⟩ := hJ1
    have hf : (ContinuousMap.fst.comp J).Homotopic ⟨fun z => z ^ n, by fun_prop⟩ :=
      homotopic_zpow_of_eq_exp_mul hθ
    exact hn (Circle.eq_zero_of_nullhomotopic_zpow (fun _ => rfl) ⟨y, hf.symm.trans hy⟩)
  obtain ⟨m₂, hm₂, g₂, hg₂, hg₂J⟩ := exists_isBandShear_image_level
    (by linarith [(hJ₂m 1).1, (hJ₂m 1).2] : m < max b₂ hi + 1) J₂
    (fun a b h => hJ ((sh 1).injective (g.symm.injective h))) hJ₂m hJ₂n
  set G := g₂.trans g with hG
  have hGlow : ∀ x : Circle × ℝ, x.2 ≤ m → G x = g x := fun x hx => by
    rw [hG, Homeomorph.trans_apply, hg₂.apply_of_le x hx]
  have hGlev : G '' (univ ×ˢ {m₂}) = range fun z => sh 1 (J z) := by
    rw [hG, show ⇑(g₂.trans g) = g ∘ g₂ from rfl, image_comp, hg₂J, ← range_comp]
    exact congrArg range (funext fun z => g.apply_symm_apply _)
  have hGA : G '' (univ ×ˢ Ioi m₂) ⊆ A := by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨g₂ x, ⟨trivial, hg₂.lo_lt_snd_iff.2 (hm₂.1.trans hx)⟩, rfl⟩
  have hdis : Disjoint (G '' (univ ×ˢ Iio m₂)) (G '' (univ ×ˢ Ioi m₂)) :=
    (disjoint_image_iff G.injective).2 (disjoint_left.2 fun x hx hx' =>
      (lt_trans (show x.2 < m₂ from hx.2) (show m₂ < x.2 from hx'.2)).false)
  have hcover : ∀ x, x ∉ (range fun z => sh 1 (J z)) →
      x ∈ G '' (univ ×ˢ Iio m₂) ∪ G '' (univ ×ˢ Ioi m₂) := fun x hx => by
    rcases lt_trichotomy (G.symm x).2 m₂ with h | h | h
    · exact .inl ⟨_, ⟨trivial, h⟩, G.apply_symm_apply x⟩
    · exact (hx (hGlev ▸ ⟨_, ⟨trivial, h⟩, G.apply_symm_apply x⟩)).elim
    · exact .inr ⟨_, ⟨trivial, h⟩, G.apply_symm_apply x⟩
  have hnotR : ∀ x ∈ A ∪ B, sh 1 x ∉ range fun z => sh 1 (J z) := by
    rintro x hx ⟨z, hz⟩
    obtain rfl : J z = x := (sh 1).injective hz
    obtain ⟨y, ⟨-, hy⟩, hyz⟩ := hgJ.superset (mem_range_self z)
    rcases hx with ⟨x, ⟨-, hx⟩, he⟩ | ⟨x, ⟨-, hx⟩, he⟩ <;>
      obtain rfl := g.injective (he.trans hyz.symm) <;>
      first | exact hx.ne' hy | exact hx.ne hy
  obtain ⟨Q, hQ⟩ := hg.exists_top
  obtain ⟨Q₂, hQ₂⟩ := hg₂.exists_top
  have hBsh : sh 1 '' B ⊆ G '' (univ ×ˢ Iio m₂) := by
    refine (((isConnected_univ.prod isConnected_Iio).image g g.continuous.continuousOn).image _
      (sh 1).continuous.continuousOn).isPreconnected.subset_left_of_subset_union
      (G.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) (G.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      hdis (image_subset_iff.2 fun x hx => hcover _ (hnotR x (.inr hx)))
      ⟨(1, min lo m), ⟨(1, min lo m - 1), ⟨(1, min lo m - 1), ⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show min lo m - 1 < m
      linarith [min_le_right lo m]
    · exact hg.apply_of_le _ (by show min lo m - 1 ≤ lo; linarith [min_le_left lo m])
    · simp [hsh]
    · refine ⟨(1, min lo m), ⟨trivial, (min_le_right lo m).trans_lt hm₂.1⟩, ?_⟩
      rw [hGlow _ (min_le_right lo m), hg.apply_of_le _ (min_le_left lo m)]
  have hAsh : sh 1 '' A ⊆ G '' (univ ×ˢ Ioi m₂) := by
    set s := max b₂ hi + 2 with hs
    have hs2 : max b₂ hi + 1 ≤ s := by linarith
    have hshi : hi + 1 ≤ s := by linarith [le_max_right b₂ hi]
    refine (((isConnected_univ.prod isConnected_Ioi).image g g.continuous.continuousOn).image _
      (sh 1).continuous.continuousOn).isPreconnected.subset_right_of_subset_union
      (G.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) (G.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      hdis (image_subset_iff.2 fun x hx => hcover _ (hnotR x (.inl hx)))
      ⟨(1, s), ⟨(1, s - 1), ⟨(Q.symm 1, s - 1), ⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · show m < s - 1
      linarith [hm.2]
    · rw [hQ _ (by show hi ≤ s - 1; linarith)]
      simp
    · simp [hsh]
    · refine ⟨(Q₂.symm (Q.symm 1), s), ⟨trivial, by show m₂ < s; linarith [hm₂.2]⟩, ?_⟩
      rw [hG, Homeomorph.trans_apply, hQ₂ _ hs2, hQ _ (by show hi ≤ s; linarith)]
      simp
  have hA1 : ∀ (j : ℕ), ∀ x ∈ A, sh (j : ℝ) x ∈ A := fun j => by
    induction j with
    | zero => exact fun x hx => by simpa [hsh] using hx
    | succ j ih =>
      intro x hx
      convert hGA (hAsh (mem_image_of_mem (sh 1) (ih x hx))) using 1
      simp [hsh]
      ring
  have hRB : ∀ z, sh (-1) (J z) ∈ B := fun z => by
    obtain ⟨y, ⟨-, hy⟩, hyz⟩ := hgJ.superset (mem_range_self z)
    rw [mem_singleton_iff] at hy
    have hmem : J z ∈ G '' (univ ×ˢ Iio m₂) :=
      ⟨y, ⟨trivial, hy ▸ hm₂.1⟩, (hGlow y hy.le).trans hyz⟩
    have hne : J z ∉ range fun z => sh 1 (J z) := by
      rw [← hGlev]
      rintro ⟨x, ⟨-, hx⟩, hxe⟩
      obtain rfl := G.injective (hxe.trans ((hGlow y hy.le).trans hyz).symm)
      exact hm₂.1.ne' (hx.symm.trans hy)
    rcases hABR (sh (-1) (J z)) with h | h | ⟨w, hw⟩
    · refine absurd (hAsh (mem_image_of_mem (sh 1) h)) (disjoint_left.1 hdis ?_)
      convert hmem using 1
      simp [hsh]
    · exact h
    · exact (hne ⟨w, by simp [hw, hsh]⟩).elim
  have hB1 : ∀ (j : ℕ), ∀ x ∈ B, sh (-(j : ℝ)) x ∈ B := fun j => by
    induction j with
    | zero => exact fun x hx => by simpa [hsh] using hx
    | succ j ih =>
      intro x hx
      have hx' := ih x hx
      rcases hABR (sh (-((j + 1 : ℕ) : ℝ)) x) with h | h | ⟨w, hw⟩
      · have h' : sh (-(j : ℝ)) x ∈ A := by
          convert hA1 1 _ h using 1
          simp [hsh]; ring
        obtain ⟨a, ⟨-, ha⟩, hae⟩ := h'
        obtain ⟨b, ⟨-, hb⟩, hbe⟩ := hx'
        obtain rfl := g.injective (hae.trans hbe.symm)
        exact absurd (lt_trans (show m < a.2 from ha) hb) (lt_irrefl m)
      · exact h
      · have h' : sh (-(j : ℝ)) x ∈ A := by
          convert hR (mem_range_self w) using 1
          simp [hw, hsh]; ring
        obtain ⟨a, ⟨-, ha⟩, hae⟩ := h'
        obtain ⟨b, ⟨-, hb⟩, hbe⟩ := hx'
        obtain rfl := g.injective (hae.trans hbe.symm)
        exact absurd (lt_trans (show m < a.2 from ha) hb) (lt_irrefl m)
  -- the complement is the image of the gap
  have key : (range fun z => torusStripMap 0 1 (J z))ᶜ =
      torusStripMap 0 1 '' (G '' (univ ×ˢ Ioo m m₂)) := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · obtain ⟨x, -, hx⟩ := exists_torusStripMap_eq isCoprime_one_right one_pos y
      have hsame : ∀ c : ℤ, torusStripMap 0 1 (sh (c : ℝ) x) = y := fun c => by
        rw [← hx]
        exact (torusStripMap_zero_one_eq_iff.2
          (⟨rfl, c, rfl⟩ : x.1 = (sh (c : ℝ) x).1 ∧ ∃ k : ℤ, (sh (c : ℝ) x).2 = x.2 + k)).symm
      have hnR : ∀ c : ℤ, sh (c : ℝ) x ∉ range J := fun c ⟨z, hz⟩ =>
        hy ⟨z, by simp only [hz, hsame]⟩
      obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, sh (k : ℝ) x ∈ B ∧ sh ((k + 1 : ℤ) : ℝ) x ∉ B := by
        obtain ⟨c₁, hc₁⟩ := exists_int_lt (lo - x.2 - |m - lo| - 1)
        obtain ⟨c₂, hc₂⟩ := exists_int_gt (hi - x.2 + |m - hi| + 1)
        have hlow : sh (c₁ : ℝ) x ∈ B := by
          refine ⟨sh (c₁ : ℝ) x, ⟨trivial, ?_⟩, hg.apply_of_le _ ?_⟩
          · show x.2 + c₁ < m
            linarith [neg_abs_le (m - lo)]
          · show x.2 + c₁ ≤ lo
            linarith [abs_nonneg (m - lo)]
        have hhigh : ∀ c : ℤ, c₂ ≤ c → sh (c : ℝ) x ∉ B := fun c hc ⟨b, ⟨_, hb⟩, hbe⟩ => by
          have hc' : (c₂ : ℝ) ≤ c := by exact_mod_cast hc
          have h2 : hi ≤ (sh (c : ℝ) x).2 := by
            show hi ≤ x.2 + c
            linarith [abs_nonneg (m - hi)]
          have hb' : b = (Q.symm (sh (c : ℝ) x).1, (sh (c : ℝ) x).2) := g.injective (by
            rw [hbe, hQ (Q.symm (sh (c : ℝ) x).1, (sh (c : ℝ) x).2) h2]; simp)
          rw [hb'] at hb
          simp only [mem_Iio] at hb
          linarith [hm.2]
        obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun c => sh (c : ℝ) x ∈ B)
          ⟨c₂, fun c hc => le_of_not_ge fun h => hhigh c h hc⟩ ⟨c₁, hlow⟩
        exact ⟨k, hk, fun h => by linarith [hmax _ h]⟩
      set p := sh ((k + 1 : ℤ) : ℝ) x with hp
      have hpA : p ∈ A := ((hABR p).resolve_right fun h => h.elim hk' (hnR _))
      have hpB : p ∈ G '' (univ ×ˢ Iio m₂) := by
        convert hBsh (mem_image_of_mem (sh 1) hk) using 1
        simp [hp, hsh]; ring
      obtain ⟨a, ⟨-, ha⟩, hae⟩ := hpB
      refine ⟨p, ⟨a, ⟨trivial, ?_, ha⟩, hae⟩, hsame _⟩
      by_contra hle
      obtain ⟨b, ⟨-, hb⟩, hbe⟩ := hpA
      obtain rfl := g.injective ((hGlow a (not_lt.1 hle)).symm.trans (hae.trans hbe.symm))
      exact hle hb
    · rintro _ ⟨_, ⟨a, ⟨-, ha⟩, rfl⟩, rfl⟩ ⟨z, hz⟩
      obtain ⟨-, k, hk⟩ := torusStripMap_zero_one_eq_iff.1 hz
      have hGa : G a = sh (k : ℝ) (J z) :=
        Prod.ext (torusStripMap_zero_one_eq_iff.1 hz).1.symm (by rw [hsh]; exact hk)
      obtain ⟨y, ⟨-, hy⟩, hyz⟩ := hgJ.superset (mem_range_self z)
      rw [mem_singleton_iff] at hy
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
        have hb : G a ∈ B := by
          rw [hGa]
          convert hB1 j _ (hRB z) using 1
          simp [hsh]; ring
        obtain ⟨b, ⟨-, hb⟩, hbe⟩ := hb
        have : a = b := G.injective (by rw [hGlow b (le_of_lt hb), hbe])
        exact absurd (this ▸ hb : a.2 < m) (not_lt.2 ha.1.le)
      · have : a = y := G.injective (by rw [hGlow y hy.le, hyz, hGa]; simp [hsh])
        exact ha.1.ne' (this ▸ hy)
      rcases eq_or_ne k 1 with rfl | hk1
      · obtain ⟨b, ⟨-, hb⟩, hbe⟩ := hGlev.superset (mem_range_self z)
        have : a = b := G.injective (by rw [hbe, hGa]; simp [hsh])
        exact ha.2.ne (this ▸ hb)
      · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
        have hb : G a ∈ G '' (univ ×ˢ Ioi m₂) := by
          rw [hGa]
          convert hAsh (mem_image_of_mem (sh 1) (hA1 j _ (hR (mem_range_self z)))) using 1
          simp [hsh]; ring
        obtain ⟨b, ⟨-, hb⟩, hbe⟩ := hb
        obtain rfl := G.injective hbe
        exact absurd hb (not_lt.2 ha.2.le)
  rw [key]
  exact (((isConnected_univ.prod (isConnected_Ioo hm₂.1)).image G
    G.continuous.continuousOn).image _ continuous_torusStripMap.continuousOn)

end Canon
