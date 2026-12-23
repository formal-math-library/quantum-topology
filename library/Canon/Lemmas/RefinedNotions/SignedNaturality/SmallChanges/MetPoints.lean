/-
The area of points of a surface that a map into a symmetric product meets without a signed count.
-/
import Canon.Lemmas.FloerAnalysis.EN.PreimageCount

/-!
# Points met without a signed count

A map `u` of an open set of the plane into `Sym^d(S)` meets the divisor of each point of an open set
`O` of the surface, but the signed numbers of the intersections are not positive.  So almost every
point of `O` is met with a negative sign, and the negative parts of the area density of `u` are at
least the area of `O`.

## Main results

* `RefinedNotions.SignedNaturality.lintegral_chartArea_le`: the area of the points met without a signed
  count.
-/

open MeasureTheory Set Function Filter SymmetricProductSpace FloerAnalysis
open scoped ENNReal NNReal Topology Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}

/-- **Points met without a signed count.**  When the signed numbers of the points of `Ω` whose tuple
contains a point of `O` are not positive, but each point of `O` is met, the area of `O` is at most
the integral of a bound `h` of the negative parts of the area density. -/
theorem lintegral_chartArea_le (hg : IsInvariantI g) {c : S} {O : Set S} (hO : IsOpen O)
    (hOc : O ⊆ (chartAt ℂ c).source) {Ω : Set ℂ} {u : ℂ → SymmetricProductSpace S d}
    (hΩ : IsOpen Ω) (hZ : {z ∈ Ω | ¬ (points (u z)).Nodup}.Countable)
    (hlift : ∀ z ∈ Ω, (points (u z)).Nodup → ∃ W P, z ∈ W ∧ IsLocalLift u W P)
    {N : Set S} (hN : IsChartNull N) (hcompact : ∀ q ∉ N, IsCompact {z ∈ Ω | q ∈ points (u z)})
    (hcount : ∀ q ∈ O \ N, ∀ (F : Finset ℂ) (ε : ℂ → ℤ),
      (∀ z, z ∈ Ω ∧ q ∈ points (u z) ↔ z ∈ F) →
      (∀ z ∈ F, (ε z = 1 ∨ ε z = -1) ∧ ∃ W P k, z ∈ W ∧ IsLocalLift u W P ∧ P z k = q ∧
        0 < (ε z : ℝ) * (derivAt (fun z => P z k) z).det) → ∑ z ∈ F, ε z ≤ 0)
    (hmeet : ∀ q ∈ O, ∃ z ∈ Ω, q ∈ points (u z)) {h : ℂ → ℝ≥0∞}
    (hneg : ∀ z ∈ Ω, ∀ (p : Fin d → S) (v w : Fin d → ℂ), IsVectorLift u z p v w →
      ∀ k, p k ∈ O → ENNReal.ofReal (-g.inner (p k) (Complex.I * v k : ℂ) (w k)) ≤ h z) :
    ∫⁻ y in chartAt ℂ c '' O, ENNReal.ofReal (chartArea g c y) ≤ d * ∫⁻ z in Ω, h z := by
  classical
  set Z : Set ℂ := {z ∈ Ω | ¬(points (u z)).Nodup} with hZdef
  set φ := chartAt ℂ c with hφ
  obtain ⟨W, P, hWP, hcover⟩ := exists_countable_lifts (u := u) (T := Ω \ Z) fun z hz =>
    hlift z hz.1 (not_not.1 fun hn => hz.2 ⟨hz.1, hn⟩)
  set E : ℕ → Set ℂ := fun n => disjointed W n ∩ (Ω \ Z) with hE
  have hEW : ∀ n, E n ⊆ W n := fun n z hz => disjointed_subset W n hz.1
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    (MeasurableSet.disjointed (fun i => (hWP i).1.measurableSet) n).inter
      (hΩ.measurableSet.diff hZ.measurableSet)
  have hEd : Pairwise (Disjoint on E) := fun i i' hi =>
    (disjoint_disjointed W hi).mono inter_subset_left inter_subset_left
  have hEU : (⋃ n, E n) = Ω \ Z := by
    rw [hE, ← iUnion_inter, iUnion_disjointed, inter_eq_right]
    exact hcover
  set p : ℕ × Fin d → ℂ → S := fun a z => P a.1 z a.2 with hp
  have hpd : ∀ a, ∀ z ∈ W a.1, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p a) z := fun a z hz =>
    ((hWP a.1).2 z hz).2.2.1 a.2
  set s : ℕ × Fin d → Set ℂ := fun a => E a.1 ∩ p a ⁻¹' O with hs
  have hsm : ∀ a, MeasurableSet (s a) := fun a => by
    have he : s a = E a.1 ∩ (W a.1 ∩ p a ⁻¹' O) := by
      rw [← inter_assoc, inter_eq_left.2 (hEW a.1)]
    rw [he]
    exact (hEm _).inter ((continuousOn_entry (fun z hz => ((hWP a.1).2 z hz).2.2.1)
      a.2).isOpen_inter_preimage (hWP a.1).1 hO).measurableSet
  have hsd : ∀ a, ∀ z ∈ s a, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p a) z := fun a z hz =>
    hpd a z (hEW _ hz.1)
  have hsc : ∀ a, ∀ z ∈ s a, p a z ∈ φ.source := fun a z hz => hOc hz.2
  -- almost every point is met with a negative sign
  have hN' : IsChartNull (N ∪ ⋃ z ∈ Z, {x : S | x ∈ points (u z)}) :=
    hN.union (isChartNull_of_countable (hZ.biUnion fun z _ =>
      (points (u z)).toFinset.finite_toSet.countable.mono fun x hx => by simpa using hx))
  have hreg : ∀ a, ∀ᵐ y, ∀ z ∈ s a, φ (p a z) = y → areaJacobian g (p a) z ≠ 0 := fun a => by
    filter_upwards [ae_forall_det_ne_zero volume (s := s a) (f := fun z => φ (p a z))
      (f' := fderiv ℝ fun z => φ (p a z))
      fun z hz => (hasFDerivAt_chart_comp (hsd a z hz) (hsc a z hz)).hasFDerivWithinAt]
      with y hy z hz hzy
    rw [areaJacobian_eq_chartArea_mul hg (hsd a z hz) (hsc a z hz)]
    exact mul_ne_zero (chartArea_pos _ (φ.map_source (hsc a z hz))).ne' (hy z hz hzy)
  have hae : ∀ᵐ y, y ∈ φ '' O → ∃ a, ∃ z ∈ s a, φ (p a z) = y ∧
      0 < (-1 : ℝ) * areaJacobian g (p a) z := by
    filter_upwards [ae_all_iff.2 hreg, measure_eq_zero_iff_ae_notMem.1 (hN' c)] with y hy hyN hyO
    obtain ⟨q, hq, rfl⟩ := hyO
    have hq' : q ∉ N ∪ ⋃ z ∈ Z, {x : S | x ∈ points (u z)} := fun h =>
      hyN ⟨q, ⟨h, hOc hq⟩, rfl⟩
    simp only [Set.mem_union, mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hq'
    set F : Set ℂ := {z ∈ Ω | q ∈ points (u z)} with hF
    have hpiece : ∀ z ∈ F, ∃ a : ℕ × Fin d, z ∈ s a ∧ p a z = q := by
      intro z hz
      have hzT : z ∈ ⋃ n, E n := hEU.symm ▸ ⟨hz.1, fun hzZ => hq'.2 z hzZ hz.2⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hzT
      obtain ⟨k, hk⟩ := mem_points_mk.1
        (((hWP n).2 z (hEW n hn)).1.symm ▸ hz.2 : q ∈ points (mk (P n z)))
      exact ⟨(n, k), ⟨hn, by rwa [mem_preimage, show p (n, k) z = q from hk]⟩, hk⟩
    have hfin : F.Finite := by
      refine (hcompact q hq'.1).finite ?_
      rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
      intro z hz
      obtain ⟨a, ha, haq⟩ := hpiece z hz
      rw [inf_principal_eq_bot]
      have hl := (hWP a.1).2 z (hEW _ ha.1)
      have hne := eventually_forall_ne (k := a.2) hl.2.2.1 hl.2.1 haq fun h0 =>
        hy a z ha (congrArg φ haq) (by rw [areaJacobian_eq_inner_mul_det hg,
          show (derivAt (p a) z).det = 0 from h0, mul_zero])
      filter_upwards [hne, mem_nhdsWithin_of_mem_nhds ((hWP a.1).1.mem_nhds (hEW _ ha.1))]
        with z' hz' hz'W hz'F
      obtain ⟨k', hk'⟩ := mem_points_mk.1
        (((hWP a.1).2 z' hz'W).1.symm ▸ hz'F.2 : q ∈ points (mk (P a.1 z')))
      exact hz' k' hk'
    by_contra! hcon
    have hpos := hcount q ⟨hq, hq'.1⟩ hfin.toFinset 1 (fun z => by simp [hF]) fun z hz => by
      obtain ⟨a, ha, haq⟩ := hpiece z (hfin.mem_toFinset.1 hz)
      refine ⟨.inl rfl, W a.1, P a.1, a.2, hEW _ ha.1, hWP a.1, haq, ?_⟩
      have h1 := hcon a z ha (congrArg φ haq)
      have h2 := hy a z ha (congrArg φ haq)
      have h3 : 0 < (1 : ℝ) * areaJacobian g (p a) z := by
        rw [one_mul]
        exact lt_of_le_of_ne (by linarith) h2.symm
      simpa using (areaJacobian_pos_iff hg 1 (p a) z).1 h3
    obtain ⟨z, hz, hzq⟩ := hmeet q hq
    exact hpos.not_gt (Finset.sum_pos (fun _ _ => one_pos) ⟨z, hfin.mem_toFinset.2 ⟨hz, hzq⟩⟩)
  -- the area formula
  set ρ : ℂ → ℝ≥0∞ := φ.target.indicator fun y => ENNReal.ofReal (chartArea g c y) with hρ
  set G : ℕ × Fin d → ℂ → Set ℂ := fun a y =>
    {z | z ∈ s a ∧ φ (p a z) = y ∧ 0 < (-1 : ℝ) * areaJacobian g (p a) z} with hG
  have hφO : MeasurableSet (φ '' O) := (φ.isOpen_image_of_subset_source hO hOc).measurableSet
  calc ∫⁻ y in φ '' O, ENNReal.ofReal (chartArea g c y)
      = ∫⁻ y, (φ '' O).indicator (fun y => ENNReal.ofReal (chartArea g c y)) y :=
        (lintegral_indicator hφO _).symm
    _ ≤ ∫⁻ y, ∑' a, ((G a y).encard : ℝ≥0∞) * ρ y := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with y hy
        by_cases hyO : y ∈ φ '' O
        · obtain ⟨a, z, hz, hzy, h0⟩ := hy hyO
          have h1 : (1 : ℝ≥0∞) ≤ ((G a y).encard : ℝ≥0∞) := by
            exact_mod_cast one_le_encard_iff_nonempty.2 (⟨z, hz, hzy, h0⟩ : (G a y).Nonempty)
          refine le_trans ?_ (ENNReal.le_tsum a)
          rw [indicator_of_mem hyO, hρ, indicator_of_mem (hzy ▸ φ.map_source (hsc a z hz))]
          exact le_mul_of_one_le_left' h1
        · simp [hyO]
    _ = ∑' a, ∫⁻ z in s a, ENNReal.ofReal ((-1 : ℝ) * areaJacobian g (p a) z) := by
        rw [lintegral_tsum fun a => by
          exact (aemeasurable_encard_areaJacobian hg (hsm a) (hsd a) (hsc a) (-1)).mul
            (measurable_indicator_chartArea _).aemeasurable]
        exact tsum_congr fun a => (lintegral_areaJacobian_eq hg (hsm a) (hsd a) (hsc a)
          (.inr rfl)).symm
    _ ≤ ∑' a : ℕ × Fin d, ∫⁻ z in E a.1, h z := by
        refine ENNReal.tsum_le_tsum fun a => le_trans (setLIntegral_mono' (hsm a) fun z hz => ?_)
          (lintegral_mono_set inter_subset_left)
        rw [neg_one_mul]
        exact hneg z hz.1.2.1 _ _ _ ((hWP a.1).isVectorLift (hEW _ hz.1)) a.2 hz.2
    _ = d * ∫⁻ z in Ω \ Z, h z := by
        rw [ENNReal.tsum_prod', ← hEU, lintegral_iUnion hEm hEd, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun n => by simp
    _ ≤ d * ∫⁻ z in Ω, h z := by gcongr; exact sdiff_subset

end RefinedNotions.SignedNaturality
