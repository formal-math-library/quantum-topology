/-
Spectral flows between operators of which one is larger.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.RelativeFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Monotone spectral flows

Let `T` be self-adjoint with compact resolvent, and let `K ≤ K'` be bounded symmetric operators.
From `T + K` to `T + K'` the eigenvalues move upwards, so the spectral flow is not negative.

The number of eigenvalues in a small window about zero does not change, so it is enough that the
number of negative ones in the window does not grow.  These are the large eigenvalues of the
resolvent at the lower end of the window, and the resolvent decreases.

## Main results

* `FarTopology.InstantonClosed.eigenCount_Ioc_le`: the eigenvalues above a number, in terms of the
  resolvent.
* `FarTopology.InstantonClosed.antitoneOn_inner_resolventMap`: the resolvent decreases.
* `FarTopology.InstantonClosed.boundedFlow_nonneg`: flows to larger operators are not negative.
-/

open Module Filter Topology Set AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {K K' : 𝓗 →L[ℝ] 𝓗}

/-- Near a number there are no eigenvalues but the number itself. -/
private theorem exists_pos_forall_injective (h : CompactResolvent j T) (c : ℝ) :
    ∃ δ > 0, ∀ μ ≠ c, |μ - c| ≤ δ → Function.Injective (T - μ • j) := by
  obtain ⟨δ, hδ, hδ'⟩ := ContinuousLinearMap.exists_pos_forall_le_abs_sub_of_finite
    ((h.finite_eigenvalues (c - 1) (c + 1)).sdiff (t := {c})) (p := c) fun h => h.2 rfl
  refine ⟨min (δ / 2) 1, by positivity, fun μ hne hμ => by_contra fun hn => ?_⟩
  have h1 := abs_le.1 (hμ.trans (min_le_right _ _))
  have h2 := hδ' μ ⟨⟨⟨by linarith, by linarith⟩, hn⟩, hne⟩
  linarith [hμ.trans (min_le_left _ _)]

variable {c m : ℝ}

/-- The spectral subspace of a window above `c`, in terms of the resolvent map at `c`. -/
private theorem spectralSubspace_Ioc_eq (h : CompactResolvent j T)
    (hc : Function.Injective (T - c • j)) {δ : ℝ} (hδ : 0 < δ) (hδm : c + δ ≤ m)
    (hδ' : ∀ μ ∈ Ioc c (c + δ), Function.Injective (T - μ • j)) :
    spectralSubspace (toPMap j T) (Ioc c m) =
      ⨆ ν ∈ Icc (m - c)⁻¹ δ⁻¹, End.eigenspace (resolventMap j T c : End ℝ 𝓗) ν := by
  have h1 := spectralSubspace_eq_of_subset (toPMap j T) (s := Icc (c + δ) m) (s' := Ioc c m)
    (fun μ hμ => ⟨by linarith [hμ.1], hμ.2⟩) fun μ hμ hμ' =>
      (eigenspace_toPMap_eq_bot_iff h.injective).2
        (hδ' μ ⟨hμ.1, (not_le.1 fun hle => hμ' ⟨hle, hμ.2⟩).le⟩)
  rw [h1, h.spectralSubspace_eq_iSup (h.bijective_of_injective hc) (by linarith) (by linarith),
    add_sub_cancel_left]

/-- On the eigenvectors with eigenvalue between `c` and `m` the resolvent map at `c` is larger than
`(m - c)⁻¹`. -/
private theorem lt_inner_resolventMap (h : CompactResolvent j T)
    (hc : Function.Injective (T - c • j)) (hcm : c < m) (hm : Function.Injective (T - m • j))
    {v : 𝓗} (hv : v ∈ spectralSubspace (toPMap j T) (Ioc c m)) (hv0 : v ≠ 0) :
    (m - c)⁻¹ * ‖v‖ ^ 2 < ⟪resolventMap j T c v, v⟫ := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_injective h c
  set η := min δ (m - c)
  have hη : 0 < η := lt_min hδ (sub_pos.2 hcm)
  have hηm : c + η ≤ m := by linarith [min_le_right δ (m - c)]
  have hη' (μ : ℝ) (hμ : μ ∈ Ioc c (c + η)) : Function.Injective (T - μ • j) :=
    hδ' μ hμ.1.ne' (by
      rw [abs_of_pos (sub_pos.2 hμ.1)]
      linarith [hμ.2, min_le_left δ (m - c)])
  have hcb := h.bijective_of_injective hc
  rw [spectralSubspace_Ioc_eq h hc hη hηm hη'] at hv
  have hc1 : (c + η - c)⁻¹ = η⁻¹ := by rw [add_sub_cancel_left]
  obtain ⟨ρ, hρ, h1⟩ := ContinuousLinearMap.exists_lt_forall_norm_apply_sub_smul_le
    (h.isSelfAdjoint_resolventMap hcb) (x := (m - c)⁻¹) (y := η⁻¹)
    (h.notMem_spectrum_resolventMap hcb hcm.ne' hm)
    (hc1 ▸ h.notMem_spectrum_resolventMap hcb (by linarith) (hη' _ ⟨by linarith, le_rfl⟩))
    (hc1 ▸ h.finite_spectrum_window hcb (x := c + η) (y := m) (by linarith) hcm)
  have h2 : ‖resolventMap j T c v - (((m - c)⁻¹ + η⁻¹) / 2) • v‖ ≤ ρ * ‖v‖ := h1 v hv
  have h3 := (abs_le.1 ((abs_real_inner_le_norm _ v).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg v)))).1
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h3
  nlinarith [mul_pos (sub_pos.2 hρ) (pow_pos (norm_pos_iff.2 hv0) 2)]

/-- Orthogonally to the eigenvectors with eigenvalue between `c` and `m` the resolvent map at `c` is
at most `(m - c)⁻¹`. -/
private theorem inner_resolventMap_le (h : CompactResolvent j T)
    (hc : Function.Injective (T - c • j)) (hcm : c < m) (hm : Function.Injective (T - m • j))
    {v : 𝓗} (hv : v ∈ (spectralSubspace (toPMap j T) (Ioc c m))ᗮ) :
    ⟪resolventMap j T c v, v⟫ ≤ (m - c)⁻¹ * ‖v‖ ^ 2 := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_injective h c
  set R := resolventMap j T c
  set x := (m - c)⁻¹
  have hcb := h.bijective_of_injective hc
  have key : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 ≤ η * ‖R v‖ ^ 2 - (x * η + 1) * ⟪R v, v⟫ + x * ‖v‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.2 hcm))] with η hη
    have hηm : η < m - c := hη.2.trans_le (min_le_right _ _)
    have hη' (μ : ℝ) (hμ : μ ∈ Ioc c (c + η)) : Function.Injective (T - μ • j) :=
      hδ' μ hμ.1.ne' (by
        rw [abs_of_pos (sub_pos.2 hμ.1)]
        linarith [hμ.2, hη.2, min_le_left δ (m - c)])
    have hc1 : (c + η - c)⁻¹ = η⁻¹ := by rw [add_sub_cancel_left]
    have hη0 := hη.1
    rw [spectralSubspace_Ioc_eq h hc hη0 (by linarith) hη'] at hv
    obtain ⟨ρ, hρ, h1⟩ := ContinuousLinearMap.exists_lt_forall_le_norm_apply_sub_smul
      (h.isSelfAdjoint_resolventMap hcb) (inv_strictAnti₀ hη0 hηm)
      (h.notMem_spectrum_resolventMap hcb hcm.ne' hm)
      (hc1 ▸ h.notMem_spectrum_resolventMap hcb (by linarith) (hη' _ ⟨by linarith, le_rfl⟩))
      (hc1 ▸ h.finite_spectrum_window hcb (x := c + η) (y := m) (by linarith) hcm)
      fun ν hν => h.finiteDimensional_eigenspace_window (x := c + η) (y := m) (by linarith) hcm
        (hc1.symm ▸ hν)
    have h2 : ρ * ‖v‖ ≤ ‖R v - ((x + η⁻¹) / 2) • v‖ := h1 v hv
    have h3 := pow_le_pow_left₀ (mul_nonneg (by linarith [inv_strictAnti₀ hη0 hηm]) (norm_nonneg v))
      h2 2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs] at h3
    have h4 : ((η⁻¹ - x) / 2) ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (by linarith [inv_strictAnti₀ hη0 hηm]) hρ.le 2
    have h5 : 0 ≤ ‖R v‖ ^ 2 - (x + η⁻¹) * ⟪R v, v⟫ + x * η⁻¹ * ‖v‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖v‖)]
    have h6 := mul_nonneg hη0.le h5
    have h7 : η * η⁻¹ = 1 := mul_inv_cancel₀ hη0.ne'
    calc 0 ≤ η * (‖R v‖ ^ 2 - (x + η⁻¹) * ⟪R v, v⟫ + x * η⁻¹ * ‖v‖ ^ 2) := h6
      _ = η * ‖R v‖ ^ 2 - (x * η + η * η⁻¹) * ⟪R v, v⟫ + x * (η * η⁻¹) * ‖v‖ ^ 2 := by ring
      _ = _ := by rw [h7, mul_one]
  have hlim : Tendsto (fun η : ℝ => η * ‖R v‖ ^ 2 - (x * η + 1) * ⟪R v, v⟫ + x * ‖v‖ ^ 2) (𝓝[>] 0)
      (𝓝 (0 * ‖R v‖ ^ 2 - (x * 0 + 1) * ⟪R v, v⟫ + x * ‖v‖ ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  linarith [ge_of_tendsto hlim key]

/-- The number of eigenvalues above `c` that are smaller than `m` does not grow when the resolvent
map at `c` gets smaller. -/
theorem eigenCount_Ioc_le {T' : X →L[ℝ] 𝓗} (h : CompactResolvent j T) (h' : CompactResolvent j T')
    (hc : Function.Injective (T - c • j)) (hc' : Function.Injective (T' - c • j)) (hcm : c < m)
    (hm : Function.Injective (T - m • j)) (hm' : Function.Injective (T' - m • j))
    (hR : ∀ v, ⟪resolventMap j T' c v, v⟫ ≤ ⟪resolventMap j T c v, v⟫) :
    eigenCount (toPMap j T') (Ioc c m) ≤ eigenCount (toPMap j T) (Ioc c m) := by
  have := h.finiteDimensional_spectralSubspace c m
  have := h'.finiteDimensional_spectralSubspace c m
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T)
    (Ioc_subset_Icc_self (a := c) (b := m)))
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (toPMap j T')
    (Ioc_subset_Icc_self (a := c) (b := m)))
  refine ContinuousLinearMap.finrank_le_of_forall_mem_orthogonal_eq_zero fun v hv hv' => ?_
  by_contra hv0
  exact absurd ((lt_inner_resolventMap h' hc' hcm hm' hv hv0).trans_le (hR v))
    (inner_resolventMap_le h hc hcm hm hv').not_gt

/-- Along a segment of operators that gets larger, the resolvent map gets smaller. -/
theorem antitoneOn_inner_resolventMap (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) (h : ∀ v, ⟪K v, v⟫ ≤ ⟪K' v, v⟫) {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : τ ≤ 1)
    (hc : ∀ s ∈ Icc σ τ, Function.Injective (perturbed j T (lineMap K K' s) - c • j)) (v : 𝓗) :
    AntitoneOn (fun s => ⟪resolventMap j (perturbed j T (lineMap K K' s)) c v, v⟫) (Icc σ τ) := by
  set F : ℝ → X →L[ℝ] 𝓗 := fun s => perturbed j T (lineMap K K' s)
  set R : ℝ → 𝓗 := fun s => resolventMap j (F s) c v
  have hF (s : ℝ) (hs : s ∈ Icc σ τ) : CompactResolvent j (F s) :=
    compactResolvent_perturbed hT
      (convex_symmOps.lineMap_mem hK hK' ⟨hσ.trans hs.1, hs.2.trans hτ⟩)
  have hFc : Continuous F := (continuous_perturbed j T).comp lineMap_continuous
  have hb (s : ℝ) (hs : s ∈ Icc σ τ) : Function.Bijective (F s - c • j) :=
    (hF s hs).bijective_of_injective (hc s hs)
  have hR : ContinuousOn R (Icc σ τ) := fun s hs =>
    (((ContinuousLinearMap.apply ℝ 𝓗 v).continuous.tendsto _).comp
      (eventually_bijective_and_tendsto (hFc.tendsto s) (hb s hs)).2).mono_left nhdsWithin_le_nhds
  have key (s s' : ℝ) (hs : s ∈ Icc σ τ) (hs' : s' ∈ Icc σ τ) :
      ⟪R s', v⟫ - ⟪R s, v⟫ = -((s' - s) * ⟪R s', (K' - K) (R s)⟫) := by
    obtain ⟨u, hu⟩ := (hb s hs).2 v
    obtain ⟨u', hu'⟩ := (hb s' hs').2 v
    have h1 : R s = j u := by
      rw [← resolventMap_apply_sub (hb s hs) u, hu]
    have h2 : R s' = j u' := by
      rw [← resolventMap_apply_sub (hb s' hs') u', hu']
    have h3 := (hF s' hs').symm_sub_smul c u u'
    rw [hu', real_inner_comm] at h3
    have h4 : (F s' - c • j) u = v + (s' - s) • (K' - K) (j u) := by
      rw [← hu]
      simp only [F, perturbed_apply, lineMap_apply_module', _root_.add_apply, _root_.smul_apply,
        _root_.sub_apply]
      module
    rw [h1, h2, ← h3, h4, inner_add_right, real_inner_smul_right]
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc σ τ)
    (f' := fun s => -⟪R s, (K' - K) (R s)⟫) (hR.inner continuousOn_const) (fun s hs => ?_)
    fun s _ => ?_
  · have hs' := interior_subset hs
    rw [hasDerivWithinAt_iff_tendsto_slope]
    refine Tendsto.congr' (f₁ := fun s' => -⟪R s', (K' - K) (R s)⟫) ?_
      (((hR s hs').inner (𝕜 := ℝ) continuousWithinAt_const).neg.mono_left
        (nhdsWithin_mono s (sdiff_subset.trans interior_subset)))
    filter_upwards [self_mem_nhdsWithin] with s' h1
    have h2 : s' - s ≠ 0 := sub_ne_zero.2 h1.2
    rw [slope_def_field, key s s' hs' (interior_subset h1.1), neg_div, mul_div_cancel_left₀ _ h2]
  · have := h (R s)
    rw [_root_.sub_apply, inner_sub_right, real_inner_comm, real_inner_comm (K (R s))]
    linarith

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The negative eigenvalues in a window are those up to a small negative number. -/
private theorem eigenCount_Ico_neg_eq (h : CompactResolvent j T) {a : ℝ}
    (ha : Function.Injective (T - (-a) • j)) (hm : m < 0)
    (h0 : ∀ μ ∈ Ioo m 0, Function.Injective (T - μ • j)) :
    eigenCount (toPMap j T) (Ico (-a) 0) = eigenCount (toPMap j T) (Ioc (-a) m) := by
  unfold eigenCount
  rw [spectralSubspace_eq_of_subset (toPMap j T) (s := Ioc (-a) m) (s' := Ico (-a) 0)
    (fun μ hμ => ⟨hμ.1.le, hμ.2.trans_lt hm⟩) fun μ hμ hμ' => ?_]
  rw [eigenspace_toPMap_eq_bot_iff h.injective]
  rcases hμ.1.eq_or_lt with rfl | h1
  · exact ha
  · exact h0 μ ⟨not_le.1 fun h2 => hμ' ⟨h1, h2⟩, hμ.2⟩

/-- **Monotone flows**: from an operator to a larger one the eigenvalues move upwards. -/
theorem boundedFlow_nonneg (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗)
    (h : ∀ v, ⟪K v, v⟫ ≤ ⟪K' v, v⟫) : 0 ≤ boundedFlow j T K K' := by
  set F : ℝ → X →L[ℝ] 𝓗 := fun s => perturbed j T (lineMap K K' s)
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : CompactResolvent j (F s) :=
    compactResolvent_perturbed hT (convex_symmOps.lineMap_mem hK hK' hs)
  have hFc : Continuous F := (continuous_perturbed j T).comp lineMap_continuous
  obtain ⟨k, t, a, h0, h1, ht, hstep⟩ := exists_partition zero_le_one hFc.continuousOn hF
  have hg (i : ℕ) : IsGapLevel (fun s => toPMap j (F s)) (t i) (t (i + 1)) (a i) :=
    isGapLevel (hstep i).2.1 hFc.continuousOn
      (fun s hs => hF s ⟨(ht i).1.trans hs.1, hs.2.trans (ht (i + 1)).2⟩) (hstep i).2.2
  refine (segmentFlow_eq ⟨k, t, a, h0, h1, fun i _ => ⟨(hstep i).1, hg i⟩, rfl⟩).symm.subst
    (motive := (0 ≤ ·)) (Finset.sum_nonneg fun i _ => sub_nonneg.2 (Nat.cast_le.2 ?_))
  show eigenCount (toPMap j (F (t i))) (Icc 0 (a i)) ≤
    eigenCount (toPMap j (F (t (i + 1)))) (Icc 0 (a i))
  obtain ⟨hti, ha, hgap⟩ := hstep i
  have hl := hF _ (ht i)
  have hr := hF _ (ht (i + 1))
  have hl' := hgap _ (left_mem_Icc.2 hti)
  have hr' := hgap _ (right_mem_Icc.2 hti)
  obtain ⟨η, ⟨h2, h3⟩, hη, hηa⟩ := ((hl.eventually_forall_injective.and
    hr.eventually_forall_injective).and (Ioo_mem_nhdsGT ha)).exists
  have h4 (μ : ℝ) (hμ : μ ∈ Ico (-η) 0) : μ ∈ Icc (-η) η := ⟨hμ.1, by linarith [hμ.2]⟩
  have h5 : -η ∈ Ico (-η) 0 := ⟨le_rfl, neg_lt_zero.2 hη⟩
  have hw := (hg i).eigenCount_window_eq (left_mem_Icc.2 hti) (right_mem_Icc.2 hti)
  rw [hl.eigenCount_Icc_neg_eq_add ha.le ha.le, hr.eigenCount_Icc_neg_eq_add ha.le ha.le,
    eigenCount_Ico_neg_eq hl hl'.2 h5.2 fun μ hμ => h2 μ (h4 μ ⟨hμ.1.le, hμ.2⟩) hμ.2.ne,
    eigenCount_Ico_neg_eq hr hr'.2 h5.2 fun μ hμ => h3 μ (h4 μ ⟨hμ.1.le, hμ.2⟩) hμ.2.ne] at hw
  have hm := eigenCount_Ioc_le hl hr hl'.2 hr'.2 (neg_lt_neg hηa) (h2 _ (h4 _ h5) h5.2.ne)
    (h3 _ (h4 _ h5) h5.2.ne) fun v => antitoneOn_inner_resolventMap hT hK hK' h (ht i).1
      (ht (i + 1)).2 (fun s hs => (hgap s hs).2) v (left_mem_Icc.2 hti) (right_mem_Icc.2 hti) hti
  omega

end FarTopology.InstantonClosed
