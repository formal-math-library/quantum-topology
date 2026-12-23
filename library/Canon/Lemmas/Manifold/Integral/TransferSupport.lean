/-
The integral of a form with compact support carried along an orientation-preserving open embedding.
-/
import Canon.Lemmas.Manifold.Integral.TransferEmbedding

/-!
# The integral under an embedding of an open set, for compact support

`Manifold.integral_eq_integral_of_injOn` holds for manifolds which need not be compact: the forms
have compact support.

## Main result

* `Manifold.integral_eq_integral_of_injOn_of_isCompact`: the equality of the integrals.
-/

open scoped Manifold ContDiff Topology
open Module MeasureTheory Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {f : N → M} {U K : Set N} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {a : (y : M) → TangentSpace I₂ y [⋀^Fin k]→L[ℝ] F}
  {b : (x : N) → TangentSpace I x [⋀^Fin k]→L[ℝ] F}

/-- **The integral under an orientation-preserving embedding of an open set**, for forms of compact
support on manifolds which need not be compact. -/
theorem integral_eq_integral_of_injOn_of_isCompact (o : Orientation I N) (o₂ : Orientation I₂ M)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hint : ∀ x ∈ U, I.IsInteriorPoint x)
    (hf : ContMDiffOn I I₂ ∞ f U) (hinj : InjOn f U) (ho : ∀ x ∈ U, o.PreservesAt o₂ f x)
    (ha : IsSmoothForm I₂ a) (hb : ∀ x ∈ U, b x = pullback I I₂ f a x)
    (hb0 : ∀ x ∉ K, b x = 0) (ha0 : ∀ y ∉ f '' K, a y = 0) :
    integral I o b = integral I₂ o₂ a := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hb' : b = fun _ => 0 := funext fun x => hb0 x (notMem_empty x)
    have ha' : a = fun _ => 0 := funext fun y => ha0 y (by simp)
    rw [hb', ha', integral, integral]
    split_ifs
    all_goals simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    all_goals simp
  obtain ⟨A₀, -, -⟩ := ho x₀ (hKU hx₀)
  have hn : finrank ℝ E = finrank ℝ E₂ := A₀.finrank_eq
  by_cases hk : k = finrank ℝ E
  swap
  · rw [integral, integral, dif_neg hk, dif_neg (hn ▸ hk)]
  have hk₂ : k = finrank ℝ E₂ := hk.trans hn
  -- the two bases
  set e : E ≃L[ℝ] E₂ := ContinuousLinearEquiv.ofFinrankEq hn
  set bE := finBasis ℝ E with hbE
  set b₂ : Basis (Fin (finrank ℝ E₂)) ℝ E₂ := (bE.map e.toLinearEquiv).reindex (finCongr hn)
    with hb₂
  have hbasis : ∀ j, b₂ j = e (bE (Fin.cast hn.symm j)) := fun j => by
    rw [hb₂, Basis.reindex_apply, Basis.map_apply]
    rfl
  have hmap : b₂.addHaar = Measure.map e bE.addHaar := by
    rw [Basis.map_addHaar, hb₂, Basis.addHaar_def, Basis.parallelepiped_reindex,
      ← Basis.addHaar_def]
  -- a cut-off function and the weights
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) I
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := L)).isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKL)
  have hχL : ∀ x, χ x ≠ 0 → x ∈ L := fun x hx => interior_subset
    (not_not.1 fun h => hx (hχ0 h))
  set ρ := (chartPartition I N).1.toPartitionOfUnity
  have hsub : ρ.IsSubordinate fun c => (extChartAt I c).source := chartPartition_isSubordinate I
  have hfin : {c | (support (ρ c) ∩ K).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hK
  set S := hfin.toFinset
  have hsum : ∀ x ∈ K, ∑ c : S, ρ c x = 1 := fun x hx => by
    rw [Finset.sum_coe_sort S (fun c => ρ c x), ← ρ.sum_eq_one (mem_univ x)]
    exact (finsum_eq_sum_of_support_subset _ fun c hc => hfin.mem_toFinset.2 ⟨x, hc, hx⟩).symm
  have : Nonempty N := ⟨x₀⟩
  set wN : S → N → ℝ := fun c x => ρ c x * χ x with hwN
  set wM : S → M → ℝ := fun c y => if y ∈ f '' U then wN c (invFunOn f U y) else 0 with hwM
  have hwNc : ∀ c, Continuous (wN c) := fun c => (ρ c).continuous.mul χ.continuous
  have hwMf : ∀ c, ∀ x ∈ U, wM c (f x) = wN c x := fun c x hx => by
    simp only [hwM, if_pos (mem_image_of_mem f hx), hinj.leftInvOn_invFunOn hx]
  have hwM0 : ∀ c, ∀ y ∉ f '' L, wM c y = 0 := fun c y hy => by
    simp only [hwM]
    split_ifs with h
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hinj.leftInvOn_invFunOn hx]
      by_contra hne
      exact hy (mem_image_of_mem f (hχL x (right_ne_zero_of_mul hne)))
    · rfl
  have hwMc : ∀ c, Continuous (wM c) := fun c => continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ f '' L
    · obtain ⟨x, hx, rfl⟩ := hy
      intro V hV
      rw [hwMf c x (hLU hx)] at hV
      rw [Filter.mem_map]
      obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
      have ho' : IsOpen (U ∩ wN c ⁻¹' V') := hU.inter (hV'o.preimage (hwNc c))
      have hop := isOpen_image_of_preservesAt o o₂ ho' (fun z hz => hint z hz.1)
        (hf.mono inter_subset_left) fun z hz => ho z hz.1
      refine mem_of_superset (hop.mem_nhds (mem_image_of_mem f ⟨hLU hx, hxV'⟩)) ?_
      rintro _ ⟨z, ⟨hz, hzV⟩, rfl⟩
      refine hV'V ?_
      rw [hwMf c z hz]
      exact hzV
    · have hcl : IsClosed (f '' L) := (hL.image_of_continuousOn (hf.continuousOn.mono hLU)).isClosed
      exact (continuousAt_const (y := (0 : ℝ))).congr
        (eventually_of_mem (hcl.isOpen_compl.mem_nhds hy) fun z hz => (hwM0 c z hz).symm)
  -- the parametrizations
  set V : S → Set E := fun c =>
    (extChartAt I (c : N)).target ∩ (extChartAt I (c : N)).symm ⁻¹' U
  have hVm : ∀ c, MeasurableSet (V c) := fun c => by
    obtain ⟨u, hu, h⟩ :=
      continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) (c : N)) U hU
    show MeasurableSet ((extChartAt I (c : N)).target ∩ _)
    rw [inter_comm, h]
    exact hu.measurableSet.inter (measurableSet_extChartAt_target I _)
  have hd : ∀ c : S, ∀ z ∈ V c,
      MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I (c : N)).symm z := fun c z hz => by
    refine (mdifferentiableWithinAt_extChartAt_symm (I := I) hz.1).mdifferentiableAt ?_
    set x := (extChartAt I (c : N)).symm z
    have hxs : x ∈ (chartAt H (c : N)).source := by
      rw [← extChartAt_source (I := I)]; exact (extChartAt I (c : N)).map_target hz.1
    have hi : extChartAt I (c : N) x ∈ interior (extChartAt I (c : N)).target :=
      (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H _) hxs).1
        (hint x hz.2)
    rw [(extChartAt I (c : N)).right_inv hz.1] at hi
    exact mem_of_superset (mem_interior_iff_mem_nhds.1 hi) (extChartAt_target_subset_range _)
  have hfd : ∀ x ∈ U, MDifferentiableAt I I₂ f x := fun x hx =>
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hes : ∀ z, MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E) e.symm z := fun z =>
    e.symm.differentiableAt.mdifferentiableAt
  have hVN : ∀ (c : S) (x : N), wN c x ≠ 0 → x ∈ (extChartAt I (c : N)).symm '' V c := fun c x hx =>
    have hs : x ∈ (extChartAt I (c : N)).source :=
      hsub c (subset_tsupport _ (left_ne_zero_of_mul hx))
    ⟨_, ⟨(extChartAt I (c : N)).map_source hs,
      by rw [mem_preimage, (extChartAt I (c : N)).left_inv hs]
         exact hLU (hχL x (right_ne_zero_of_mul hx))⟩, (extChartAt I (c : N)).left_inv hs⟩
  have hVM : ∀ (c : S) (y : M), wM c y ≠ 0 →
      y ∈ (f ∘ (extChartAt I (c : N)).symm ∘ e.symm) '' (e.symm ⁻¹' V c) := fun c y hy => by
    have hyL : y ∈ f '' L := not_not.1 fun h => hy (hwM0 c y h)
    obtain ⟨x, hx, rfl⟩ := hyL
    rw [hwMf c x (hLU hx)] at hy
    obtain ⟨z, hz, hzx⟩ := hVN c x hy
    exact ⟨e z, by simpa using hz, by rw [comp_apply, comp_apply, e.symm_apply_apply, hzx]⟩
  have hN1 : ∀ x, formDensity I o b hk bE x ≠ 0 → ∑ c, wN c x = 1 := fun x hx => by
    have hxK : x ∈ K := not_not.1 fun h => hx (formDensity_eq_zero I o b hk bE (hb0 x h))
    simp only [hwN]
    rw [← Finset.sum_mul, hsum x hxK, hχ1 hxK, Pi.one_apply, one_mul]
  have hM1 : ∀ y, formDensity I₂ o₂ a hk₂ b₂ y ≠ 0 → ∑ c, wM c y = 1 := fun y hy => by
    obtain ⟨x, hx, rfl⟩ : y ∈ f '' K :=
      not_not.1 fun h => hy (formDensity_eq_zero I₂ o₂ a hk₂ b₂ (ha0 y h))
    simp only [hwMf _ x (hKU hx), hwN]
    rw [← Finset.sum_mul, hsum x hx, hχ1 hx, Pi.one_apply, one_mul]
  have hbc : IsCompact (closure {x | b x ≠ 0}) := hK.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => not_not.1 fun h => hx (hb0 x h)) hK.isClosed)
  have hKf : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKU)
  have hac : IsCompact (closure {y | a y ≠ 0}) := hKf.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => not_not.1 fun h => hy (ha0 y h)) hKf.isClosed)
  -- both integrals through the parametrizations
  rw [integral, integral, dif_pos hk, dif_pos hk₂]
  show chartSum I o b hk bE bE.addHaar (fun c => ⇑(ρ c)) id =
    chartSum I₂ o₂ a hk₂ (finBasis ℝ E₂) (finBasis ℝ E₂).addHaar
      (fun c => ⇑((chartPartition I₂ M).1.toPartitionOfUnity c)) id
  rw [chartSum_basis I₂ o₂ a hk₂ b₂ (finBasis ℝ E₂), chartSum_eq_finsum_chartIntegral,
    chartSum_eq_finsum_chartIntegral,
    finsum_chartIntegral_eq_sum_setIntegral_of_support I bE.addHaar
      (hasCompactSupport_formDensity I o hbc hk bE)
      (isContinuousDensity_formDensity I o
        ((isSmoothForm_of_pullback_on_open hU hK.isClosed hKU hf ha hb hb0).continuousInCharts I)
        hk bE) ρ id hsub hwNc hN1 hVm hd
      (fun c => (extChartAt I (c : N)).symm.injOn.mono inter_subset_left) hVN,
    finsum_chartIntegral_eq_sum_setIntegral_of_support I₂ b₂.addHaar
      (hasCompactSupport_formDensity I₂ o₂ hac hk₂ b₂)
      (isContinuousDensity_formDensity I₂ o₂ (ha.continuousInCharts I₂) hk₂ b₂)
      (chartPartition I₂ M).1.toPartitionOfUnity id (chartPartition_isSubordinate I₂) hwMc hM1
      (fun c => (hVm c).preimage e.symm.continuous.measurable)
      (fun c z hz => (hfd _ hz.2).comp z ((hd c _ hz).comp z (hes z)))
      (fun c z hz w hw h => e.symm.injective
        ((extChartAt I (c : N)).symm.injOn hz.1 hw.1 (hinj hz.2 hw.2 h))) hVM]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hchange : ∀ (s : Set E₂) (g : E₂ → F), ∫ y in s, g y ∂Measure.map e bE.addHaar =
      ∫ z in e ⁻¹' s, g (e z) ∂bE.addHaar := fun s g =>
    e.toHomeomorph.measurableEmbedding.setIntegral_map g s
  rw [hmap, hchange]
  have hpre : e ⁻¹' (e.symm ⁻¹' V c) = V c := by ext z; simp
  rw [hpre]
  refine setIntegral_congr_fun (hVm c) fun z hz => ?_
  -- the integrands at a point of the parameter space
  simp only [comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  set x := (extChartAt I (c : N)).symm z with hx
  rw [hwMf c x hz.2]
  refine (mul_smul _ _ _).trans (Eq.trans (congrArg (wN c x • ·) ?_) (mul_smul _ _ _).symm)
  set T : E →ₗ[ℝ] E :=
    ((show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) I (extChartAt I (c : N)).symm z) : E →ₗ[ℝ] E)
  set T₂ : E₂ →ₗ[ℝ] E₂ := ((show E₂ →L[ℝ] E₂ from
    mfderiv 𝓘(ℝ, E₂) I₂ (f ∘ (extChartAt I (c : N)).symm ∘ e.symm) (e z)) : E₂ →ₗ[ℝ] E₂)
  show |LinearMap.det T| • formDensity I o b hk bE x =
    |LinearMap.det T₂| • formDensity I₂ o₂ a hk₂ b₂ (f x)
  rw [← frameSign_smul_apply_comp, ← frameSign_smul_apply_comp, hb x hz.2]
  have hT : ∀ v, T₂ (e v) = mfderiv I I₂ f x (T v) := fun v => by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, E₂)) (I' := 𝓘(ℝ, E)) (I'' := I) (e z)
      (g := (extChartAt I (c : N)).symm) (f := e.symm)
      (by rw [e.symm_apply_apply]; exact hd c z hz) (hes _)
    have h2 := mfderiv_comp (I := 𝓘(ℝ, E₂)) (I' := I) (I'' := I₂) (e z) (g := f)
      (f := (extChartAt I (c : N)).symm ∘ e.symm)
      (by rw [comp_apply, e.symm_apply_apply]; exact hfd _ hz.2)
      ((show MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I (c : N)).symm (e.symm (e z)) by
        rw [e.symm_apply_apply]; exact hd c z hz).comp _ (hes _))
    show mfderiv 𝓘(ℝ, E₂) I₂ (f ∘ (extChartAt I (c : N)).symm ∘ e.symm) (e z) (e v) = _
    rw [h2, h1, mfderiv_eq_fderiv, e.symm.fderiv]
    have key : ∀ z' v', z' = z → v' = v →
        mfderiv I I₂ f ((extChartAt I (c : N)).symm z')
          (mfderiv 𝓘(ℝ, E) I (extChartAt I (c : N)).symm z' v') = mfderiv I I₂ f x (T v) := by
      rintro _ _ rfl rfl
      rfl
    exact key _ _ (e.symm_apply_apply z) (e.symm_apply_apply v)
  obtain ⟨A, hA, hAo⟩ := ho x hz.2
  congr 1
  · refine ((frameSign_map A (o.toFun x) fun i => T (bE i)).symm.trans
      (frameSign_comp_cast A.finrank_eq _ _).symm).trans (congrArg₂ frameSign hAo ?_)
    refine funext fun i => (hA _).trans ((hT _).symm.trans (congrArg T₂ ?_))
    show e (bE (Fin.cast _ i)) = b₂ i
    exact (hbasis _).symm
  · show a (f x) (fun i => mfderiv I I₂ f x (T (bE (Fin.cast hk i)))) = _
    refine congrArg (a (f x)) (funext fun i => (hT _).symm.trans (congrArg T₂ ?_))
    show e (bE (Fin.cast _ i)) = b₂ (Fin.cast hk₂ i)
    exact (hbasis (Fin.cast hk₂ i)).symm

end Manifold

end
