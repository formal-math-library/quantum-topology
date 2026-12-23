/-
The curve in which two levels cross, on a 3-manifold with boundary.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Crossing curves

Two functions on a 3-manifold with boundary that are independent along their common zeros, also
on the boundary, are two coordinates of a chart there, so a compact set of common zeros is a
one-manifold with its ends on the boundary and has an Euler characteristic.

## Main results

* `Canon.exists_pairChart_halfSpace`
* `Canon.exists_hasEulerChar_pairLevel`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {U : Set M} {f g : M → ℝ}

/-- Two functions independent along the boundary are the second and third coordinates of a
half-space chart. -/
theorem exists_pairChart_halfSpace (hU : IsOpen U) (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U)
    (hg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g U) {x : M} (hx : x ∈ U)
    (hreg : ∀ s t : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v = (s : ℝ) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v = (t : ℝ)) :
    ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ e.source ∧ e.source ⊆ U ∧
      ∀ y ∈ e.source, (e y).val 1 = f y ∧ (e y).val 2 = g y := by
  set c := chartAt (EuclideanHalfSpace 3) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (𝓡∂ 3).symm ⁻¹' (c.target ∩ c.symm ⁻¹' U)
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm hU).preimage (𝓡∂ 3).continuous_symm
  have hrange : range (𝓡∂ 3) = upperHalf := range_modelWithCornersEuclideanHalfSpace 3
  have hWsub : W ∩ upperHalf ⊆ (extChartAt (𝓡∂ 3) x).target := fun z hz => by
    rw [extChartAt_target, hrange]
    exact ⟨hz.1.1, hz.2⟩
  have hval : ∀ y : EuclideanHalfSpace 3, (𝓡∂ 3).symm y.val = y := (𝓡∂ 3).left_inv
  set p := c x
  have hp : p.val ∈ W := by
    show (𝓡∂ 3).symm p.val ∈ c.target ∩ c.symm ⁻¹' U
    rw [hval]
    exact ⟨c.map_source hxc, by rwa [mem_preimage, c.left_inv hxc]⟩
  have hread : ∀ {h : M → ℝ}, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U →
      ContDiffOn ℝ ∞ (h ∘ (extChartAt (𝓡∂ 3) x).symm) (W ∩ upperHalf) ∧
      ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, HasFDerivWithinAt
          (h ∘ (extChartAt (𝓡∂ 3) x).symm) L (W ∩ upperHalf) p.val ∧
        ∀ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x v = L v := fun {h} hh => by
    refine ⟨(hh.comp ((contMDiffOn_extChartAt_symm x).mono hWsub) fun z hz => hz.1.2).contDiffOn,
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h x, ?_, fun v => rfl⟩
    have h' := ((hh.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [hrange] at h'
    refine (h'.mono inter_subset_right).congr (fun z _ => ?_) ?_ <;> rfl
  obtain ⟨hF, A, hA, hAeq⟩ := hread hf
  obtain ⟨hG, B, hB, hBeq⟩ := hread hg
  have hsurj : ∀ s t : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      (p.val 0 = 0 → v 0 = 0) ∧ A v = s ∧ B v = t := fun s t => by
    obtain ⟨v, hv0, hvs, hvt⟩ := hreg s t
    exact ⟨v, fun h => hv0 ((mem_boundary_iff_chart_zero c hxc).2 h),
      (hAeq v).symm.trans hvs, (hBeq v).symm.trans hvt⟩
  -- a coordinate completing the two differentials
  obtain ⟨i, K, W', hW', hW'W, hpW', hpos, hinj⟩ : ∃ (i : Fin 3) (K : ℝ)
      (W' : Set (EuclideanSpace ℝ (Fin 3))), IsOpen W' ∧ W' ⊆ W ∧ p.val ∈ W' ∧
      (∀ q ∈ W' ∩ upperHalf, 0 ≤ q i + K ∧ (q i + K = 0 ↔ q 0 = 0)) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), v i = 0 → A v = 0 → B v = 0 → v = 0 := by
    obtain ⟨v₁, h₁, hA₁, hB₁⟩ := hsurj 1 0
    obtain ⟨v₂, h₂, hA₂, hB₂⟩ := hsurj 0 1
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℝ := A.toLinearMap.prod B.toLinearMap
    have hr : LinearMap.range L = ⊤ := by
      refine LinearMap.range_eq_top.2 fun st => ?_
      obtain ⟨v, -, hv₁, hv₂⟩ := hsurj st.1 st.2
      exact ⟨v, Prod.ext hv₁ hv₂⟩
    have hdim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
      have := L.finrank_range_add_finrank_ker
      rw [hr, finrank_top] at this
      simp at this ⊢
      omega
    obtain ⟨k, hk0, hk⟩ := finrank_eq_one_iff'.1 hdim
    have hker : ∀ v, A v = 0 → B v = 0 → ∃ r : ℝ, v = r • (k : EuclideanSpace ℝ (Fin 3)) :=
      fun v ha hb => by
        obtain ⟨r, hr⟩ := hk ⟨v, LinearMap.mem_ker.2 (Prod.ext ha hb)⟩
        exact ⟨r, (congrArg Subtype.val hr).symm⟩
    have hfin : ∀ i : Fin 3, (k : EuclideanSpace ℝ (Fin 3)) i ≠ 0 →
        ∀ v : EuclideanSpace ℝ (Fin 3), v i = 0 → A v = 0 → B v = 0 → v = 0 :=
      fun i hi v hv ha hb => by
        obtain ⟨r, rfl⟩ := hker v ha hb
        simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hi, or_false] at hv
        rw [hv, zero_smul]
    by_cases hb : p.val 0 = 0
    · refine ⟨0, 0, W, hW, subset_rfl, hp,
        fun q hq => ⟨by simpa [upperHalf] using hq.2, by simp⟩, hfin 0 fun hk0' => ?_⟩
      -- the kernel would lie in the hyperplane, on which the two differentials are bijective
      let H := LinearMap.ker (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
      have hH : Module.finrank ℝ H = 2 := by
        have h := LinearMap.finrank_range_add_finrank_ker (EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
        rw [LinearMap.range_eq_top.2 fun r => ⟨r • EuclideanSpace.single 0 1, by simp⟩,
          finrank_top] at h
        simp only [Module.finrank_self, finrank_euclideanSpace_fin] at h
        show Module.finrank ℝ H = 2
        change 1 + Module.finrank ℝ H = 3 at h
        omega
      have hLs : Function.Surjective (L.domRestrict H) := fun st => by
        obtain ⟨v, hv, hv₁, hv₂⟩ := hsurj st.1 st.2
        exact ⟨⟨v, hv hb⟩, Prod.ext hv₁ hv₂⟩
      have hLi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := L.domRestrict H) (by simp [hH])).2 hLs
      refine hk0 (Subtype.ext ?_)
      have := hLi (a₁ := (⟨k.1, hk0'⟩ : H)) (a₂ := 0) (by simp [LinearMap.mem_ker.1 k.2])
      exact (congrArg Subtype.val this : _)
    · obtain ⟨i, hi⟩ : ∃ i, (k : EuclideanSpace ℝ (Fin 3)) i ≠ 0 := by
        by_contra! h
        exact hk0 (Subtype.ext (by ext i; exact h i))
      have hp0 : 0 < p.val 0 := lt_of_le_of_ne p.2 (Ne.symm hb)
      refine ⟨i, 1 - p.val i,
        W ∩ {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0 ∧ 0 < q i + (1 - p.val i)},
        hW.inter ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).add continuous_const))),
        inter_subset_left, ⟨hp, hp0, by simp⟩, fun q hq => ⟨hq.1.2.2.le,
          iff_of_false hq.1.2.2.ne' hq.1.2.1.ne'⟩, hfin i hi⟩
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v i, A v, B v]
      map_add' := fun v w => by ext l; fin_cases l <;> simp
      map_smul' := fun r v => by ext l; fin_cases l <;> simp }
  have hDi : Function.Injective D.toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hinj v ?_ ?_ ?_
    · simpa [D] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q.ofLp 0) hv
    · simpa [D] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q.ofLp 1) hv
    · simpa [D] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q.ofLp 2) hv
  let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[q i + K, (f ∘ (extChartAt (𝓡∂ 3) x).symm) q, (g ∘ (extChartAt (𝓡∂ 3) x).symm) q]
  have hsub : W' ∩ upperHalf ⊆ W ∩ upperHalf := inter_subset_inter_left _ hW'W
  have hΦ : ContDiffOn ℝ ∞ Φ (W' ∩ upperHalf) := contDiffOn_euclidean.2 fun l => by
    fin_cases l
    · simpa [Φ] using ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.add contDiffOn_const)
    · exact (hF.mono hsub).congr fun z _ => by simp [Φ]
    · exact (hG.mono hsub).congr fun z _ => by simp [Φ]
  have hΦd : HasFDerivWithinAt Φ D (W' ∩ upperHalf) p.val :=
    (hasFDerivWithinAt_euclidean (𝕜 := ℝ)).2 fun l => by
      fin_cases l
      · have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivWithinAt
          (s := W' ∩ upperHalf) (x := p.val)).add_const K
        refine (this.congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [Φ, D]
      · refine ((hA.mono hsub).congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [Φ, D]
      · refine ((hB.mono hsub).congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun u => ?_) <;> simp [Φ, D]
  obtain ⟨e, hpe, -, he⟩ := exists_openPartialHomeomorph_halfSpace hW' hΦ hpW'
    (LinearEquiv.ofInjectiveEndo _ hDi).toContinuousLinearEquiv hΦd
    fun q hq => by simpa [Φ] using hpos q hq
  refine ⟨c.trans e, ⟨hxc, hpe⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have h : (𝓡∂ 3).symm (c y).val ∈ c.target ∩ c.symm ⁻¹' U := hW'W (he (c y) hy.2).1
    rw [hval] at h
    simpa [c.left_inv hy.1] using h.2
  · have h : (extChartAt (𝓡∂ 3) x).symm (c y).val = y :=
      (extChartAt (𝓡∂ 3) x).left_inv (by rw [extChartAt_source]; exact hy.1)
    rw [show (c.trans e) y = e (c y) from rfl, (he (c y) hy.2).2]
    simp only [Φ, Function.comp_apply, h]
    constructor <;> rfl

/-- A compact set of common zeros of two functions independent there, boundary included, has an
Euler characteristic. -/
theorem exists_hasEulerChar_pairLevel [T2Space M] [SecondCountableTopology M] (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U) (hg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g U) {C : Set M}
    (hC : C = {x | x ∈ U ∧ f x = 0 ∧ g x = 0}) (hCc : IsCompact C)
    (hreg : ∀ x ∈ C, ∀ s t : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v = (s : ℝ) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v = (t : ℝ)) :
    ∃ χ : ℤ, HasEulerChar C χ := by
  classical
  have : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨φ, hφc, hφ0, hφb⟩ : ∃ φ : M → ℝ, Continuous φ ∧ (∀ y, 0 ≤ φ y) ∧
      ∀ y, φ y = 0 ↔ y ∈ (𝓡∂ 3).boundary M := by
    rcases ((𝓡∂ 3).boundary M).eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun y => by simp [h]⟩
    · exact ⟨fun y => infDist y ((𝓡∂ 3).boundary M), continuous_infDist_pt _,
        fun y => infDist_nonneg, fun y => by
          rw [← mem_closure_iff_infDist_zero h,
            (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (n := ∞) (by simp)).closure_eq]⟩
  have hCZ : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have harc : ∀ x : C, ∃ (p₀ ρ : ℝ) (γ : ℝ → C) (O : Set M), 0 < ρ ∧ 0 ≤ p₀ ∧
      (p₀ = 0 ↔ φ x = 0) ∧ ContinuousOn γ (Icc (max 0 (p₀ - ρ)) (p₀ + ρ)) ∧
      InjOn γ (Icc (max 0 (p₀ - ρ)) (p₀ + ρ)) ∧ γ p₀ = x ∧ IsOpen O ∧
      γ '' {t | 0 ≤ t ∧ |t - p₀| < ρ} = Subtype.val ⁻¹' O ∧
      ∀ t ∈ Icc (max 0 (p₀ - ρ)) (p₀ + ρ), 0 < t → 0 < φ (γ t) := by
    intro x
    have hx := x.2
    simp only [hC] at hx
    obtain ⟨e, hxe, heU, he⟩ := exists_pairChart_halfSpace hU hf hg hx.1 (hreg x x.2)
    set p₀ := (e x).val 0
    let line : ℝ → EuclideanHalfSpace 3 := fun t => ⟨!₂[max t 0, 0, 0], by simp⟩
    have hline : Continuous line := Continuous.subtype_mk (by fun_prop) _
    have hl0 : line p₀ = e x := Subtype.ext <| by
      ext l
      fin_cases l
      · simpa [line, p₀] using (e x).2
      · simpa [line] using ((he x hxe).1.trans hx.2.1).symm
      · simpa [line] using ((he x hxe).2.trans hx.2.2).symm
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (e.open_target.preimage hline) p₀
      (show line p₀ ∈ e.target from hl0 ▸ e.map_source hxe)
    have hmem : ∀ t, |t - p₀| ≤ ρ / 2 → line t ∈ e.target := fun t ht => hball (by
      rw [mem_ball, Real.dist_eq]; linarith)
    have hzero : ∀ t, |t - p₀| ≤ ρ / 2 → e.symm (line t) ∈ C := fun t ht => by
      have h1 := e.map_target (hmem t ht)
      obtain ⟨h2, h3⟩ := he _ h1
      rw [e.right_inv (hmem t ht)] at h2 h3
      rw [hC]
      exact ⟨heU h1, by simpa [line] using h2.symm, by simpa [line] using h3.symm⟩
    let γ : ℝ → C := fun t => if h : |t - p₀| ≤ ρ / 2 then ⟨_, hzero t h⟩ else x
    have hγ : ∀ t, |t - p₀| ≤ ρ / 2 → (γ t : M) = e.symm (line t) := fun t ht => by
      simp only [γ, dif_pos ht]
    have hI : ∀ t ∈ Icc (max 0 (p₀ - ρ / 2)) (p₀ + ρ / 2), 0 ≤ t ∧ |t - p₀| ≤ ρ / 2 :=
      fun t ht => ⟨le_of_max_le_left ht.1,
        abs_le.2 ⟨by linarith [le_of_max_le_right ht.1], by linarith [ht.2]⟩⟩
    have hcoord : ∀ t, 0 ≤ t → |t - p₀| ≤ ρ / 2 →
        (e (γ t)).val 0 = t ∧ (γ t : M) ∈ e.source := fun t ht0 ht => by
      rw [hγ t ht, e.right_inv (hmem t ht)]
      exact ⟨by simp [line, ht0], e.map_target (hmem t ht)⟩
    have hx0 : |p₀ - p₀| ≤ ρ / 2 := by simp; linarith
    refine ⟨p₀, ρ / 2, γ, e.source ∩ e ⁻¹' {q | |q.val 0 - p₀| < ρ / 2}, half_pos hρ, (e x).2,
      ((mem_boundary_iff_chart_zero e hxe).symm.trans (hφb x).symm), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact IsInducing.subtypeVal.continuousOn_iff.2 ((e.continuousOn_symm.comp hline.continuousOn
        fun t ht => hmem t (hI t ht).2).congr fun t ht => hγ t (hI t ht).2)
    · intro s hs t ht hst
      rw [← (hcoord s (hI s hs).1 (hI s hs).2).1, hst, (hcoord t (hI t ht).1 (hI t ht).2).1]
    · exact Subtype.ext (by rw [hγ p₀ hx0, hl0, e.left_inv hxe])
    · have hq : Continuous fun q : EuclideanHalfSpace 3 => |q.val 0 - p₀| :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val).sub
          continuous_const).abs
      exact e.isOpen_inter_preimage (isOpen_lt hq continuous_const)
    · ext y
      constructor
      · rintro ⟨t, ⟨ht0, ht⟩, rfl⟩
        obtain ⟨h1, h2⟩ := hcoord t ht0 ht.le
        exact ⟨h2, show |(e (γ t : M)).val 0 - p₀| < ρ / 2 by rwa [h1]⟩
      · rintro ⟨hye, hy⟩
        refine ⟨(e y).val 0, ⟨(e y).2, hy⟩, Subtype.ext ?_⟩
        rw [hγ _ (le_of_lt hy), show line ((e y).val 0) = e y from Subtype.ext <| by
          have hy' := y.2
          simp only [hC] at hy'
          ext l
          fin_cases l
          · simpa [line] using (e y).2
          · simpa [line] using ((he y hye).1.trans hy'.2.1).symm
          · simpa [line] using ((he y hye).2.trans hy'.2.2).symm, e.left_inv hye]
    · intro t ht ht0
      obtain ⟨h1, h2⟩ := hcoord t ht0.le (hI t ht).2
      exact lt_of_le_of_ne (hφ0 _) fun h =>
        ht0.ne' (h1.symm.trans ((mem_boundary_iff_chart_zero e h2).1 ((hφb _).1 h.symm)))
  have hZ : OneManifoldBoundary fun y : C => φ y := by
    refine ⟨hφc.comp continuous_subtype_val, fun y => hφ0 y, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨p₀, ρ, γ, O, hρ, hp0, hiff, hγc, hγi, hγ0, hO, himg, hpos⟩ := harc x
      have hp : 0 < p₀ := lt_of_le_of_ne hp0 fun h => hx.ne' (hiff.1 h.symm)
      set r := min ρ p₀ / 2
      have hr : 0 < r := by have := lt_min hρ hp; positivity
      have hrρ : r < ρ := by have := min_le_left ρ p₀; simp only [r]; linarith
      have hrp : r < p₀ := by have := min_le_right ρ p₀; simp only [r]; linarith
      have hmaps : MapsTo (fun t => p₀ + r * t) (Icc (-1) 1) (Icc (max 0 (p₀ - ρ)) (p₀ + ρ)) :=
        fun t ht => ⟨max_le (by nlinarith [ht.1]) (by nlinarith [ht.1]), by nlinarith [ht.2]⟩
      refine ⟨fun t => γ (p₀ + r * t), hγc.comp (by fun_prop) hmaps, fun s hs t ht hst =>
        mul_left_cancel₀ hr.ne' (add_left_cancel (hγi (hmaps hs) (hmaps ht) hst)), by simpa,
        ?_, fun t ht => hpos _ (hmaps (Ioo_subset_Icc_self ht)) (by nlinarith [ht.1])⟩
      obtain ⟨O', hO', hO'eq⟩ : ∃ O', IsOpen O' ∧
          (fun t => γ (p₀ + r * t)) '' Ioo (-1) 1 = O' := by
        -- the image of a subinterval is open in the image of the interval
        refine ⟨_, ?_, rfl⟩
        have hcl : IsClosed (γ '' (Icc (max 0 (p₀ - ρ)) (p₀ + ρ) \ Ioo (p₀ - r) (p₀ + r))) :=
          ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
            (hγc.mono sdiff_subset)).isClosed
        convert (hO.preimage continuous_subtype_val).inter hcl.isOpen_compl using 1
        rw [← himg]
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨⟨p₀ + r * t, ⟨by nlinarith [ht.1], abs_lt.2 ⟨by nlinarith [ht.1],
            by nlinarith [ht.2]⟩⟩, rfl⟩, ?_⟩
          rintro ⟨s, hs, hst⟩
          obtain rfl := hγi hs.1 (hmaps (Ioo_subset_Icc_self ht)) hst
          exact hs.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        · rintro ⟨⟨s, ⟨hs0, hs⟩, rfl⟩, hnot⟩
          have hsI : s ∈ Icc (max 0 (p₀ - ρ)) (p₀ + ρ) :=
            ⟨max_le hs0 (by linarith [(abs_lt.1 hs).1]), by linarith [(abs_lt.1 hs).2]⟩
          by_cases hsr : s ∈ Ioo (p₀ - r) (p₀ + r)
          · refine ⟨(s - p₀) / r, ⟨?_, ?_⟩, congrArg γ (by field_simp; ring)⟩
            · rw [lt_div_iff₀ hr]; linarith [hsr.1]
            · rw [div_lt_iff₀ hr]; linarith [hsr.2]
          · exact absurd ⟨s, ⟨hsI, hsr⟩, rfl⟩ hnot
      exact hO'eq ▸ hO'
    · obtain ⟨p₀, ρ, γ, O, hρ, -, hiff, hγc, hγi, hγ0, hO, himg, hpos⟩ := harc x
      obtain rfl := hiff.2 hx
      have hmaps : MapsTo (fun t => ρ * t) (Icc 0 1) (Icc (max 0 (0 - ρ)) (0 + ρ)) :=
        fun t ht => ⟨max_le (by nlinarith [ht.1]) (by nlinarith [ht.1]), by nlinarith [ht.2]⟩
      refine ⟨fun t => γ (ρ * t), hγc.comp (by fun_prop) hmaps, fun s hs t ht hst =>
        mul_left_cancel₀ hρ.ne' (hγi (hmaps hs) (hmaps ht) hst), by simpa, ?_,
        fun t ht => hpos _ (hmaps (Ioc_subset_Icc_self ht)) (mul_pos hρ ht.1)⟩
      rw [show (fun t => γ (ρ * t)) '' Ico 0 1 = γ '' {t | 0 ≤ t ∧ |t - 0| < ρ} by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨ρ * t, ⟨by nlinarith [ht.1], by
            rw [sub_zero, abs_of_nonneg (by nlinarith [ht.1])]; nlinarith [ht.2]⟩, rfl⟩
        · rintro ⟨t, ⟨ht0, ht⟩, rfl⟩
          rw [sub_zero, abs_of_nonneg ht0] at ht
          exact ⟨t / ρ, ⟨div_nonneg ht0 hρ.le, (div_lt_one hρ).2 ht⟩,
            congrArg γ (by field_simp)⟩, himg]
      exact hO.preimage continuous_subtype_val
  obtain ⟨χ, hχ, -⟩ := hZ.exists_hasEulerChar
  exact ⟨χ, hχ⟩

end Canon
