import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Family
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily

/-!
# Stability of Morse functions and of their splittings

In a smooth family of functions on a closed three-manifold a lower side of a splitting of a Morse
member is one of the nearby members: the cut is kept, and a pseudo-gradient of the nearby function
is chosen equal to the old one on its zero level.

## Main results

* `IsSplittingSet.eventually_of_contMDiff`: nearby functions keep the splitting sets.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- A form positive on the image of a linear map stays positive there under small changes. -/
theorem eventually_forall_pos_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {H₀ : W →L[ℝ] W →L[ℝ] ℝ} {L : V →L[ℝ] W} (h : ∀ v, v ≠ 0 → 0 < H₀ (L v) (L v)) :
    ∀ᶠ H in 𝓝 H₀, ∀ v, v ≠ 0 → 0 < H (L v) (L v) := by
  have hc : Continuous fun q : (W →L[ℝ] W →L[ℝ] ℝ) × V => q.1 (L q.2) (L q.2) :=
    (continuous_fst.clm_apply (L.continuous.comp continuous_snd)).clm_apply
      (L.continuous.comp continuous_snd)
  refine ((isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
    (P := fun H v => 0 < H (L v) (L v)) fun v hv => (hc.tendsto (H₀, v)).eventually
      (eventually_gt_nhds (h v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)))).mono fun H hH v hv => ?_
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have := hH (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  exact pos_of_mul_pos_right (pos_of_mul_pos_right this (inv_pos.2 hn).le) (inv_pos.2 hn).le

/-- In dimension three no form is positive on one plane and negative on another. -/
theorem not_pos_of_neg_on_plane
    {H : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {L N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : ∀ v, v ≠ 0 → 0 < H (L v) (L v)) (hN : ∀ v, v ≠ 0 → H (N v) (N v) < 0) : False := by
  obtain ⟨⟨v, w⟩, hvw, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L.toLinearMap.coprod (-N.toLinearMap))
      (by simp))
  have e : L v = N w := by
    simpa [LinearMap.mem_ker, LinearMap.coprod_apply, ← sub_eq_add_neg, sub_eq_zero] using hvw
  by_cases hv : v = 0
  · have hw : w ≠ 0 := fun hw => hne (by simp [hv, hw])
    have := hN w hw
    simp [← e, hv] at this
  · have h1 := hL v hv
    rw [e] at h1
    by_cases hw : w = 0
    · simp [hw] at h1
    · exact (hN w hw).asymm h1

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {y : M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- At a critical point the second derivative is that read in any chart around it, in other linear
coordinates. -/
theorem exists_chartHessian_eq_of_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hy : y ∈ e.source) (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f y)
    (h0 : IsCriticalPoint (𝓡 n) f y) :
    ∃ T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ u v,
      chartHessian (𝓡 n) f y u v =
        fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e y) (T u) (T v) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) y
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas _ y)
  have hyc : y ∈ c.source := mem_chart_source _ y
  set ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := e ∘ c.symm
  set ψ' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := c ∘ e.symm
  have hψ0 : ψ (c y) = e y := by simp [ψ, c.left_inv hyc]
  have hψ : ContDiffAt ℝ ∞ ψ (c y) := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
    (contMDiffAt_of_mem_maximalAtlas he (by rwa [c.left_inv hyc]))
    (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hyc)))
  have hψ' : ContDiffAt ℝ ∞ ψ' (ψ (c y)) := by
    rw [hψ0]
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas hc (by rwa [e.left_inv hy]))
      (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)))
  have hnear : ∀ᶠ z in 𝓝 (c y), z ∈ c.target ∧ c.symm z ∈ e.source :=
    (c.open_target.eventually_mem (c.map_source hyc)).and
      ((c.continuousAt_symm (c.map_source hyc)).eventually
        (e.open_source.eventually_mem (by rwa [c.left_inv hyc])))
  have hid : ψ' ∘ ψ =ᶠ[𝓝 (c y)] id := hnear.mono fun z hz => by
    simp [ψ, ψ', e.left_inv hz.2, c.right_inv hz.1]
  have hinj : Injective (fderiv ℝ ψ (c y)) := by
    have := fderiv_comp (c y) (hψ'.differentiableAt (by simp)) (hψ.differentiableAt (by simp))
    rw [hid.fderiv_eq, fderiv_id] at this
    exact Function.LeftInverse.injective (g := fderiv ℝ ψ' (ψ (c y))) fun v =>
      (DFunLike.congr_fun this v).symm
  refine ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ (c y))
    (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2
      (LinearMap.surjective_of_injective (f := (fderiv ℝ ψ (c y)).toLinearMap) hinj)),
    fun u v => ?_⟩
  have hge : ContDiffAt ℝ 2 (f ∘ e.symm) (ψ (c y)) := by
    rw [hψ0]
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ (by rwa [e.left_inv hy])
      ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)).of_le
        (WithTop.coe_le_coe.2 le_top)))
  have hd0 : fderiv ℝ (f ∘ e.symm) (ψ (c y)) = 0 := by
    rw [hψ0]
    simpa using (isCriticalPoint_iff_fderiv_extend_eq_zero he hy
      BoundarylessManifold.isInteriorPoint hf).1 h0
  have hev : f ∘ (extChartAt (𝓡 n) y).symm =ᶠ[𝓝 (c y)] (f ∘ e.symm) ∘ ψ :=
    hnear.mono fun z hz => by simp [ψ, c, extChartAt, e.left_inv hz.2]
  rw [chartHessian, show extChartAt (𝓡 n) y y = c y by simp [c, extChartAt],
    hev.fderiv.fderiv_eq,
    fderiv_fderiv_comp_apply hge (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hd0, hψ0]
  simp only [ContinuousLinearEquiv.coeFn_ofBijective]

end Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : ℝ → M → ℝ} {t₀ : ℝ}

/-- Near a point the second derivatives at critical points of the members are those read in its
chart, in other linear coordinates. -/
theorem eventually_exists_chartHessian_eq
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {x : M} :
    ∀ᶠ z : ℝ × M in 𝓝 (t₀, x), IsCriticalPoint (𝓡 3) (F z.1) z.2 →
      ∃ T : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ u v,
        chartHessian (𝓡 3) (F z.1) z.2 u v =
          fderiv ℝ (fderiv ℝ (F z.1 ∘ (extChartAt (𝓡 3) x).symm))
            (extChartAt (𝓡 3) x z.2) (T u) (T v) := by
  set χ := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hext : ∀ (g : M → ℝ) (z : M),
      fderiv ℝ (fderiv ℝ (g ∘ (extChartAt (𝓡 3) x).symm)) (extChartAt (𝓡 3) x z) =
        fderiv ℝ (fderiv ℝ (g ∘ χ.symm)) (χ z) := fun g z => by simp [χ, extChartAt]
  refine (continuousAt_snd.eventually
    (χ.open_source.eventually_mem (mem_chart_source _ x))).mono fun z hz hc => ?_
  rw [hext]
  exact exists_chartHessian_eq_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (chart_mem_atlas _ x)) hz
    ((contMDiff_member hF z.1).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hc

/-- The critical points of nearby functions near a critical point of a Morse function are low
exactly when it is. -/
theorem eventually_isLowCritical_iff
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hf : IsMorseFunction (𝓡 3) (F t₀)) {x : M} (hx : IsCriticalPoint (𝓡 3) (F t₀) x) :
    ∀ᶠ z in 𝓝 (t₀, x), IsCriticalPoint (𝓡 3) (F z.1) z.2 →
      (IsLowCritical (F z.1) z.2 ↔ IsLowCritical (F t₀) x) := by
  obtain ⟨i, -, hi, -, A, hA⟩ := hf.exists_isNormalChart hx
  have hlow := isLowCritical_iff_le_one hx hi hA
  have hlim := (tendsto_fderiv_chart_family hF
    (BoundarylessManifold.isInteriorPoint (x := x)) t₀).2
  have hchart := eventually_exists_chartHessian_eq hF (t₀ := t₀) (x := x)
  rcases le_or_gt i 1 with h1 | h1
  · obtain ⟨-, L, hL⟩ := hlow.2 h1
    filter_upwards [hchart, hlim.eventually (eventually_forall_pos_apply hL)] with z hz hpos hc
    obtain ⟨T, hT⟩ := hz hc
    refine iff_of_true ⟨hc, (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).comp L, fun v hv => ?_⟩
      (hlow.2 h1)
    simpa [hT] using hpos v hv
  · let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    set N := (A.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp P
    have hN : ∀ v, v ≠ 0 → 0 < (-chartHessian (𝓡 3) (F t₀) x) (N v) (N v) := fun v hv => by
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra! e
        exact hv (by ext l; fin_cases l <;> simp [e.1, e.2])
      have e0 : morseSign i (0 : Fin 3) = -1 := by simp [morseSign]; omega
      have e1 : morseSign i (1 : Fin 3) = -1 := by simp [morseSign]; omega
      simp only [FunLike.coe_neg, Pi.neg_apply, hA]
      simp [N, morseForm, Fin.sum_univ_three, P, e0, e1]
      rcases hne with h | h <;>
        nlinarith [mul_self_pos.2 h, sq_nonneg (v 0), sq_nonneg (v 1)]
    filter_upwards [hchart, hlim.neg.eventually (eventually_forall_pos_apply hN)] with z hz hneg hc
    obtain ⟨T, hT⟩ := hz hc
    refine iff_of_false (fun hl => ?_) fun hl => h1.not_ge (hlow.1 hl)
    obtain ⟨-, L, hL⟩ := hl
    exact not_pos_of_neg_on_plane (L := (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] _).comp L)
      (fun v hv => by simpa [hT] using hL v hv) fun v hv => by simpa using hneg v hv

variable [T2Space M] [CompactSpace M]

/-- The functions near a Morse function in a smooth family keep its splitting sets. -/
theorem IsSplittingSet.eventually_of_contMDiff
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry F))
    (hf : IsMorseFunction (𝓡 3) (F t₀)) {U : Set M} (hU : IsSplittingSet (F t₀) U) :
    ∀ᶠ t in 𝓝 t₀, IsSplittingSet (F t) U := by
  obtain ⟨X, h, hs, rfl⟩ := hU
  have hrate : Continuous fun q : ℝ × M => differential (𝓡 3) 𝓘(ℝ, ℝ) (F q.1) q.2 (X q.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
      ((contMDiff_tangentMap_family (g := F) hF).continuous.comp
        (continuous_fst.prodMk (hs.pseudoGradient.contMDiff_field.continuous.comp continuous_snd)))
  have hLc : IsClosed {x | h x = 0} := isClosed_eq hs.cut.contMDiff.continuous continuous_const
  have hlevel : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ {x | h x = 0},
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) x (X x) :=
    hLc.isCompact.eventually_forall_of_forall_eventually
      (P := fun t x => 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) x (X x)) fun x hx =>
      (hrate.tendsto (t₀, x)).eventually (eventually_gt_nhds (hs.pseudoGradient.pos x fun hc =>
        hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero x hc) hx))
  have hsides : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ (univ : Set M), IsCriticalPoint (𝓡 3) (F t) p →
      (h p < 0 ↔ IsLowCritical (F t) p) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t p => IsCriticalPoint (𝓡 3) (F t) p → (h p < 0 ↔ IsLowCritical (F t) p))
      fun x _ => ?_
    by_cases hx : IsCriticalPoint (𝓡 3) (F t₀) x
    · have hsign : ∀ᶠ z : ℝ × M in 𝓝 (t₀, x), (h z.2 < 0 ↔ h x < 0) := by
        refine continuousAt_snd.eventually (p := fun y => h y < 0 ↔ h x < 0) ?_
        have hc := hs.cut.contMDiff.continuous.tendsto x
        rcases (hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero x hx)).lt_or_gt
          with hl | hl
        · exact (hc.eventually (eventually_lt_nhds hl)).mono fun y hy => iff_of_true hy hl
        · exact (hc.eventually (eventually_gt_nhds hl)).mono fun y hy =>
            iff_of_false hy.asymm hl.asymm
      filter_upwards [hsign, eventually_isLowCritical_iff hF hf hx] with z h1 h2 hc
      rw [h1, hs.neg_iff x hx, h2 hc]
    · exact (eventually_not_isCriticalPoint hF BoundarylessManifold.isInteriorPoint hx).mono
        fun z hz hc => absurd hc hz
  filter_upwards [eventually_isMorseFunction hF hf, hlevel, hsides] with t hfm hpos hside
  have hcont : Continuous fun x => differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) x (X x) :=
    hrate.comp (continuous_const.prodMk continuous_id)
  obtain ⟨i, e, he, hdis, hdisL⟩ := hfm.exists_normalCharts hLc fun p hp hpL => by
    have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) p (X p) = 0 := DFunLike.congr_fun hp.2 (X p)
    exact (hpos p hpL).ne' h0
  have : Finite {p // IsCriticalPoint (𝓡 3) (F t) p} :=
    hfm.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨Z, hZ, hZX, -⟩ := exists_linearField hfm.1 (fun q => (he q).2.1) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1}) (fun q => isClosed_singleton)
    (fun q => singleton_subset_iff.2 (he q).2.1.mem_source) (fun q => rfl) hdisL X fun x₀ hx₀ => by
      by_cases hL : h x₀ = 0
      · exact ⟨{y | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (F t) y (X y)},
          (isOpen_lt continuous_const hcont).mem_nhds (hpos x₀ hL), fun y => X y,
          hs.pseudoGradient.contMDiff_field.contMDiffOn, fun y hy => ⟨fun _ => hy, fun _ => rfl⟩⟩
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hfm.1 hx₀
        exact ⟨_, inter_mem hW (hLc.isOpen_compl.mem_nhds hL), V, hV.mono inter_subset_left,
          fun y hy => ⟨fun _ => hVp y hy.1, fun hyL => absurd hyL hy.2⟩⟩
  exact ⟨Z, h, ⟨hZ, ⟨hs.cut.contMDiff, fun x hx => (hs.cut.pos x hx).trans_eq (by rw [hZX hx])⟩,
    fun p hp => hside p (mem_univ p) hp⟩, rfl⟩

end Canon

end
