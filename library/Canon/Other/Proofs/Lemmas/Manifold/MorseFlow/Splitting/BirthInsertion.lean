import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthCritical

/-!
# A splitting with a birth inserted

A pseudo-gradient of the function without critical points, blended in the chart with the field of
the model, is one of the function with the birth. If the cut of a splitting is the height itself in
the chart, the height with the birth cuts the new splitting; if the chart lies on the side of
equal signs, the old cut does.

## Main results

* `IsBirth.exists_pseudoGradient`: the blended field;
* `IsBirth.exists_isSplitting_of_ne`: different signs;
* `IsBirth.exists_isSplitting_of_eq`: equal signs.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {G G' h : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 3)} {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M Space}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Functions that agree near a point have the same differential there. -/
theorem differential_congr {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g)
    (v : EuclideanSpace ℝ (Fin 3)) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) f x v = differential (𝓡 3) 𝓘(ℝ, ℝ) g x v := by
  have := hfg.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))
  exact DFunLike.congr_fun this v

namespace IsBirth

variable (hb : IsBirth G G' s s' a c ψ)
include hb

omit [T2Space M] in
/-- The model field raises both functions in the chart where they differ from critical points. -/
theorem exists_modelField (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') :
    ∃ V : M → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ψ.source ∧
      (∀ x ∈ ψ.source, ¬IsCriticalPoint (𝓡 3) G' x →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G' x (V x)) ∧
      (∀ x ∈ ψ.source, IsCriticalPoint (𝓡 3) G' x → V x = 0) := by
  obtain ⟨V, hV, hVd⟩ := exists_chartField hb.mem_atlas (contDiff_field s s')
  refine ⟨V, hV, fun x hx hc => ?_, fun x hx hc => ?_⟩
  · rw [(hVd x hx).2 G' (hG'.mdifferentiableAt (by simp))]
    have hev : G' ∘ ψ.symm =ᶠ[𝓝 (ψ x)] fun y => a * height s s' 0 y + c :=
      (ψ.open_target.eventually_mem (ψ.map_source hx)).mono fun y hy => by
        simp [hb.eq_height _ (ψ.map_target hy), ψ.right_inv hy]
    have hd : DifferentiableAt ℝ (height s s' 0) (ψ x) :=
      (contDiff_height s s' 0).differentiable (by simp) _
    rw [hev.fderiv_eq, fderiv_fun_add (hd.const_mul a) (differentiableAt_const c),
      fderiv_const_mul hd]
    simp only [fderiv_fun_const, Pi.zero_apply, add_zero, smul_apply, smul_eq_mul]
    rw [hb.isCriticalPoint_iff hG' hx, not_or] at hc
    exact mul_pos hb.scale_pos
      (fderiv_height_field_pos hb.sq hb.sq' (left_mem_Icc.2 zero_le_one) hc.1 hc.2)
  · have h0 : field s s' (ψ x) = 0 := by
      rcases (hb.isCriticalPoint_iff hG' hx).1 hc with e | e <;> rw [e] <;>
        ext i <;> fin_cases i <;> simp [field, axisPoint]
    have h := MorseDynamics.mfderiv_symm_differential hb.mem_atlas hx (V x)
    rw [(hVd x hx).1, h0, map_zero] at h
    exact h.symm

/-- A pseudo-gradient of the function without critical points becomes one of the function with
the birth, unchanged outside the chart, and still raising the first outside a smaller ball. -/
theorem exists_pseudoGradient (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hX : IsPseudoGradient G X) :
    ∃ Y, IsPseudoGradient G' Y ∧ (∀ x ∉ ψ.source, Y x = X x) ∧
      ∀ x ∈ ψ.source, x ∉ ψ.symm '' closedBall 0 46 →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x (Y x) := by
  classical
  obtain ⟨V, hV, hVpos, hV0⟩ := hb.exists_modelField hG'
  let b : ContDiffBump (0 : Space) := ⟨47, 100, by norm_num, by norm_num⟩
  set χ : M → ℝ := ψ.source.indicator fun x => b (ψ x)
  set K := ψ.symm '' closedBall 0 100
  have hKt : closedBall (0 : Space) 100 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hKt)).isClosed
  have hKs : K ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hKt hy)
  have hsupp : tsupport χ ⊆ K := closure_minimal (fun x hx => by
    have hxs : x ∈ ψ.source := mem_of_indicator_ne_zero hx
    simp only [χ, Function.mem_support, indicator_of_mem hxs] at hx
    refine ⟨ψ x, ?_, ψ.left_inv hxs⟩
    have := b.support_eq ▸ (Function.mem_support.2 hx : ψ x ∈ Function.support b)
    exact ball_subset_closedBall this) hK
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ := contMDiff_of_tsupport fun x hx => by
    have hxs := hKs (hsupp hx)
    refine ((b.contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hb.mem_atlas hxs))).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_source.mem_nhds hxs] with y hy
    simp [χ, indicator_of_mem hy]
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    by_cases hx : x ∈ ψ.source
    · simp only [χ, indicator_of_mem hx]
      exact ⟨b.nonneg, b.le_one⟩
    · simp [χ, indicator_of_notMem hx]
  set Y : M → EuclideanSpace ℝ (Fin 3) := fun x => (1 - χ x) • X x + χ x • V x
  have hold : ∀ x ∈ ψ.source, x ∉ ψ.symm '' closedBall 0 46 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x (X x) ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x (V x) := by
    intro x hx hx46
    have hnc := hb.not_isCriticalPoint hG hx
    refine ⟨hX.pos x hnc, ?_⟩
    rw [← differential_congr (hb.eventuallyEq hx46)]
    exact hVpos x hx fun hc => hnc ((isCriticalPoint_iff_of_eventuallyEq
      (hb.eventuallyEq hx46)).1 hc)
  have hYG : ∀ x ∈ ψ.source, x ∉ ψ.symm '' closedBall 0 46 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x (Y x) := fun x hx hx46 => by
    simp only [Y, map_add, map_smul]
    exact convex_Ioi (0 : ℝ) (hold x hx hx46).1 (hold x hx hx46).2
      (sub_nonneg.2 (hχ01 x).2) (hχ01 x).1 (sub_add_cancel 1 _)
  have hout : ∀ x ∉ ψ.source, Y x = X x := fun x hx => by
    simp [Y, χ, indicator_of_notMem hx]
  have hone : ∀ x ∈ ψ.symm '' closedBall 0 46, χ x = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hyt : y ∈ ψ.target :=
      hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)
    simp only [χ, indicator_of_mem (ψ.map_target hyt), ψ.right_inv hyt]
    exact b.one_of_mem_closedBall (closedBall_subset_closedBall (by norm_num [b]) hy)
  refine ⟨Y, ⟨?_, fun p hp => ?_, fun x hx => ?_⟩, hout, hYG⟩
  · exact ((contMDiff_const (c := (1 : ℝ))).sub hχ).smul_section hX.contMDiff_field
      |>.add_section
      (ContMDiffOn.smul_section_of_tsupport hχ.contMDiffOn ψ.open_source (hsupp.trans hKs) hV)
  · by_cases hps : p ∈ ψ.source
    · have h1 : p ∈ ψ.symm '' closedBall 0 46 := by
        rcases (hb.isCriticalPoint_iff hG' hps).1 hp with e | e <;>
          refine ⟨ψ p, ?_, ψ.left_inv hps⟩ <;> rw [e, mem_closedBall_zero_iff] <;>
          simp [axisPoint, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Y, hone p h1, hV0 p hps hp]
    · rw [hout p hps]
      have hev : G' =ᶠ[𝓝 p] G := hb.eventuallyEq fun ⟨y, hy, hyp⟩ => hps (hyp ▸ ψ.map_target
        (hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))
      exact hX.eq_zero p ((isCriticalPoint_iff_of_eventuallyEq hev).1 hp)
  · by_cases h46 : x ∈ ψ.symm '' closedBall 0 46
    · have hxs : x ∈ ψ.source := by
        obtain ⟨y, hy, rfl⟩ := h46
        exact ψ.map_target (hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy))
      simp only [Y, hone x h46, sub_self, zero_smul, zero_add, one_smul]
      exact hVpos x hxs hx
    · rw [differential_congr (hb.eventuallyEq h46)]
      by_cases hxs : x ∈ ψ.source
      · exact hYG x hxs h46
      · rw [hout x hxs]
        exact hX.pos x fun hc => hx ((isCriticalPoint_iff_of_eventuallyEq
          (hb.eventuallyEq h46)).2 hc)

/-- With different signs, and the old cut the height in the chart, adding the birth to the cut
gives a splitting. -/
theorem exists_isSplitting_of_ne (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hs : IsSplitting G X h) (hss : s ≠ s')
    (hlevel : ∀ x ∈ ψ.source, h x = G x - c) :
    ∃ Y, IsSplitting G' Y fun x => h x + (G' x - G x) := by
  obtain ⟨Y, hY, hout, hYG⟩ := hb.exists_pseudoGradient hG hG' hs.pseudoGradient
  set k : M → ℝ := fun x => h x + (G' x - G x)
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hs.cut.contMDiff.add (hG'.sub hG)
  have hin : ∀ x ∈ ψ.source, k =ᶠ[𝓝 x] fun y => G' y - c := fun x hx => by
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy
    simp only [k, hlevel y hy]; ring
  have hout' : ∀ x ∉ ψ.source, k =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [hb.eventuallyEq (x := x) fun ⟨y, hy, hyx⟩ => hx (hyx ▸ ψ.map_target
      (hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy)))] with y hy
    simp [k, hy]
  have hsum : s + s' = 0 := by
    rcases sq_eq_one_iff.1 hb.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 hb.sq' with rfl | rfl <;>
      first | exact absurd rfl hss | norm_num
  have hval : ∀ u : ℝ, u ^ 2 = 1 → k (ψ.symm (axisPoint u)) = -(2 / 3) * u * a := fun u hu => by
    have ht := hb.axisPoint_mem_target hu
    rw [(hin _ (ψ.map_target ht)).self_of_nhds]
    simp only
    rw [hb.eq_height _ (ψ.map_target ht),
      ψ.right_inv ht, height, coeff, cutoff_eq_one (by
        simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu])]
    simp [axisPoint]
    linear_combination (u * a / 3) * hu
  refine ⟨Y, hY, ⟨hk, fun x hx => ?_⟩, fun p hp => ?_⟩
  · by_cases hxs : x ∈ ψ.source
    · have hc : ¬IsCriticalPoint (𝓡 3) G' x := fun hc => by
        have e : x = ψ.symm (ψ x) := (ψ.left_inv hxs).symm
        rcases (hb.isCriticalPoint_iff hG' hxs).1 hc with h1 | h1 <;> rw [e, h1] at hx
        · rw [hval 1 (one_pow 2)] at hx; linarith [hb.scale_pos]
        · rw [hval (-1) (by norm_num)] at hx; linarith [hb.scale_pos]
      have e : differential (𝓡 3) 𝓘(ℝ, ℝ) k x (Y x) = differential (𝓡 3) 𝓘(ℝ, ℝ) G' x (Y x) := by
        rw [differential_congr (hin x hxs)]
        exact DFunLike.congr_fun ((((hG'.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.sub
          (hasMFDerivAt_const c x)).mfderiv).trans (sub_zero _)) (Y x)
      rw [e]
      exact hY.pos x hc
    · rw [differential_congr (hout' x hxs), hout x hxs]
      exact hs.cut.pos x ((hout' x hxs).self_of_nhds ▸ hx)
  · rcases hb.eq_or_of_isCriticalPoint hG' hp with rfl | rfl | ⟨hps, hev, hc⟩
    · rw [hval 1 (one_pow 2), hb.isLowCritical_iff hG' (one_pow 2)]
      exact iff_of_true (by linarith [hb.scale_pos]) (by linarith)
    · rw [hval (-1) (by norm_num), hb.isLowCritical_iff hG' (by norm_num)]
      exact iff_of_false (by linarith [hb.scale_pos]) (by linarith)
    · rw [(hout' p hps).self_of_nhds, hs.neg_iff p hc]
      simp only [IsLowCritical, chartHessian_congr hev, hp, hc]

/-- With equal signs, and the chart on their side of the cut, the old cut still is one. -/
theorem exists_isSplitting_of_eq (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G') (hs : IsSplitting G X h) (hss : s = s')
    (hside : ∀ x ∈ ψ.source, s * h x < 0) : ∃ Y, IsSplitting G' Y h := by
  obtain ⟨Y, hY, hout, -⟩ := hb.exists_pseudoGradient hG hG' hs.pseudoGradient
  refine ⟨Y, hY, ⟨hs.cut.contMDiff, fun x hx => ?_⟩, fun p hp => ?_⟩
  · have hxs : x ∉ ψ.source := fun hxs => by
      have := hside x hxs
      rw [hx, mul_zero] at this
      exact lt_irrefl _ this
    rw [hout x hxs]
    exact hs.cut.pos x hx
  · subst hss
    have hnew : ∀ u : ℝ, u ^ 2 = 1 →
        (h (ψ.symm (axisPoint u)) < 0 ↔ IsLowCritical G' (ψ.symm (axisPoint u))) := fun u hu => by
      have := hside _ (ψ.map_target (hb.axisPoint_mem_target hu))
      rw [hb.isLowCritical_iff hG' hu]
      rcases sq_eq_one_iff.1 hu with rfl | rfl <;> rcases sq_eq_one_iff.1 hb.sq with rfl | rfl
      exacts [iff_of_true (by linarith) (by norm_num), iff_of_false (by linarith) (by norm_num),
        iff_of_true (by linarith) (by norm_num), iff_of_false (by linarith) (by norm_num)]
    rcases hb.eq_or_of_isCriticalPoint hG' hp with rfl | rfl | ⟨hps, hev, hc⟩
    · exact hnew 1 (one_pow 2)
    · exact hnew (-1) (by norm_num)
    · rw [hs.neg_iff p hc]
      simp only [IsLowCritical, chartHessian_congr hev, hp, hc]

end IsBirth

end Canon
