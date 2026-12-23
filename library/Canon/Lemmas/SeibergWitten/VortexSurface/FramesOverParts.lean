/-
Estimates for the linearised Seiberg-Witten equations on parts of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationParts

/-!
# Estimates on parts of the manifold

The linearised Seiberg-Witten equations on the product of the line with a closed three-manifold `Y`
are an operator of order one. So lower bounds for variations with support in two parts of `Y` give
one for all variations, if one of the two constants is small. The frames need to agree on the first
part only.

## Main results

* `SeibergWitten.VortexSurface.exists_pathMean_le_of_parts`
* `SeibergWitten.VortexSurface.exists_pathMean_le_of_coupled_parts`: the same for equations that are
  coupled to other ones on the first part.
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {O : Set Y} {y : Y}

variable (he he') in
/-- Frames and fields that agree over an open set. -/
private theorem isSameOn_of_eq (hO : IsOpen O)
    (h : ∀ y ∈ O, u' y = u y ∧ ∀ k, e' k y = e k y) : IsSameOn he he' u u' 0 0 O where
  isOpen := hO
  frame_eq y hy k := ((h y hy).2 k).symm
  direction_eq y hy := by
    have h1 : he.toBasisAt (mem_univ y) = he'.toBasisAt (mem_univ y) :=
      Module.Basis.eq_of_apply_eq fun k => by
        rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, (h y hy).2]
    have h2 (k : Fin 3) : he.coeff k y (u y) = he'.coeff k y (u' y) := by
      rw [(h y hy).1, he.coeff_apply_of_mem (mem_univ y), he'.coeff_apply_of_mem (mem_univ y), h1]
    simp only [direction, h2]
  field_eq _ _ := rfl

/-- The linearised equations for two frames that agree over an open set. -/
private theorem pathHessian_congr (h : IsSameOn he he' u u' 0 0 O) (hy : y ∈ O) (s t : ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) :
    pathHessian he u s A φ V t y = pathHessian he' u' s A φ V t y := by
  have h1 : SeibergWitten.linearizationAt he u y = SeibergWitten.linearizationAt he' u' y := by
    funext ψ a
    refine LinearMap.ext fun J => ?_
    change linearizationSymbol he u y ψ a J = linearizationSymbol he' u' y ψ a J
    refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_) <;>
      simp only [linearizationSymbol, linearizationSpinor, linearizationForm,
        linearizationFunction, frameDivergence, h.dirac_eq hy, h.direction_eq y hy,
        h.structureFunction_eq hy]
  have h2 : sliceTerm u 0 he y = sliceTerm u' 0 he' y := by
    rw [sliceTerm, sliceTerm, h1]
  simp only [pathHessian, h2, h.direction_eq y hy, pathDeriv, frameDeriv, h.frame_eq y hy]

/-- The norms for two frames that agree over an open set. -/
private theorem pathMean_congr [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (h : IsSameOn he he' u u' 0 0 O) {W : Type*} [NormedAddCommGroup W] {f : ℝ → Y → W}
    (hf : ∀ t, ∀ y ∉ O, f t y = 0) : pathMean e f = pathMean e' f := by
  have h1 (μ : Measure Y) := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := volume.prod μ) (s := univ ×ˢ O) (f := fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) fun p hp => by
      rw [hf p.1 p.2 fun h => hp ⟨mem_univ _, h⟩, norm_zero, zero_pow two_ne_zero]
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  rw [pathMean, pathMean, ← h1, ← h1, ← Measure.prod_restrict, ← Measure.prod_restrict,
    h.restrict_eq subset_rfl]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The gradient of a function that is constant near a point. -/
private theorem pathGradient_eq_zero {q : Y → ℝ} {c : ℝ} (h : ∀ᶠ x in 𝓝 y, q x = c) (t : ℝ) :
    pathGradient e (fun _ => q) t y = 0 := by
  have h1 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), q p.2 = c := (continuous_snd.tendsto (t, y)).eventually h
  rw [pathGradient, pathDeriv_congr (f := fun _ => q) (g := fun _ _ => c) h1]
  simp [pathDeriv, frameDeriv_fun_const]

/-- The linearised equations and a function on `Y`. -/
private theorem pathHessian_smul_fun {q : Y → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    {U : ℝ → Y → SpinorPair} {Ω : Set (ℝ × Y)} (hU : IsTestField Ω U) (s : ℝ)
    (A φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) :
    pathHessian he u s A φ (fun t y => q y • U t y) t y =
      q y • pathHessian he u s A φ U t y +
        pathSymbol s (pathGradient e (fun _ => q) t y) (U t y) :=
  pathHessian_smul (f := fun _ => q) ((hq.comp contMDiff_snd).mdifferentiableAt (by simp))
    (hU.1.mdifferentiableAt (by simp))

/-- Two functions for the parts of the manifold. -/
private theorem exists_cutoffs [T2Space Y] [CompactSpace Y] {B₁ B₂ : Set Y} (hB₁ : IsCompact B₁)
    (h₁₂ : B₁ ⊆ interior B₂) : ∃ χ ψ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ y, |χ y| ≤ 1 ∧ |ψ y| ≤ 1) ∧ (∀ y ∉ B₂, χ y = 0) ∧
      (∀ᶠ y in 𝓝ˢ B₁, ψ y = 0) ∧
      ∀ y, (∀ᶠ x in 𝓝 y, χ x = 1) ∨ ∀ᶠ x in 𝓝 y, ψ x = 1 := by
  obtain ⟨V, hV, h1V, hV2⟩ := exists_compact_between hB₁ isOpen_interior h₁₂
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3)
    hV.isClosed hV2
  obtain ⟨η, hη1, hη0, hη⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3)
    hB₁.isClosed h1V
  refine ⟨χ, fun y => 1 - η y, χ.contMDiff, contMDiff_const.sub η.contMDiff, fun y => ⟨?_, ?_⟩,
    hχ0, hη1.mono fun y hy => sub_eq_zero.2 hy.symm, fun y => ?_⟩
  · exact abs_le.2 ⟨by linarith [(hχ y).1], (hχ y).2⟩
  · exact abs_le.2 ⟨by linarith [(hη y).2], by linarith [(hη y).1]⟩
  · by_cases hy : y ∈ V
    · exact .inl (eventually_nhdsSet_iff_forall.1 hχ1 y hy)
    · exact .inr ((hV.isClosed.isOpen_compl.eventually_mem hy).mono fun x hx =>
        (congrArg (1 - ·) (hη0 x hx)).trans (sub_zero 1))

/-- Gradients of smooth functions on `Y` are bounded. -/
private theorem exists_norm_pathGradient_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : Y → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) :
    ∃ C, ∀ t y, ‖pathGradient e (fun _ => q) t y‖ ≤ C := by
  have h1 : Continuous fun y => pathGradient e (fun _ => q) 0 y :=
    continuous_finsetSum _ fun k _ => ((contMDiff_pathDeriv he (f := fun _ => q)
      (hq.comp contMDiff_snd) (unit k)).continuous.comp (Continuous.prodMk_right 0)).smul
        continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨C, fun t y => (Eq.le ?_).trans (hC y (mem_univ y))⟩
  simp [pathGradient, pathDeriv]

/-- The inequality of the theorem below. -/
private theorem add_le_of_le {C E K₁ K₂ a b : ℝ} (hC : 1 ≤ C) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hD : 8 * C ^ 2 * (K₁ + 1) * K₂ ≤ 1)
    (h1 : a ≤ K₁ * (E + C * b)) (h2 : b ≤ K₂ * (E + C * a)) :
    a + b ≤ 8 * C ^ 2 * (K₁ + 1) * E := by
  have hC0 := zero_le_one.trans hC
  have h3 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have h4 : E + C * a ≤ C * (E + a) := by nlinarith
  have h5 : 0 ≤ K₁ * (K₂ * C ^ 2) := by positivity
  have h6 : K₂ ≤ K₂ * C ^ 2 := le_mul_of_one_le_right hK₂ h3
  have h7 : K₂ * C ≤ K₂ * C ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hC two_ne_zero) hK₂
  have h8 : b ≤ (E + a) / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hK₂, mul_nonneg hK₂ hC0]
  have h9 : K₁ * (C * b) ≤ (E + a) / 8 := by
    have h10 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 hK₂))
      (mul_nonneg hK₁ hC0)
    have h11 : K₁ * (K₂ * C ^ 2) ≤ 1 / 8 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h11 (add_nonneg hE ha)]
  have h12 : 0 ≤ (K₁ + 1) * E := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h12]

/-- **Estimates for coupled equations on parts** of the manifold give one everywhere. The further
unknowns `i` have the size `ν i`, they add the fields `F i U` to the equation, and the values of
their own equations have the size `μ i U`. They see `U` over `B₁` only. Over `O` the frame is that
of the first estimate. -/
theorem exists_pathMean_le_of_coupled_parts {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) {O B₁ B₂ : Set Y} (hO : IsOpen O) (hB₁ : IsCompact B₁)
    (h₁₂ : B₁ ⊆ interior B₂) (hB₂ : IsCompact B₂) (h₂O : B₂ ⊆ O) : ∃ D > 0,
      ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        {u' : (y : Y) → TangentSpace (𝓡 3) y} (A φ : ℝ → Y → ℍ[ℝ])
        (T : ℝ → Y → SpinorPair →L[ℝ] SpinorPair) (K₁ K₂ : ℝ) {ι : Type*} {ν : ι → ℝ}
        {μ : ι → (ℝ → Y → SpinorPair) → ℝ} {F : ι → (ℝ → Y → SpinorPair) → ℝ → Y → SpinorPair},
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u' x ≠ 0) →
      (∀ y ∈ O, u' y = u y ∧ ∀ k, e' k y = e k y) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
        (fun p : ℝ × Y => T p.1 p.2) →
      (∀ i, 0 ≤ ν i ∧ ∀ U, 0 ≤ μ i U ∧ IsTestField (univ ×ˢ B₁) (F i U)) →
      (∀ i U U', (∀ t, ∀ y ∈ B₁, U t y = U' t y) → F i U = F i U' ∧ μ i U = μ i U') →
      0 ≤ K₁ → 0 ≤ K₂ → D * (K₁ + 1) * K₂ ≤ 1 →
      (∀ i U, IsTestField (univ ×ˢ B₂) U → ν i + pathMean e U ≤ K₁ * (μ i U + pathMean e
        fun t y => pathHessian he u (-1) A φ U t y + T t y (U t y) + F i U t y)) →
      (∀ U, IsTestField (univ ×ˢ B₁ᶜ) U → pathMean e' U ≤ K₂ * pathMean e'
        fun t y => pathHessian he' u' (-1) A φ U t y + T t y (U t y)) →
      ∀ i U, IsTestField univ U → ν i + pathMean e' U ≤ D * (K₁ + 1) * (μ i U + pathMean e'
        fun t y => pathHessian he' u' (-1) A φ U t y + T t y (U t y) + F i U t y) := by
  obtain ⟨χ, ψ, hχs, hψs, h01, hχ0, hψ0, hor⟩ := exists_cutoffs hB₁ h₁₂
  obtain ⟨C₁, hC₁⟩ := exists_norm_pathGradient_le he hχs
  obtain ⟨C₂, hC₂⟩ := exists_norm_pathGradient_le he hψs
  set C := max 1 (max C₁ C₂)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hχo (y : Y) (hy : y ∉ B₂) : ∀ᶠ x in 𝓝 y, χ x = 0 :=
    (hB₂.isClosed.isOpen_compl.eventually_mem hy).mono hχ0
  have hψo (y : Y) (hy : y ∉ B₂) : ∀ᶠ x in 𝓝 y, ψ x = 1 :=
    (hor y).resolve_left fun h => zero_ne_one ((hχ0 y hy).symm.trans h.self_of_nhds)
  have hψ1 (y : Y) (hy : y ∈ B₁) : ψ y = 0 :=
    (eventually_nhdsSet_iff_forall.1 hψ0 y hy).self_of_nhds
  have hχ1 (y : Y) (hy : y ∈ B₁) : χ y = 1 := ((hor y).resolve_right fun h =>
    zero_ne_one ((hψ1 y hy).symm.trans h.self_of_nhds)).self_of_nhds
  refine ⟨8 * C ^ 2, by positivity, fun {e'} he' {u'} A φ T K₁ K₂ {ι ν μ F} hu' hu0' heq hA hφ hT
    hν hF hK₁ hK₂ hD hb₁ hb₂ i U hU => ?_⟩
  have hs := isSameOn_of_eq he he' hO heq
  have hgrad {q : Y → ℝ} {c : ℝ} (hq : ∀ t y, ‖pathGradient e (fun _ => q) t y‖ ≤ C)
      (hqo : ∀ y ∉ B₂, ∀ᶠ x in 𝓝 y, q x = c) (t : ℝ) (y : Y) :
      ‖pathGradient e' (fun _ => q) t y‖ ≤ C := by
    by_cases hy : y ∈ B₂
    · have h1 : pathGradient e' (fun _ => q) t y = pathGradient e (fun _ => q) t y := by
        simp only [pathGradient, pathDeriv, frameDeriv, hs.frame_eq y (h₂O hy)]
      exact (congrArg _ h1).trans_le (hq t y)
    · rw [pathGradient_eq_zero (hqo y hy), norm_zero]
      exact zero_le_one.trans hC1
  have hFs := (hν i).2 U
  have hE : IsTestField univ fun t y =>
      pathHessian he' u' (-1) A φ U t y + T t y (U t y) + F i U t y := by
    have h1 := IsTestField.pathHessian (he := he') hu' hu0' hA hφ hU (-1)
    have h2 : HasCompactSupport fun p : ℝ × Y => T p.1 p.2 (U p.1 p.2) :=
      hU.2.1.mono fun p hp h => hp (by simp only [h, map_zero])
    exact ⟨(h1.1.add (hT.clm_apply hU.1)).add hFs.2.1, (h1.2.1.add h2).add hFs.2.2.1, subset_univ _⟩
  have hL {q r : Y → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hq1 : ∀ y, |q y| ≤ 1)
      (hr : IsTestField univ fun t y => r y • U t y)
      (hqg : ∀ t y, ‖pathGradient e' (fun _ => q) t y‖ ≤ C)
      (hqr : ∀ y, (∀ᶠ x in 𝓝 y, q x = 1) ∨ r y = 1) :
      pathMean e' (fun t y => pathHessian he' u' (-1) A φ (fun t y => q y • U t y) t y +
        T t y (q y • U t y) + q y • F i U t y) ≤
        1 * pathMean e' (fun t y => pathHessian he' u' (-1) A φ U t y + T t y (U t y) + F i U t y) +
          C * pathMean e' fun t y => r y • U t y := by
    refine hE.pathMean_le_add he' hr zero_le_one (zero_le_one.trans hC1) fun t y => ?_
    have h1 (a b c d : SpinorPair) : q y • a + d + q y • b + q y • c = q y • (a + b + c) + d := by
      rw [smul_add, smul_add]
      abel
    rw [pathHessian_smul_fun hq hU, map_smul, h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hq1 y) (norm_nonneg _)
    · rw [norm_pathSymbol (.inr rfl)]
      rcases hqr y with h1 | h1
      · rw [pathGradient_eq_zero h1, norm_zero, zero_mul]
        exact mul_nonneg (zero_le_one.trans hC1) (norm_nonneg _)
      · rw [h1, one_smul]
        exact mul_le_mul_of_nonneg_right (hqg t y) (norm_nonneg _)
  have hχU : IsTestField (univ ×ˢ B₂) fun t y => χ y • U t y :=
    hU.smul_of_tsupport (q := fun _ => χ) (hχs.comp contMDiff_snd) (closure_minimal
      (fun p hp => ⟨mem_univ _, by_contra fun h => hp (hχ0 p.2 h)⟩)
      (isClosed_univ.prod hB₂.isClosed))
  have hψU : IsTestField (univ ×ˢ B₁ᶜ) fun t y => ψ y • U t y :=
    hU.smul_of_tsupport (q := fun _ => ψ) (hψs.comp contMDiff_snd) fun p hp => ⟨mem_univ _,
      fun h => notMem_tsupport_iff_eventuallyEq.2 ((continuous_snd.tendsto p).eventually
        (eventually_nhdsSet_iff_forall.1 hψ0 p.2 h)) hp⟩
  have hχU' : IsTestField univ fun t y => χ y • U t y := ⟨hχU.1, hχU.2.1, subset_univ _⟩
  have hψU' : IsTestField univ fun t y => ψ y • U t y := ⟨hψU.1, hψU.2.1, subset_univ _⟩
  have hF0 (t : ℝ) (y : Y) (hy : y ∉ B₁) : F i U t y = 0 := by
    by_contra h
    exact hy (hFs.2.2.2 (subset_tsupport (fun p : ℝ × Y => F i U p.1 p.2) (a := (t, y)) h)).2
  have h1 := hL hχs (fun y => (h01 y).1) hψU' (hgrad (fun t y => (hC₁ t y).trans
    ((le_max_left _ _).trans (le_max_right _ _))) hχo) fun y => (hor y).imp_right (·.self_of_nhds)
  have h2 := hL hψs (fun y => (h01 y).2) hχU' (hgrad (fun t y => (hC₂ t y).trans
    ((le_max_right _ _).trans (le_max_right _ _))) hψo) fun y =>
      (hor y).symm.imp_right (·.self_of_nhds)
  have hzero {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y) (t : ℝ) (y : Y) (hy : y ∉ O) :
      pathHessian he u (-1) A φ (fun t y => χ y • U t y) t y = 0 := by
    have hy' := fun h => hy (h₂O h)
    rw [pathHessian_smul_fun hχs hU, hχ0 y hy', zero_smul, zero_add, ← norm_eq_zero,
      norm_pathSymbol (.inr rfl), pathGradient_eq_zero (hχo y hy'), norm_zero, zero_mul]
  have h3 : pathHessian he u (-1) A φ (fun t y => χ y • U t y) =
      pathHessian he' u' (-1) A φ fun t y => χ y • U t y := by
    funext t y
    by_cases hy : y ∈ O
    · exact pathHessian_congr hs hy _ _ _ _ _
    · rw [hzero he u t y hy, hzero he' u' t y hy]
  have h4 := hb₁ i _ hχU
  obtain ⟨h5, h6⟩ := hF i (fun t y => χ y • U t y) U fun t y hy => by
    simp only [hχ1 y hy, one_smul]
  have h7 (t : ℝ) (y : Y) : χ y • F i U t y = F i U t y ∧ ψ y • F i U t y = 0 := by
    by_cases hy : y ∈ B₁
    · rw [hχ1 y hy, hψ1 y hy, one_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    · rw [hF0 t y hy, smul_zero, smul_zero]
      exact ⟨rfl, rfl⟩
  simp only [h7, add_zero] at h1 h2
  rw [h3, h5, h6, pathMean_congr hs fun t y hy => by rw [hχ0 y fun h => hy (h₂O h), zero_smul],
    pathMean_congr hs fun t y hy => by
      rw [hzero he' u' t y hy, hχ0 y fun h => hy (h₂O h), zero_smul, map_zero,
        hF0 t y fun h => hy (h₂O (interior_subset (h₁₂ h))), add_zero, add_zero]] at h4
  have h8 := hb₂ _ hψU
  have h9 := hχU'.pathMean_le_add he' hψU' zero_le_one zero_le_one (F := U) fun t y => by
    rcases hor y with h | h
    · rw [h.self_of_nhds, one_smul, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · rw [h.self_of_nhds, one_smul, one_mul, one_mul]
      exact le_add_of_nonneg_left (by positivity)
  rw [one_mul, one_mul] at h9
  rw [one_mul] at h1 h2
  have h10 := (hν i).1
  have h11 := hFs.1
  have h12 := add_le_of_le hC1 (add_nonneg h11 (pathMean_nonneg (e := e') fun t y =>
    pathHessian he' u' (-1) A φ U t y + T t y (U t y) + F i U t y))
    (add_nonneg h10 (pathMean_nonneg (e := e') fun t y => χ y • U t y)) hK₁ hK₂ hD
    (h4.trans (mul_le_mul_of_nonneg_left ((add_le_add_right h1 _).trans_eq (add_assoc _ _ _).symm)
      hK₁)) (h8.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add (le_add_of_nonneg_left h11)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h10) (zero_le_one.trans hC1)))) hK₂))
  linarith

/-- **Estimates on parts** of the manifold give one everywhere. Over `O` the frame is that
of the first estimate. -/
theorem exists_pathMean_le_of_parts {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) {O B₁ B₂ : Set Y} (hO : IsOpen O) (hB₁ : IsCompact B₁)
    (h₁₂ : B₁ ⊆ interior B₂) (hB₂ : IsCompact B₂) (h₂O : B₂ ⊆ O) : ∃ D > 0,
      ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        {u' : (y : Y) → TangentSpace (𝓡 3) y} (A φ : ℝ → Y → ℍ[ℝ]) (K₁ K₂ : ℝ),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y)) → (∀ x, u' x ≠ 0) →
      (∀ y ∈ O, u' y = u y ∧ ∀ k, e' k y = e k y) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      0 ≤ K₁ → 0 ≤ K₂ → D * (K₁ + 1) * K₂ ≤ 1 →
      (∀ U, IsTestField (univ ×ˢ B₂) U →
        pathMean e U ≤ K₁ * pathMean e (pathHessian he u (-1) A φ U)) →
      (∀ U, IsTestField (univ ×ˢ B₁ᶜ) U →
        pathMean e' U ≤ K₂ * pathMean e' (pathHessian he' u' (-1) A φ U)) →
      ∀ U, IsTestField univ U →
        pathMean e' U ≤ D * (K₁ + 1) * pathMean e' (pathHessian he' u' (-1) A φ U) := by
  obtain ⟨D, hD, h⟩ := exists_pathMean_le_of_coupled_parts he u hO hB₁ h₁₂ hB₂ h₂O
  refine ⟨D, hD, fun {e'} he' {u'} A φ K₁ K₂ hu' hu0' heq hA hφ hK₁ hK₂ hD hb₁ hb₂ U hU => ?_⟩
  have h1 := @h e' he' u' A φ 0 K₁ K₂ Unit 0 0 0 hu' hu0' heq hA hφ contMDiff_const (fun _ =>
    ⟨le_rfl, fun _ => ⟨le_rfl, contMDiff_const, .zero, by simp [tsupport]⟩⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩) hK₁ hK₂ hD
  simp only [Pi.zero_apply, _root_.zero_apply, add_zero, zero_add] at h1
  exact h1 (fun _ => hb₁) hb₂ () U hU

end SeibergWitten.VortexSurface
