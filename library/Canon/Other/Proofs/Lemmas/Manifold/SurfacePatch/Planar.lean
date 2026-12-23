import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.OfTangentField
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Region
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Regions with edge inside a patch

The edge of a region that lies inside one patch is a smooth closed curve of the plane in the
coordinates of the patch: the field along it with the region on a fixed side has a closed orbit
running through all of it. A closed plane curve bounds a disc, and that disc is the region, unless
the surface has a compact piece without edge.

## Main results

* `IsRegion.exists_isLoop`: the edge in coordinates is a loop.
* `IsRegion.isClosedDisc_of_range`: the region is a closed disc.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon

namespace IsPlaneEmbedding

variable {θ : ℂ → ℂ}

/-- The inverse of a plane embedding is smooth on its range. -/
lemma contDiffAt_invFun (hθ : IsPlaneEmbedding θ) (z : ℂ) :
    ContDiffAt ℝ ∞ (invFun θ) (θ z) := by
  obtain ⟨G, hG, hGθ⟩ := exists_contDiffAt_leftInverse hθ.contDiff.contDiffAt
    (hθ.injective_fderiv z)
  refine hG.congr_of_eventuallyEq ?_
  rw [← map_nhds_of_injective_fderiv hθ.contDiff.contDiffAt (hθ.injective_fderiv z)]
  exact eventually_map.2 (hGθ.mono fun y hy => by rw [hy, leftInverse_invFun hθ.injective y])

lemma isOpen_range (hθ : IsPlaneEmbedding θ) : IsOpen (range θ) :=
  hθ.isOpenMap.isOpen_range

/-- The inverse of a plane embedding as coordinates on its range. -/
def coordinates (hθ : IsPlaneEmbedding θ) : OpenPartialHomeomorph ℂ (ℝ × ℝ) :=
  (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hθ.contDiff.continuous
      hθ.injective hθ.isOpenMap).toOpenPartialHomeomorph.symm.trans'
    Complex.equivRealProdCLM.toHomeomorph.toOpenPartialHomeomorph (by simp)

lemma coordinates_source (hθ : IsPlaneEmbedding θ) : hθ.coordinates.source = range θ := by
  simp [coordinates]

lemma coordinates_apply (hθ : IsPlaneEmbedding θ) {y : ℂ} (hy : y ∈ range θ) :
    hθ.coordinates y = ((invFun θ y).re, (invFun θ y).im) := by
  obtain ⟨z, rfl⟩ := hy
  rw [leftInverse_invFun hθ.injective z]
  change Complex.equivRealProdCLM
    ((Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hθ.contDiff.continuous
      hθ.injective hθ.isOpenMap).toOpenPartialHomeomorph.symm (θ z)) = _
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

lemma coordinates_symm_apply (hθ : IsPlaneEmbedding θ) (p : ℝ × ℝ) :
    hθ.coordinates.symm p = θ (Complex.equivRealProdCLM.symm p) := by
  simp [coordinates, OpenPartialHomeomorph.trans']

lemma contDiffAt_invFun_im (hθ : IsPlaneEmbedding θ) {y : ℂ} (hy : y ∈ range θ) :
    ContDiffAt ℝ ∞ (fun w => (invFun θ w).im) y := by
  obtain ⟨z, rfl⟩ := hy
  exact Complex.imCLM.contDiff.contDiffAt.comp _ (hθ.contDiffAt_invFun z)

/-- The height in the coordinates has derivative different from zero. -/
lemma fderiv_invFun_im_ne_zero (hθ : IsPlaneEmbedding θ) {y : ℂ} (hy : y ∈ range θ) :
    fderiv ℝ (fun w => (invFun θ w).im) y ≠ 0 := by
  obtain ⟨z, rfl⟩ := hy
  intro h
  have h1 : HasFDerivAt ((fun w => (invFun θ w).im) ∘ θ) ((0 : ℂ →L[ℝ] ℝ).comp (fderiv ℝ θ z)) z :=
    (h ▸ ((hθ.contDiffAt_invFun_im (mem_range_self z)).differentiableAt
      (by simp)).hasFDerivAt).comp z (hθ.contDiff.differentiable (by simp) z).hasFDerivAt
  have h2 : (fun w => (invFun θ w).im) ∘ θ = fun w : ℂ => w.im :=
    funext fun w => by simp [leftInverse_invFun hθ.injective w]
  rw [h2] at h1
  simpa using DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.unique h1) Complex.I

end IsPlaneEmbedding

/-- If one function is non-negative where another is, near a common regular zero, then its
derivative there is a positive multiple of the derivative of the other. -/
lemma exists_pos_smul_fderiv_of_nonneg_imp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {y : E} (hf : HasFDerivAt f f' y)
    (hg : HasFDerivAt g g' y) (hf0 : f y = 0) (hg0 : g y = 0)
    (h : ∀ᶠ z in 𝓝 y, 0 ≤ f z → 0 ≤ g z) (hf' : f' ≠ 0) (hg' : g' ≠ 0) :
    ∃ c > (0 : ℝ), g' = c • f' := by
  have hpos : ∀ v, 0 < f' v → 0 ≤ g' v := fun v hv => by
    have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hfd : HasDerivAt (fun t : ℝ => f (y + t • v)) (f' v) 0 :=
      hf.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hgd : HasDerivAt (fun t : ℝ => g (y + t • v)) (g' v) 0 :=
      hg.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hgd).mono_left hle) ?_
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f (y + t • v) → 0 ≤ g (y + t • v) :=
      ((hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (by simpa using h))
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hfd).mono_left hle).eventually
      (eventually_gt_nhds hv), hev, self_mem_nhdsWithin] with t ht hfg (ht0 : 0 < t)
    rw [slope_def_field] at ht ⊢
    simp only [sub_zero, zero_smul, add_zero, hf0, hg0] at ht ⊢
    exact div_nonneg (hfg ((div_pos_iff_of_pos_right ht0).1 ht).le) ht0.le
  obtain ⟨v₀, hv₀⟩ : ∃ v, f' v = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, f' v ≠ 0 := by
      by_contra! hz
      exact hf' (ContinuousLinearMap.ext hz)
    exact ⟨(f' v)⁻¹ • v, by simp [hv]⟩
  have hker : ∀ v, f' v = 0 → 0 ≤ g' v := fun v hv => by
    have hlim : Tendsto (fun s : ℝ => g' v + s * g' v₀) (𝓝[>] 0) (𝓝 (g' v)) := by
      simpa using (((continuous_id.mul continuous_const).const_add (g' v)).tendsto
        (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simpa using hpos (v + s • v₀) (by simp [hv, hv₀, hs])
  have heq : g' = g' v₀ • f' := ContinuousLinearMap.ext fun v => by
    have h1 := hker (v - f' v • v₀) (by simp [hv₀])
    have h2 := hker (-(v - f' v • v₀)) (by simp [hv₀])
    simp only [map_neg, map_sub, map_smul, smul_eq_mul] at h1 h2
    simp only [smul_apply, smul_eq_mul]
    linarith
  exact ⟨g' v₀, (hpos v₀ (by simp [hv₀])).lt_of_ne fun h0 => hg' (by rw [heq, ← h0, zero_smul]),
    heq⟩

/-- A form on the plane turned into a vector that it kills. -/
def kernelVector : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).smulRight Complex.I -
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).smulRight 1

lemma kernelVector_apply (ℓ : ℂ →L[ℝ] ℝ) :
    kernelVector ℓ = ℓ 1 • Complex.I - ℓ Complex.I • (1 : ℂ) := rfl

lemma apply_kernelVector (ℓ : ℂ →L[ℝ] ℝ) : ℓ (kernelVector ℓ) = 0 := by
  rw [kernelVector_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm,
    sub_self]

lemma kernelVector_ne_zero {ℓ : ℂ →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) : kernelVector ℓ ≠ 0 := fun h => by
  have h1 : ℓ 1 = 0 := by simpa [kernelVector_apply] using congrArg Complex.im h
  have h2 : ℓ Complex.I = 0 := by simpa [kernelVector_apply] using congrArg Complex.re h
  exact hℓ (ContinuousLinearMap.ext fun v => by
    rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp [Complex.re_add_im], map_add, map_smul,
      map_smul, h1, h2]
    simp)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S Ω C : Set V}

namespace IsRegion

variable (h : IsRegion S Ω C) (φ : SurfacePatch S)
include h

/-- In the coordinates of a patch around the edge, the region is a half plane at each edge
point. -/
lemma exists_planeEmbedding {x : ℂ} (hx : x ∈ φ ⁻¹' C) :
    ∃ θ : ℂ → ℂ, IsPlaneEmbedding θ ∧ θ 0 = x ∧
      ∀ z, (φ (θ z) ∈ Ω ↔ 0 ≤ z.im) ∧ (φ (θ z) ∈ C ↔ z.im = 0) := by
  obtain ⟨ψ, hψ0, hψ⟩ := h.exists_patch _ hx
  obtain ⟨ε, hε, χ, hχ, hχ0, -, hχN, hχc⟩ :=
    ψ.exists_shrink (φ.range_mem_nhdsWithin (hψ0 ▸ mem_range_self x))
  have hmem : ∀ z, ψ (χ z) ∈ range φ := fun z => hχN (mem_image_of_mem _ (mem_range_self z))
  have hev : ∀ z, ∀ᶠ y in 𝓝 z, (ψ.comp hχ) y ∈ range φ := fun z => Eventually.of_forall hmem
  have happ : ∀ z, φ (φ.inv (ψ (χ z))) = ψ (χ z) := fun z => φ.apply_inv (hmem z)
  refine ⟨φ.inv ∘ ψ.comp hχ,
    ⟨contDiff_iff_contDiffAt.2 fun z =>
        φ.contDiffAt_inv_comp (ψ.comp hχ).contDiff.contDiffAt (hev z),
      fun a b hab => (ψ.comp hχ).injective (by simpa [happ] using congrArg φ hab),
      fun z => φ.injective_fderiv_inv_comp (ψ.comp hχ).contDiff.contDiffAt (hev z)
        ((ψ.comp hχ).injective_fderiv z)⟩,
    by simp [hχ0, hψ0, φ.inv_apply], fun z => ?_⟩
  obtain ⟨c, hc, hcz⟩ := hχc z
  simp only [comp_apply, SurfacePatch.comp_apply, happ]
  rw [(hψ _).1, (hψ _).2, hcz]
  simp [hc, hc.ne', mul_nonneg_iff_of_pos_left]

/-- The edge of a region inside a patch is a loop in the coordinates of the patch. -/
theorem exists_isLoop (hC : C ⊆ range φ) : ∃ c : ℝ → ℂ,
    PlaneCurves.IsLoop c ∧ range c = φ ⁻¹' C := by
  classical
  set C' := φ ⁻¹' C with hC'
  have himage : φ.inv '' C = C' := Subset.antisymm
    (by rintro _ ⟨x, hx, rfl⟩; rwa [hC', mem_preimage, φ.apply_inv (hC hx)])
    fun z hz => ⟨φ z, hz, φ.inv_apply z⟩
  have hcpt : IsCompact C' :=
    himage ▸ h.isCompact_boundary.image_of_continuousOn (φ.continuousOn_inv.mono hC)
  have hconn : IsConnected C' :=
    himage ▸ h.isConnected_boundary.image _ (φ.continuousOn_inv.mono hC)
  choose θ hθ hθ0 hθΩ using fun x : C' => h.exists_planeEmbedding φ x.2
  let g : C' → ℂ → ℝ := fun x w => (invFun (θ x) w).im
  have hg : ∀ x y, y ∈ range (θ x) → (φ y ∈ Ω ↔ 0 ≤ g x y) ∧ (φ y ∈ C ↔ g x y = 0) := by
    rintro x _ ⟨z, rfl⟩
    simpa [g, leftInverse_invFun (hθ x).injective z] using hθΩ x z
  -- the derivatives of two heights at a common edge point point the same way
  have hsign : ∀ x x' y, y ∈ range (θ x) → y ∈ range (θ x') → y ∈ C' →
      ∃ c > (0 : ℝ), fderiv ℝ (g x') y = c • fderiv ℝ (g x) y := fun x x' y hy hy' hyC =>
    exists_pos_smul_fderiv_of_nonneg_imp
      (((hθ x).contDiffAt_invFun_im hy).differentiableAt (by simp)).hasFDerivAt
      (((hθ x').contDiffAt_invFun_im hy').differentiableAt (by simp)).hasFDerivAt
      ((hg x y hy).2.1 hyC) ((hg x' y hy').2.1 hyC)
      (eventually_of_mem (inter_mem ((hθ x).isOpen_range.mem_nhds hy)
        ((hθ x').isOpen_range.mem_nhds hy')) fun w hw h0 =>
          (hg x' w hw.2).1.1 ((hg x w hw.1).1.2 h0))
      ((hθ x).fderiv_invFun_im_ne_zero hy) ((hθ x').fderiv_invFun_im_ne_zero hy')
  have hball : ∀ x : C', ∃ ε > (0 : ℝ), closedBall (x : ℂ) ε ⊆ range (θ x) := fun x =>
    nhds_basis_closedBall.mem_iff.1 ((hθ x).isOpen_range.mem_nhds ⟨0, hθ0 x⟩)
  choose ε hε hεθ using hball
  let β : ∀ x : C', ContDiffBump (x : ℂ) := fun x =>
    ⟨ε x / 2, ε x, half_pos (hε x), half_lt_self (hε x)⟩
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun x : C' => ball (x : ℂ) (ε x))
    (fun _ => isOpen_ball) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hε _)⟩
  have hrange : ∀ x y, β x y ≠ 0 → y ∈ range (θ x) := fun x y hy =>
    hεθ x (ball_subset_closedBall ((β x).support_eq ▸ mem_support.2 hy))
  -- a field along the edge
  let W : ℂ → ℂ := fun y => ∑ x ∈ t, β x y • kernelVector (fderiv ℝ (g x) y)
  have hW : ContDiff ℝ ∞ W := ContDiff.sum fun x _ => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ closedBall (x : ℂ) (ε x)
    · exact (β x).contDiffAt.smul (kernelVector.contDiff.contDiffAt.comp y
        (((hθ x).contDiffAt_invFun_im (hεθ x hy)).fderiv_right le_rfl))
    · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(β x).tsupport_eq ▸ isClosed_closedBall.isOpen_compl.mem_nhds hy] with w hw
      have hw' : w ∉ support (β x) := fun h => hw (subset_tsupport _ h)
      simp [notMem_support.1 hw']
  have hWs : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact
      (t.isCompact_biUnion fun x _ => isCompact_closedBall (x : ℂ) (ε x)) fun y hy => by
      obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mem_support.1 hy)
      exact mem_biUnion hx (ball_subset_closedBall
        ((β x).support_eq ▸ mem_support.2 fun h0 => hne (by simp [h0])))
  have htangent : ∀ x y, y ∈ range (θ x) → y ∈ C' → fderiv ℝ (g x) y (W y) = 0 :=
    fun x y hy hyC => by
    simp only [W, map_sum]
    refine Finset.sum_eq_zero fun x' _ => ?_
    by_cases h0 : β x' y = 0
    · simp [h0]
    · obtain ⟨c, -, hc⟩ := hsign x' x y (hrange x' y h0) hy hyC
      rw [map_smul, hc, smul_apply, apply_kernelVector, smul_zero, smul_zero]
  have hne : ∀ y ∈ C', W y ≠ 0 := fun y hy => by
    obtain ⟨x₀, hx₀, hyx⟩ := mem_iUnion₂.1 (ht hy)
    have hy₀ : y ∈ range (θ x₀) := hεθ x₀ (ball_subset_closedBall hyx)
    have hco : ∀ x, ∃ a : ℝ, 0 ≤ a ∧ (x = x₀ → 0 < a) ∧ β x y • kernelVector (fderiv ℝ (g x) y) =
        a • kernelVector (fderiv ℝ (g x₀) y) := fun x => by
      by_cases h0 : β x y = 0
      · exact ⟨0, le_rfl, fun hx => absurd h0 (hx ▸ ((β x₀).pos_of_mem_ball hyx).ne'), by simp [h0]⟩
      · obtain ⟨c, hc, e⟩ := hsign x₀ x y hy₀ (hrange x y h0) hy
        have hb : 0 < β x y := (β x).nonneg.lt_of_ne (Ne.symm h0)
        exact ⟨β x y * c, (mul_pos hb hc).le, fun _ => mul_pos hb hc, by rw [e,
          map_smul, smul_smul]⟩
    choose a ha hapos hae using hco
    show ∑ x ∈ t, β x y • kernelVector (fderiv ℝ (g x) y) ≠ 0
    rw [Finset.sum_congr rfl fun x _ => hae x, ← Finset.sum_smul]
    exact smul_ne_zero (Finset.sum_pos' (fun x _ => ha x) ⟨x₀, hx₀, hapos x₀ rfl⟩).ne'
      (kernelVector_ne_zero ((hθ x₀).fderiv_invFun_im_ne_zero hy₀))
  have hchart : ∀ x : C', IsTangentChart W C' (hθ x).coordinates := fun x =>
    { contDiffOn := fun y hy => by
        rw [(hθ x).coordinates_source] at hy
        have h1 : ContDiffAt ℝ ∞ (fun w => ((invFun (θ x) w).re, (invFun (θ x) w).im)) y := by
          obtain ⟨z, rfl⟩ := hy
          exact (Complex.reCLM.contDiff.contDiffAt.comp _ ((hθ x).contDiffAt_invFun z)).prodMk
            ((hθ x).contDiffAt_invFun_im (mem_range_self z))
        exact (h1.congr_of_eventuallyEq (eventually_of_mem ((hθ x).isOpen_range.mem_nhds hy)
          fun w hw => (hθ x).coordinates_apply hw)).contDiffWithinAt
      contDiffOn_symm :=
        ((hθ x).contDiff.comp Complex.equivRealProdCLM.symm.contDiff).contDiffOn.congr
          fun p _ => (hθ x).coordinates_symm_apply p
      mem_iff := fun y hy => by
        rw [(hθ x).coordinates_source] at hy
        rw [(hθ x).coordinates_apply hy]
        exact (hg x y hy).2
      tangent := fun y hy hyC => by
        rw [(hθ x).coordinates_source] at hy
        have he : (fun w => ((hθ x).coordinates w).2) =ᶠ[𝓝 y] g x :=
          eventually_of_mem ((hθ x).isOpen_range.mem_nhds hy)
            fun w hw => by simp [(hθ x).coordinates_apply hw, g]
        have hd : DifferentiableAt ℝ (hθ x).coordinates y := by
          obtain ⟨z, rfl⟩ := hy
          exact (((Complex.reCLM.contDiff.contDiffAt.comp _ ((hθ x).contDiffAt_invFun z)).prodMk
            ((hθ x).contDiffAt_invFun_im (mem_range_self z))).congr_of_eventuallyEq
              (eventually_of_mem ((hθ x).isOpen_range.mem_nhds (mem_range_self z))
                fun w hw => (hθ x).coordinates_apply hw)).differentiableAt (by simp)
        have h2 := he.fderiv_eq (𝕜 := ℝ)
        rw [fderiv.snd hd] at h2
        rw [show (fderiv ℝ (hθ x).coordinates y (W y)).2 = fderiv ℝ (g x) y (W y) by rw [← h2]; rfl]
        exact htangent x y hy hyC }
  have hmem_source : ∀ y (hy : y ∈ C'), y ∈ (hθ ⟨y, hy⟩).coordinates.source := fun y hy => by
    rw [(hθ _).coordinates_source]
    exact ⟨0, hθ0 _⟩
  obtain ⟨B, hB⟩ := hWs.exists_bound_of_continuous hW.continuous
  obtain ⟨K, hK⟩ := (hW.of_le (by simp) : ContDiff ℝ 1 W).lipschitzWith_of_hasCompactSupport hWs
    one_ne_zero
  choose γ hγ0 hγ using exists_integralCurve hK
    (L := ⟨B, (norm_nonneg _).trans (hB 0)⟩) (fun x => hB x)
  have hsm : ∀ p, ContDiff ℝ ∞ (γ p) := fun p => contDiff_integralCurve hW (hγ p)
  have hmem : ∀ p ∈ C', ∀ s, γ p s ∈ C' := fun p hp => by
    have hop : IsOpen {s | γ p s ∈ C'} := isOpen_iff_mem_nhds.2 fun s hs =>
      (hchart ⟨_, hs⟩).eventually_mem hW hK (hγ p) (hmem_source _ hs) hs
    exact eq_univ_iff_forall.1 (IsClopen.eq_univ
      ⟨hcpt.isClosed.preimage (hsm p).continuous, hop⟩ ⟨0, show γ p 0 ∈ C' by rwa [hγ0]⟩)
  have hopen : ∀ p ∈ C', ∀ s, ∀ U ∈ 𝓝 s, γ p '' U ∈ 𝓝[C'] γ p s := fun p hp s U hU =>
    (hchart ⟨_, hmem p hp s⟩).image_mem_nhdsWithin (hγ p) (hsm p) (hmem p hp)
      (hmem_source _ _) (hne _ (hmem p hp s)) hU
  obtain ⟨p, hp⟩ := hconn.nonempty
  -- one orbit is the whole edge
  have hall : range (γ p) = C' := by
    have := isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
    refine Subset.antisymm (range_subset_iff.2 (hmem p hp)) fun y hy => ?_
    have hclopen : IsClopen (Subtype.val ⁻¹' range (γ p) : Set C') := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_),
        isOpen_iff_mem_nhds.2 ?_⟩
      · refine mem_of_superset (preimage_coe_mem_nhds_subtype.2
          (hγ0 q ▸ hopen _ q.2 0 univ univ_mem)) ?_
        rintro r ⟨s, -, hs⟩ ⟨u, hu⟩
        refine hq ⟨u - s, ?_⟩
        have := congrFun (integralCurve_unique hK (hγ q) (δ := fun v => γ p (v + (u - s)))
          (fun v => (hγ p _).comp_add_const v (u - s)) (t₀ := s) (by rw [hs, add_sub_cancel, hu])) 0
        simpa [hγ0] using this.symm
      · rintro q ⟨s, hs⟩
        exact preimage_coe_mem_nhds_subtype.2 (mem_of_superset (hs ▸ hopen p hp s univ univ_mem)
          (image_subset_range _ _))
    exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨⟨p, hp⟩, 0, hγ0 p⟩) ⟨y, hy⟩
  have hper : ∃ c, c ≠ 0 ∧ Periodic (γ p) c := by
    by_contra! hnp
    let f : ℝ ≃ C' := Equiv.ofBijective (fun s => ⟨γ p s, hmem p hp s⟩)
      ⟨fun a b hab => (eq_of_sub_eq_zero (by_contra fun hne => hnp _ hne
          (periodic_integralCurve hK (hγ p) (congrArg Subtype.val hab)))).symm,
        fun q => (hall.symm.subset q.2).imp fun _ hs => Subtype.ext hs⟩
    have hfo : IsOpenMap f := fun U hU => isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨s, hs, rfl⟩
      refine mem_of_superset (preimage_coe_mem_nhds_subtype.2 (hopen p hp s U (hU.mem_nhds hs))) ?_
      rintro q ⟨u, hu, e⟩
      exact ⟨u, hu, Subtype.ext e⟩
    have := isCompact_iff_compactSpace.1 hcpt
    exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ)
      (f.toHomeomorphOfContinuousOpen ((hsm p).continuous.subtype_mk _) hfo).symm.compactSpace
  obtain ⟨T, hT, hTper, hTall⟩ := exists_least_period (hγ p 0)
    (by rw [hγ0]; exact hne p hp) hper
  have hd : ∀ s, HasDerivAt (fun u => γ p (T * u)) (T • W (γ p (T * s))) s := fun s =>
    (hγ p (T * s)).scomp s (by simpa using (hasDerivAt_id s).const_mul T)
  refine ⟨fun s => γ p (T * s), ⟨(hsm p).comp (contDiff_const.mul contDiff_id),
    fun s => by simp only [mul_add, mul_one]; exact hTper _,
    fun s u e => ?_, fun s => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hTall _ (periodic_integralCurve hK (hγ p) e)
    exact ⟨k, mul_left_cancel₀ hT.ne' (by rw [mul_add]; linarith)⟩
  · rw [(hd s).deriv]
    exact smul_ne_zero hT.ne' (hne _ (hmem p hp _))
  · rw [← hall]
    exact (Homeomorph.mulLeft₀ T hT.ne').surjective.range_comp (γ p)

/-- **A region with edge inside a patch is a closed disc**, in a surface without a compact piece
that has no edge. -/
theorem isClosedDisc_of_range (hC : C ⊆ range φ)
    (hopen : ∀ K ⊆ S, IsCompact K → K.Nonempty → ∃ x ∈ K, K ∉ 𝓝[S] x) :
    IsClosedDisc S Ω C := by
  obtain ⟨c, hc, hrc⟩ := h.exists_isLoop φ hC
  obtain ⟨T, -, hT⟩ := hc.exists_motion_image_sphere
  have hTf : IsPlaneEmbedding (T.toFun 1) := IsPlaneEmbedding.of_leftInverse
    (g := T.invFun 1) (T.contMDiff_toFun_apply 1).contDiff
    (fun z => (T.contMDiff_invFun_apply 1).contDiff.differentiable (by simp) _) (T.left_inv 1)
  set ψ := φ.comp hTf
  have hψC : ψ '' sphere 0 1 = C := by
    rw [show (ψ : ℂ → V) = φ ∘ T.toFun 1 from rfl, image_comp, hT, hrc,
      image_preimage_eq_of_subset hC]
  have hmem : ∀ z, ψ z ∈ C ↔ ‖z‖ = 1 := fun z => by
    rw [← hψC, ψ.injective.mem_set_image, mem_sphere_zero_iff_norm]
  set A : Set ℂ := (closedBall 0 1)ᶜ
  have hA : IsPreconnected A := by
    have e : A = (fun p : ℝ × ℝ => p.1 * Complex.exp (p.2 * Complex.I)) '' (Ioi 1 ×ˢ univ) := by
      ext z
      constructor
      · intro hz
        exact ⟨(‖z‖, z.arg), ⟨by simpa [A] using hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      · rintro ⟨⟨r, t⟩, ⟨hr : 1 < r, -⟩, rfl⟩
        simpa [A, abs_of_pos (one_pos.trans hr)] using hr
    rw [e]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
  have side : ∀ B : Set ℂ, IsPreconnected B → (∀ z ∈ B, ‖z‖ ≠ 1) →
      ψ '' B ⊆ Ω ∨ Disjoint (ψ '' B) Ω := fun B hB hne =>
    h.subset_or_disjoint (hB.image _ ψ.continuous.continuousOn)
      ((image_subset_range _ _).trans ψ.range_subset)
      (Set.disjoint_left.2 fun _ ⟨z, hz, e⟩ hzC => hne z hz ((hmem z).1 (e ▸ hzC)))
  have hbC : ∀ z, ‖z‖ = 1 → ψ z ∈ Ω := fun z hz => h.boundary_subset ((hmem z).2 hz)
  have hballA : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ∨ ‖z‖ = 1 ∨ z ∈ A := fun z => by
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    exacts [.inl (mem_ball_zero_iff.2 hlt), .inr (.inl heq), .inr (.inr (by simpa [A] using hgt))]
  -- nearby points of the edge are in the region on one side and off it on the other
  obtain ⟨x, hx⟩ := h.isConnected_boundary.nonempty
  obtain ⟨η, hη0, hη⟩ := h.exists_patch x hx
  have hxΩ := h.boundary_subset hx
  have hxψ : x ∈ range ψ := image_subset_range _ _ (hψC.symm.subset hx)
  have hnot : ¬ Ω ∈ 𝓝[S] x := (h.mem_boundary_iff hxΩ).1 hx
  have hsome : ∃ z, ψ z ∈ Ω ∧ ‖z‖ ≠ 1 := by
    obtain ⟨ε, hε, χ, -, -, hr, hN, -⟩ := η.exists_shrink
      (ψ.range_mem_nhdsWithin (hη0.symm ▸ hxψ))
    set p : ℂ := (ε / 2 : ℝ) * Complex.I
    obtain ⟨z, hz⟩ : η p ∈ range ψ := by
      refine hN (mem_image_of_mem _ (hr.symm ▸ ?_))
      simpa [p, abs_of_pos hε] using half_lt_self hε
    refine ⟨z, hz ▸ (hη p).1.2 (by simpa [p] using (half_pos hε).le), fun h1 => ?_⟩
    have := (hη p).2.1 (hz ▸ (hmem z).2 h1)
    simp [p, hε.ne'] at this
  have hball : IsCompact (ψ '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image ψ.continuous
  rcases side (ball 0 1) (convex_ball _ _).isPreconnected
      (fun z hz => ne_of_lt (mem_ball_zero_iff.1 hz)) with hin | hin <;>
    rcases side A hA (fun z hz => (show (1 : ℝ) < ‖z‖ by simpa [A] using hz).ne') with hout | hout
  · refine absurd (mem_of_superset (ψ.range_mem_nhdsWithin hxψ) ?_) hnot
    rintro _ ⟨z, rfl⟩
    rcases hballA z with hz | hz | hz
    exacts [hin (mem_image_of_mem _ hz), hbC z hz, hout (mem_image_of_mem _ hz)]
  · refine ⟨ψ, Subset.antisymm (fun y hy => by_contra fun hyn => ?_) ?_, hψC.symm⟩
    · obtain ⟨O, hO, hψO⟩ := ψ.exists_open_range
      have hK : Ω \ range ψ = Ω \ O := by
        ext w
        simp only [hψO, Set.mem_sdiff, mem_inter_iff, not_and]
        exact ⟨fun hw => ⟨hw.1, hw.2 (h.subset hw.1)⟩, fun hw => ⟨hw.1, fun _ => hw.2⟩⟩
      have hyr : y ∉ range ψ := by
        rintro ⟨z, rfl⟩
        rcases hballA z with hz | hz | hz
        · exact hyn (mem_image_of_mem _ (ball_subset_closedBall hz))
        · exact hyn (mem_image_of_mem _ (by simpa using hz.le))
        · exact Set.disjoint_left.1 hout (mem_image_of_mem _ hz) hy
      obtain ⟨w, ⟨hwΩ, hwr⟩, hw⟩ := hopen _ (sdiff_subset.trans h.subset)
        (hK ▸ h.isCompact.diff hO) ⟨y, hy, hyr⟩
      have h1 : Ω ∈ 𝓝[S] w := h.mem_nhdsWithin w hwΩ fun hwC =>
        hwr (image_subset_range _ _ (hψC.symm.subset hwC))
      refine hw (mem_of_superset (inter_mem h1 (mem_nhdsWithin_of_mem_nhds
        (hball.isClosed.isOpen_compl.mem_nhds fun hb => hwr (image_subset_range _ _ hb)))) ?_)
      rintro v ⟨hvΩ, hvb⟩
      refine ⟨hvΩ, ?_⟩
      rintro ⟨z, rfl⟩
      rcases hballA z with hz | hz | hz
      · exact hvb (mem_image_of_mem _ (ball_subset_closedBall hz))
      · exact hvb (mem_image_of_mem _ (by simpa using hz.le))
      · exact Set.disjoint_left.1 hout (mem_image_of_mem _ hz) hvΩ
    · rintro _ ⟨z, hz, rfl⟩
      rcases hballA z with hz' | hz' | hz'
      exacts [hin (mem_image_of_mem _ hz'), hbC z hz', absurd hz hz']
  · obtain ⟨w, hwK, hw⟩ := hopen (Ω ∪ ψ '' closedBall 0 1)
      (union_subset h.subset ((image_subset_range _ _).trans ψ.range_subset))
      (h.isCompact.union hball) ⟨x, Or.inl hxΩ⟩
    by_cases hwr : w ∈ range ψ
    · refine absurd (mem_of_superset (ψ.range_mem_nhdsWithin hwr) ?_) hw
      rintro _ ⟨z, rfl⟩
      rcases hballA z with hz | hz | hz
      exacts [Or.inr (mem_image_of_mem _ (ball_subset_closedBall hz)), Or.inl (hbC z hz),
        Or.inl (hout (mem_image_of_mem _ hz))]
    · have hwΩ : w ∈ Ω := hwK.resolve_right fun hb => hwr (image_subset_range _ _ hb)
      exact absurd (mem_of_superset (h.mem_nhdsWithin w hwΩ fun hwC =>
        hwr (image_subset_range _ _ (hψC.symm.subset hwC))) subset_union_left) hw
  · obtain ⟨z, hz, hne⟩ := hsome
    rcases hballA z with hz' | hz' | hz'
    exacts [absurd hz (Set.disjoint_left.1 hin (mem_image_of_mem _ hz')), absurd hz' hne,
      absurd hz (Set.disjoint_left.1 hout (mem_image_of_mem _ hz'))]

end IsRegion

end Canon
