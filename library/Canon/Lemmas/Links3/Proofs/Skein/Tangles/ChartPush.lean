import Canon.Bridge.Proofs.Skein.Marked.Push
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold.BoundaryTangentFlow

/-!
# Pushing a surface in a chart

Near every point of a surface with boundary there are smooth maps of the surface which are the
identity at the parameter zero, keep the interior, fix the boundary points for parameters `σ` with
`σ 1 = 0`, and have, at an interior point near the given one, any tangent vector as velocity.

## Main definitions and results

* `Published3.Links.Tangles.IsChartPush`, `Published3.Links.Tangles.exists_isChartPush`: the pushes.
* `Published3.Links.Tangles.pushParameter`: the parameter which gives a tangent vector as velocity.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein.MarkedBridge
open scoped Manifold ContDiff Topology

namespace Published3.Links.Tangles

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- The multiple of a tangent vector. -/
def scale (r : ℝ) (p : TangentBundle I M) : TangentBundle I M := ⟨p.proj, r • p.2⟩

omit [IsManifold I ∞ M] in
/-- The multiple by one. -/
@[simp] theorem scale_one (p : TangentBundle I M) : scale 1 p = p := by
  rw [scale, one_smul]

omit [IsManifold I ∞ M] in
/-- Multiples of multiples. -/
theorem scale_scale (r r' : ℝ) (p : TangentBundle I M) : scale r (scale r' p) = scale (r * r') p :=
  Bundle.TotalSpace.ext rfl (heq_of_eq (smul_smul r r' p.2))

/-- Smooth multiples of smooth tangent vectors are smooth. -/
theorem contMDiffWithinAt_scale {V : N → TangentBundle I M} {f : N → ℝ} {s : Set N} {x : N}
    (hf : ContMDiffWithinAt J 𝓘(ℝ) ∞ f s x) (hV : ContMDiffWithinAt J I.tangent ∞ V s x) :
    ContMDiffWithinAt J I.tangent ∞ (fun z => scale (f z) (V z)) s x := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hV ⊢
  refine ⟨hV.1, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) (V x).proj with he
  refine (hf.smul hV.2).congr_of_eventuallyEq ?_ ?_
  · have h := hV.1.continuousWithinAt.eventually_mem (e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (V x).proj))
    filter_upwards [h] with z hz
    exact (e.linear ℝ hz).2 _ _
  · exact (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' (V x).proj)).2 _ _

end Scale

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The displacement of a chart push: `σ 0` moves points across the boundary line in proportion to
their distance, `σ 1` moves them along it. -/
def displacement (δ : ℝ) (σ v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[step δ (σ 0) * v 0, step δ (σ 1)]

/-- The displacement depends smoothly on the parameter and the point. -/
theorem contDiff_displacement (δ : ℝ) : ContDiff ℝ ∞
    fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => displacement δ q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      step δ (q.1 i) := fun i => (contDiff_step δ).comp ((contDiff_piLp_apply 2).comp contDiff_fst)
  fin_cases i
  · exact (h 0).mul ((contDiff_piLp_apply 2).comp contDiff_snd)
  · exact h 1

/-- The displacement is small, whatever the parameter. -/
theorem norm_displacement_le {δ : ℝ} (hδ : 0 ≤ δ) (σ v : EuclideanSpace ℝ (Fin 2)) :
    ‖displacement δ σ v‖ ≤ δ * (‖v‖ + 1) := by
  have h := EuclideanSpace.norm_eq (displacement δ σ v)
  have h0 : |step δ (σ 0) * v 0| ≤ δ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_step_le hδ _) (PiLp.norm_apply_le v 0) (abs_nonneg _) hδ
  have h1 := abs_step_le hδ (σ 1)
  rw [h, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
  simp only [displacement, Real.norm_eq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hv := norm_nonneg v
  nlinarith [mul_nonneg hδ hv, abs_nonneg (step δ (σ 0) * v 0), abs_nonneg (step δ (σ 1)),
    mul_self_le_mul_self (abs_nonneg _) h0, mul_self_le_mul_self (abs_nonneg _) h1,
    mul_nonneg (mul_nonneg hδ hv) hδ]

/-- Smooth maps of the surface which push it in the chart at `x₀`: interior points stay interior
points, boundary points do not move for parameters `σ` with `σ 1 = 0`, and on `O` the maps are the
displacements of size `δ`. -/
structure IsChartPush (x₀ : F) (δ : ℝ) (O : Set F) (T : EuclideanSpace ℝ (Fin 2) × F → F) :
    Prop where
  pos : 0 < δ
  isOpen : IsOpen O
  mem : x₀ ∈ O
  subset : O ⊆ (chartAt (EuclideanHalfSpace 2) x₀).source
  contMDiff : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ T
  zero : ∀ x, T (0, x) = x
  isInteriorPoint : ∀ σ x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (T (σ, x))
  isBoundaryPoint : ∀ σ x, (𝓡∂ 2).IsBoundaryPoint x → σ 1 = 0 → T (σ, x) = x
  displacement : ∀ σ, ∀ x ∈ O, extChartAt (𝓡∂ 2) x₀ (T (σ, x)) =
    extChartAt (𝓡∂ 2) x₀ x + displacement δ σ (extChartAt (𝓡∂ 2) x₀ x)

/-- **Pushes in a chart** exist near every point of a surface. -/
theorem exists_isChartPush [T2Space F] (x₀ : F) : ∃ δ O T, IsChartPush x₀ δ O T := by
  set χ := extChartAt (𝓡∂ 2) x₀ with hχ
  set p₀ := χ x₀ with hp₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin
    (I := 𝓡∂ 2) x₀)
  set β : ContDiffBump p₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩ with hβ
  set δ : ℝ := min (1 / 2) (r / (4 * (‖p₀‖ + r + 1))) with hδdef
  have hpos : 0 < 4 * (‖p₀‖ + r + 1) := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun σ v => v + β v • displacement δ σ v with hf
  have hfs : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      f q.1 q.2 :=
    contDiff_snd.add ((β.contDiff.comp contDiff_snd).smul (contDiff_displacement δ))
  have hf0 : ∀ σ v, f σ v 0 = v 0 * (1 + β v * step δ (σ 0)) := by
    intro σ v
    simp only [hf, displacement, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [Matrix.cons_val_zero]
    ring
  have hfac : ∀ (σ v : EuclideanSpace ℝ (Fin 2)), 0 < 1 + β v * step δ (σ 0) := by
    intro σ v
    have h1 : |β v * step δ (σ 0)| ≤ 1 * (1 / 2) := by
      rw [abs_mul, abs_of_nonneg β.nonneg]
      exact mul_le_mul β.le_one ((abs_step_le hδ.le _).trans (min_le_left _ _)) (abs_nonneg _)
        zero_le_one
    linarith [neg_abs_le (β v * step δ (σ 0))]
  have htarget : ∀ σ, ∀ v ∈ χ.target, f σ v ∈ χ.target := by
    intro σ v hv
    by_cases hvb : v ∈ Metric.ball p₀ (r / 2)
    · refine hball ⟨?_, ?_⟩
      · have hv1 : ‖v - p₀‖ < r / 2 := by simpa [dist_eq_norm] using hvb
        have hv2 : ‖v‖ ≤ ‖p₀‖ + r := by
          have := norm_sub_norm_le v p₀
          linarith
        rw [Metric.mem_ball, dist_eq_norm]
        have h2 : ‖β v • displacement δ σ v‖ ≤ r / 4 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg β.nonneg]
          have h3 : ‖displacement δ σ v‖ ≤ r / 4 := by
            refine (norm_displacement_le hδ.le σ v).trans ?_
            have h4 : δ ≤ r / (4 * (‖p₀‖ + r + 1)) := min_le_right _ _
            rw [le_div_iff₀ hpos] at h4
            nlinarith [mul_le_mul_of_nonneg_left hv2 hδ.le]
          calc β v * ‖displacement δ σ v‖ ≤ 1 * (r / 4) :=
                mul_le_mul β.le_one h3 (norm_nonneg _) zero_le_one
            _ = r / 4 := one_mul _
        have h5 : f σ v - p₀ = (v - p₀) + β v • displacement δ σ v := by
          simp only [hf]; abel
        rw [h5]
        calc _ ≤ ‖v - p₀‖ + ‖β v • displacement δ σ v‖ := norm_add_le _ _
          _ < r := by linarith
      · rw [range_modelWithCornersEuclideanHalfSpace]
        have hv0 : 0 ≤ v 0 := by
          have := extChartAt_target_subset_range (I := 𝓡∂ 2) x₀ hv
          rwa [range_modelWithCornersEuclideanHalfSpace] at this
        show 0 ≤ f σ v 0
        rw [hf0]
        exact mul_nonneg hv0 (hfac σ v).le
    · have : β v = 0 := β.zero_of_le_dist (by simpa [hβ] using hvb)
      simpa [hf, this] using hv
  classical
  set T : EuclideanSpace ℝ (Fin 2) × F → F :=
    fun q => if q.2 ∈ χ.source then χ.symm (f q.1 (χ q.2)) else q.2 with hT
  have hTin : ∀ σ, ∀ x ∈ χ.source, T (σ, x) = χ.symm (f σ (χ x)) := fun σ x hx => if_pos hx
  have hTχ : ∀ σ, ∀ x ∈ χ.source, χ (T (σ, x)) = f σ (χ x) := fun σ x hx => by
    rw [hTin σ x hx, χ.right_inv (htarget σ _ (χ.map_source hx))]
  have hTsrc : ∀ σ, ∀ x ∈ χ.source, T (σ, x) ∈ χ.source := fun σ x hx => by
    rw [hTin σ x hx]
    exact χ.map_target (htarget σ _ (χ.map_source hx))
  refine ⟨δ, χ.source ∩ χ ⁻¹' Metric.ball p₀ (r / 4), T, hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      Metric.isOpen_ball
  · exact ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (by positivity)⟩
  · exact fun x hx => by simpa [hχ] using hx.1
  · -- smoothness
    set K : Set F := χ.symm '' (Metric.closedBall p₀ (r / 2) ∩ range (𝓡∂ 2)) with hK
    have hKt : Metric.closedBall p₀ (r / 2) ∩ range (𝓡∂ 2) ⊆ χ.target := fun v hv =>
      hball ⟨Metric.closedBall_subset_ball (by linarith) hv.1, hv.2⟩
    have hKc : IsClosed K := by
      refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
        ((continuousOn_extChartAt_symm x₀).mono hKt))
      exact (isCompact_closedBall p₀ (r / 2)).inter_right (𝓡∂ 2).isClosed_range
    rintro ⟨σ, x⟩
    by_cases hx : x ∈ χ.source
    · have hopen : IsOpen (univ ×ˢ χ.source : Set (EuclideanSpace ℝ (Fin 2) × F)) :=
        isOpen_univ.prod (isOpen_extChartAt_source x₀)
      have h1 : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q => f q.1 (χ q.2)) (univ ×ˢ χ.source) := by
        refine hfs.contMDiff.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk_space ?_)
        refine (contMDiffOn_extChartAt (x := x₀)).comp contMDiff_snd.contMDiffOn fun q hq => ?_
        simpa [hχ] using hq.2
      have h2 : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ T
          (univ ×ˢ χ.source) :=
        ((contMDiffOn_extChartAt_symm x₀).comp h1 fun q hq => htarget _ _ (χ.map_source hq.2)).congr
          fun q hq => hTin _ _ hq.2
      exact h2.contMDiffAt (hopen.mem_nhds ⟨mem_univ _, hx⟩)
    · have hxK : x ∉ K := by
        rintro ⟨v, hv, rfl⟩
        exact hx (χ.map_target (hKt hv))
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem (hKc.isOpen_compl.mem_nhds hxK)]
        with q hq
      by_cases hqs : q.2 ∈ χ.source
      · have hout : χ q.2 ∉ Metric.ball p₀ (r / 2) := fun h => hq
          ⟨χ q.2, ⟨Metric.ball_subset_closedBall h,
            extChartAt_target_subset_range x₀ (χ.map_source hqs)⟩, χ.left_inv hqs⟩
        have : β (χ q.2) = 0 := β.zero_of_le_dist (by simpa [hβ] using hout)
        show T (q.1, q.2) = q.2
        rw [hTin _ _ hqs]
        simp [hf, this, χ.left_inv hqs]
      · exact if_neg hqs
  · intro x
    by_cases hx : x ∈ χ.source
    · rw [hTin _ _ hx]
      have : displacement δ 0 (χ x) = 0 := by
        ext i
        fin_cases i <;> simp [displacement]
      simp [hf, this, χ.left_inv hx]
    · exact if_neg hx
  · intro σ x hx
    by_cases hxs : x ∈ χ.source
    · rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint,
        Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hxs] at hx
      rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint,
        Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (hTsrc σ x hxs)]
      change χ (T (σ, x)) 0 ≠ 0
      rw [hTχ σ x hxs, hf0]
      exact mul_ne_zero hx (hfac σ _).ne'
    · rwa [show T (σ, x) = x from if_neg hxs]
  · intro σ x hx hσ
    by_cases hxs : x ∈ χ.source
    · rw [Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hxs] at hx
      have : displacement δ σ (χ x) = 0 := by
        ext i
        fin_cases i
        · show step δ (σ 0) * χ x 0 = 0
          rw [show χ x 0 = 0 from hx, mul_zero]
        · show step δ (σ 1) = 0
          rw [hσ, step_zero]
      rw [hTin _ _ hxs]
      simp [hf, this, χ.left_inv hxs]
    · exact if_neg hxs
  · intro σ x hx
    have : β (χ x) = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
    refine (hTχ σ x hx.1).trans ?_
    simp only [hf, this, one_smul]
    rfl

/-- The derivative of the displacement in the parameter. -/
theorem hasDerivAt_displacement (δ : ℝ) (v σ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun r : ℝ => displacement δ (r • σ) v) !₂[δ * σ 0 * v 0, δ * σ 1] 0 := by
  have h : ∀ i : Fin 2, HasDerivAt (fun r : ℝ => step δ ((r • σ) i)) (δ * σ i) 0 := by
    intro i
    have h1 : HasDerivAt (fun r : ℝ => (r • σ) i) (σ i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (σ i)
    have h2 : HasDerivAt (step δ) δ ((fun r : ℝ => (r • σ) i) 0) := by
      simpa using hasDerivAt_step_zero δ
    exact HasDerivAt.comp (h₂ := step δ) 0 h2 h1
  refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · exact (h 0).mul_const _
  · exact h 1

/-- The velocity of a chart push, read in the chart. -/
theorem mfderiv_extChartAt_pushVec {x₀ x : F} {δ : ℝ} {T : EuclideanSpace ℝ (Fin 2) × F → F}
    (hT : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ T) (hT0 : T (0, x) = x)
    (hx : x ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (h : ∀ σ, extChartAt (𝓡∂ 2) x₀ (T (σ, x)) =
      extChartAt (𝓡∂ 2) x₀ x + displacement δ σ (extChartAt (𝓡∂ 2) x₀ x))
    (σ : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀) x :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (pushVec T x σ) =
      !₂[δ * σ 0 * extChartAt (𝓡∂ 2) x₀ x 0, δ * σ 1] := by
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (fun σ => T (σ, x)) 0
      (pushVec T x) :=
    ((hT.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀)
      ((fun σ => T (σ, x)) (0 : EuclideanSpace ℝ (Fin 2)))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀) x) := by
    show HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀) (T (0, x)) _
    rw [hT0]
    exact (mdifferentiableAt_extChartAt hx).hasMFDerivAt
  have h3 := (HasMFDerivAt.comp (g := extChartAt (𝓡∂ 2) x₀) (f := fun σ => T (σ, x)) _ h2
    h1).hasFDerivAt
  have h4 : HasDerivAt (fun r : ℝ => r • σ) σ 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ σ).hasDerivAt.congr_deriv
      (ContinuousLinearMap.toSpanSingleton_apply_one ℝ σ)
  have h6 : HasDerivAt ((extChartAt (𝓡∂ 2) x₀ ∘ fun σ => T (σ, x)) ∘ fun r : ℝ => r • σ)
      !₂[δ * σ 0 * extChartAt (𝓡∂ 2) x₀ x 0, δ * σ 1] 0 :=
    ((hasDerivAt_displacement δ (extChartAt (𝓡∂ 2) x₀ x) σ).const_add _).congr_of_eventuallyEq
      (Eventually.of_forall fun r => h (r • σ))
  exact (h3.comp_hasDerivAt_of_eq 0 h4 (zero_smul ℝ σ).symm).unique h6

/-- The vector of a tangent vector of the surface, in the coordinates of the chart at its point. -/
def vec (p : TangentBundle (𝓡∂ 2) F) : EuclideanSpace ℝ (Fin 2) := p.2

/-- The vector of a tangent vector of the surface, read in the chart at `x₀`. -/
def chartVector (x₀ : F) (p : TangentBundle (𝓡∂ 2) F) : EuclideanSpace ℝ (Fin 2) :=
  differential (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀) p.proj (vec p)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A vanishing vector vanishes in every chart. -/
theorem chartVector_eq_zero {x₀ : F} {p : TangentBundle (𝓡∂ 2) F} (h : vec p = 0) :
    chartVector x₀ p = 0 := by
  rw [chartVector, h, map_zero]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The vectors, read in a chart, depend linearly on the vectors. -/
theorem chartVector_scale (x₀ : F) (r : ℝ) (p : TangentBundle (𝓡∂ 2) F) :
    chartVector x₀ (scale r p) = r • chartVector x₀ p :=
  (differential (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀) p.proj).map_smul r
    (vec p)

/-- The parameter with which the push in the chart at `x₀` has the velocity `p`. -/
def pushParameter (x₀ : F) (δ : ℝ) (p : TangentBundle (𝓡∂ 2) F) : EuclideanSpace ℝ (Fin 2) :=
  !₂[chartVector x₀ p 0 / extChartAt (𝓡∂ 2) x₀ p.proj 0 / δ, chartVector x₀ p 1 / δ]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The parameter is linear in the vector. -/
theorem pushParameter_scale (x₀ : F) (δ r : ℝ) (p : TangentBundle (𝓡∂ 2) F) :
    pushParameter x₀ δ (scale r p) = r • pushParameter x₀ δ p := by
  rw [pushParameter, chartVector_scale]
  ext i
  fin_cases i
  · show r * chartVector x₀ p 0 / extChartAt (𝓡∂ 2) x₀ p.proj 0 / δ =
      r * (chartVector x₀ p 0 / extChartAt (𝓡∂ 2) x₀ p.proj 0 / δ)
    ring
  · show r * chartVector x₀ p 1 / δ = r * (chartVector x₀ p 1 / δ)
    ring

/-- The push with the parameter of a vector has the vector as velocity. -/
theorem IsChartPush.pushVec_pushParameter {x₀ : F} {δ : ℝ} {O : Set F}
    {T : EuclideanSpace ℝ (Fin 2) × F → F} (hT : IsChartPush x₀ δ O T)
    {p : TangentBundle (𝓡∂ 2) F} (hp : p.proj ∈ O) (hi : (𝓡∂ 2).IsInteriorPoint p.proj) :
    pushVec T p.proj (pushParameter x₀ δ p) = vec p := by
  have hsrc : p.proj ∈ (extChartAt (𝓡∂ 2) x₀).source := by
    rw [extChartAt_source]; exact hT.subset hp
  have h0 : extChartAt (𝓡∂ 2) x₀ p.proj 0 ≠ 0 := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hsrc).2 h)
  refine (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) hsrc).injective
    ((mfderiv_extChartAt_pushVec hT.contMDiff (hT.zero _) (hT.subset hp)
      (fun σ => hT.displacement σ _ hp) _).trans ?_)
  show _ = chartVector x₀ p
  have hδ := hT.pos.ne'
  ext i
  fin_cases i
  · show δ * (chartVector x₀ p 0 / extChartAt (𝓡∂ 2) x₀ p.proj 0 / δ) *
      extChartAt (𝓡∂ 2) x₀ p.proj 0 = chartVector x₀ p 0
    field_simp
  · show δ * (chartVector x₀ p 1 / δ) = chartVector x₀ p 1
    field_simp

/-- The vectors, read in a chart, vary smoothly. -/
theorem contMDiffOn_chartVector (x₀ : F) : ContMDiffOn (𝓡∂ 2).tangent
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (chartVector x₀)
    {p : TangentBundle (𝓡∂ 2) F | p.proj ∈ (chartAt (EuclideanHalfSpace 2) x₀).source} := by
  have ho : IsOpen (chartAt (EuclideanHalfSpace 2) x₀).source := (chartAt _ x₀).open_source
  have h1 := (contMDiffOn_extChartAt (I := 𝓡∂ 2) (n := ∞) (x := x₀)).contMDiffOn_tangentMapWithin
    (m := ∞) (by simp) ho.uniqueMDiffOn
  refine ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) (EuclideanSpace ℝ (Fin 2))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).comp_contMDiffOn h1).congr fun p hp => ?_
  show (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀) p.proj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (vec p) =
    (mfderivWithin (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) x₀)
      (chartAt (EuclideanHalfSpace 2) x₀).source p.proj :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (vec p)
  rw [mfderivWithin_of_isOpen ho hp]

/-- The parameter of a push depends smoothly on the vector, at interior points. -/
theorem contMDiffAt_pushParameter {x₀ : F} (δ : ℝ) {p : TangentBundle (𝓡∂ 2) F}
    (hp : p.proj ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (hi : (𝓡∂ 2).IsInteriorPoint p.proj) : ContMDiffAt (𝓡∂ 2).tangent
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (pushParameter x₀ δ) p := by
  have hsrc : p.proj ∈ (extChartAt (𝓡∂ 2) x₀).source := by rwa [extChartAt_source]
  have h0 : extChartAt (𝓡∂ 2) x₀ p.proj 0 ≠ 0 := fun h =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hsrc).2 h)
  have hπ : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞ fun p : TangentBundle (𝓡∂ 2) F => p.proj :=
    Bundle.contMDiff_proj (TangentSpace (𝓡∂ 2) : F → Type _)
  have h1 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (chartVector x₀) p :=
    (contMDiffOn_chartVector x₀).contMDiffAt
      (((chartAt _ x₀).open_source.preimage hπ.continuous).mem_nhds hp)
  have h2 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : TangentBundle (𝓡∂ 2) F => extChartAt (𝓡∂ 2) x₀ p.proj) p :=
    (contMDiffAt_extChartAt' hp).comp p hπ.contMDiffAt
  have hc : ∀ i : Fin 2, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      fun v : EuclideanSpace ℝ (Fin 2) => v i := fun i => (contDiff_piLp_apply 2).contMDiff
  have h3 := ((hc 0).contMDiffAt.comp p h1)
  have h4 := ((hc 1).contMDiffAt.comp p h1)
  have h5 := ((hc 0).contMDiffAt.comp p h2)
  set G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => !₂[q.1 / q.2.2 / δ, q.2.1 / δ] with hG
  have h6 : ContDiffAt ℝ ∞ G (chartVector x₀ p 0, chartVector x₀ p 1,
      extChartAt (𝓡∂ 2) x₀ p.proj 0) := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact (contDiffAt_fst.div (f := fun q : ℝ × ℝ × ℝ => q.1) (g := fun q : ℝ × ℝ × ℝ => q.2.2)
        (contDiff_snd.comp contDiff_snd).contDiffAt h0).div_const δ
    · exact (contDiff_fst.comp contDiff_snd).contDiffAt.div_const δ
  exact ContMDiffAt.comp (g := G) p h6.contMDiffAt (h3.prodMk_space (h4.prodMk_space h5))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of a curve which is pushed while it moves. -/
theorem differential_push {T : EuclideanSpace ℝ (Fin 2) × F → F}
    (hT : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ T)
    (hT0 : ∀ x, T (0, x) = x) {β : ℝ → F} (hβ : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) β 0)
    (a : EuclideanSpace ℝ (Fin 2)) :
    differential 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => T (s • a, β s)) 0 1 =
      pushVec T (β 0) a + differential 𝓘(ℝ) (𝓡∂ 2) β 0 1 := by
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun s : ℝ => s • a) 0
      (ContinuousLinearMap.toSpanSingleton ℝ a) :=
    (ContinuousLinearMap.toSpanSingleton ℝ a).hasFDerivAt.hasMFDerivAt
  have h2 := h1.prodMk hβ.hasMFDerivAt
  have hd : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) T
      ((0 : ℝ) • a, β 0) := hT.mdifferentiableAt (by simp)
  have h3 := (HasMFDerivAt.comp (g := T) (f := fun s : ℝ => (s • a, β s)) 0 hd.hasMFDerivAt
    h2).mfderiv
  have h4 := mfderiv_prod_eq_add_apply (v := ((a, differential 𝓘(ℝ) (𝓡∂ 2) β 0 1) :
    TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) ((0 : ℝ) • a, β 0))) hd
  have h5 : differential 𝓘(ℝ) (𝓡∂ 2) (fun s : ℝ => T (s • a, β s)) 0 1 =
      differential (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) T ((0 : ℝ) • a, β 0)
        (a, differential 𝓘(ℝ) (𝓡∂ 2) β 0 1) := by
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h3).trans ?_
    exact congrArg (fun b => differential (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 2)) (𝓡∂ 2) T
      ((0 : ℝ) • a, β 0) (b, differential 𝓘(ℝ) (𝓡∂ 2) β 0 1))
      (ContinuousLinearMap.toSpanSingleton_apply_one ℝ a)
  refine h5.trans (h4.trans (congrArg₂ (· + ·) ?_ ?_))
  · show differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (fun σ => T (σ, β 0))
      ((0 : ℝ) • a) a = _
    rw [zero_smul]
    rfl
  · show differential (𝓡∂ 2) (𝓡∂ 2) (fun x => T ((0 : ℝ) • a, x)) (β 0) _ = _
    rw [zero_smul, show (fun x => T (0, x)) = id from funext hT0, differential, mfderiv_id]
    rfl

end Published3.Links.Tangles
