/-
Local families of maps that follow a moving curve: closed curves and arcs of a surface.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Links5.Proofs.SurfaceIsotopy.LocalMotion
import Canon.Lemmas.SurfaceDiagram.SmoothArc

/-!
# Moving curves on a surface with boundary

A curve moves smoothly on a surface with boundary.  Near each of its points a smooth family of maps
of the surface moves the points of the curve as they go, and a smooth function gives their
parameters: in the interior of the surface if the velocity of the curve is not zero, and at an end
on the boundary if the end stays on the boundary and the curve is transverse to it.

## Main definitions

* `Links5.IsFollowedAt`: the family and the function near a point of the curve.

## Main results

* `Links5.exists_isFollowedAt_of_isInteriorPoint`: they exist near an interior point.
* `Links5.exists_isFollowedAt_of_arc`: they exist near each point of an arc.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The curve `Γ` moves on a surface; its first argument is the time and the second its parameter.
Near its point at `q₀` the smooth family `g` of maps of the surface moves the points of the curve
with parameters in `T` as they go, and the smooth function `τ` gives their parameters. -/
def IsFollowedAt (Γ : ℝ × ℝ → F) (T : Set ℝ) (q₀ : ℝ × ℝ) (g : ℝ → ℝ → F → F) (τ : ℝ × F → ℝ) :
    Prop :=
  ∃ V ∈ 𝓝 q₀, ∀ᶠ q : ℝ × F in 𝓝 (q₀.1, Γ q₀),
    (ContMDiffAt ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun p : (ℝ × ℝ) × F => g p.1.1 p.1.2 p.2) ((q.1, 0), q.2) ∧ g q.1 0 q.2 = q.2) ∧
    ContMDiffAt (𝓘(ℝ).prod (𝓡∂ 2)) 𝓘(ℝ) ∞ τ q ∧
    ∀ t ∈ T, (q.1, t) ∈ V → Γ (q.1, t) = q.2 → τ q = t ∧
      ∀ᶠ v in 𝓝 0, Γ (q.1 + v, t) = g q.1 v q.2

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Near an interior point of the surface at which a moving curve has a velocity, a smooth family of
maps of the surface moves the points of the curve. -/
theorem exists_isFollowedAt_of_isInteriorPoint {Γ : ℝ × ℝ → F} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Γ O) {q₀ : ℝ × ℝ} (h₀ : q₀ ∈ O)
    (hi : (𝓡∂ 2).IsInteriorPoint (Γ q₀))
    (hv : mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (q₀.1, t)) q₀.2 (1 : ℝ) ≠ 0) :
    ∃ g τ, IsFollowedAt Γ univ q₀ g τ := by
  set φ := extChartAt (𝓡∂ 2) (Γ q₀) with hφ
  have hO' : IsOpen (O ∩ Γ ⁻¹' φ.source) :=
    hΓ.continuousOn.isOpen_inter_preimage hO (isOpen_extChartAt_source _)
  have h₀' : q₀ ∈ O ∩ Γ ⁻¹' φ.source := ⟨h₀, mem_extChartAt_source _⟩
  have hC : ContDiffOn ℝ ∞ (fun q => φ (Γ q)) (O ∩ Γ ⁻¹' φ.source) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hΓ.mono inter_subset_left)
      fun q hq => by simpa [hφ] using hq.2)
  have hd : fderiv ℝ (fun q => φ (Γ q)) q₀ (0, 1) =
      mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (q₀.1, t)) q₀.2 (1 : ℝ) := by
    have hf : HasFDerivAt (fun q => φ (Γ q)) (fderiv ℝ (fun q => φ (Γ q)) q₀) q₀ :=
      ((hC.contDiffAt (hO'.mem_nhds h₀')).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => φ (Γ (q₀.1, t)))
        (fderiv ℝ (fun q => φ (Γ q)) q₀ (0, 1)) q₀.2 :=
      HasFDerivAt.comp_hasDerivAt (l := fun q => φ (Γ q)) (f := fun t => (q₀.1, t)) q₀.2 hf
        ((hasDerivAt_const q₀.2 q₀.1).prodMk (hasDerivAt_id q₀.2))
    have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (q₀.1, t)) q₀.2 :=
      ((hΓ.contMDiffAt (hO.mem_nhds h₀)).comp q₀.2
        (contMDiff_const.prodMk_space contMDiff_id).contMDiffAt).mdifferentiableAt (by simp)
    have h3 := (Skein.SurfaceDiagram.hasDerivWithinAt_extChartAt_comp
      (h2.mdifferentiableWithinAt (s := univ))).hasDerivAt univ_mem
    rw [mfderivWithin_univ] at h3
    exact h1.unique h3
  obtain ⟨i, hi'⟩ : ∃ i, fderiv ℝ (fun q => φ (Γ q)) q₀ (0, 1) i ≠ 0 := by
    by_contra! h
    exact hv (hd ▸ PiLp.ext h)
  obtain ⟨g, τ, V, hV, hg⟩ := exists_localMotion hO' hC h₀' rfl (EuclideanSpace.proj i) hi'
    (Or.inl (range_mem_nhds_isInteriorPoint hi))
  refine ⟨g, τ, V ∩ (O ∩ Γ ⁻¹' φ.source), inter_mem hV (hO'.mem_nhds h₀'), ?_⟩
  filter_upwards [hg] with q hq
  refine ⟨⟨hq.1, hq.2.1⟩, hq.2.2.1, fun t _ ht hΓt =>
    ⟨(hq.2.2.2 t ht.1 (congrArg φ hΓt)).1, ?_⟩⟩
  have hcont : Tendsto (fun v => (q.1 + v, t)) (𝓝 0) (𝓝 (q.1, t)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [(hq.2.2.2 t ht.1 (congrArg φ hΓt)).2, hcont.eventually (hO'.mem_nhds ht.2)]
    with v hv hvO
  rw [← hv]
  exact (φ.left_inv hvO.2).symm

/-- Near the start of an arc that moves with its start on the boundary of the surface, transverse to
the boundary, a smooth family of maps of the surface moves the points of the arc. -/
theorem exists_isFollowedAt_of_isBoundaryPoint {Γ : ℝ × ℝ → F}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Γ (univ ×ˢ Icc 0 1))
    (hb : ∀ s, (𝓡∂ 2).IsBoundaryPoint (Γ (s, 0))) {s₀ : ℝ}
    (hv : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (s₀, t)) (Icc 0 1) 0 (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (Γ (s₀, 0))) :
    ∃ g τ, IsFollowedAt Γ (Icc 0 1) (s₀, 0) g τ := by
  set φ := extChartAt (𝓡∂ 2) (Γ (s₀, 0)) with hφ
  have hmem : (s₀, (0 : ℝ)) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, by simp⟩
  -- the chart along the arc, extended across its start
  obtain ⟨U, hU, h₀, hUφ⟩ := mem_nhdsWithin.1 ((hΓ _ hmem).continuousWithinAt
    (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (Γ (s₀, 0))))
  have hU1 : IsOpen (U ∩ {q : ℝ × ℝ | q.2 < 1}) :=
    hU.inter (isOpen_lt continuous_snd continuous_const)
  have hUs : U ∩ {q : ℝ × ℝ | q.2 < 1} ∩ {q | 0 ≤ q.2} ⊆ univ ×ˢ Icc 0 1 :=
    fun q hq => ⟨mem_univ _, hq.2, hq.1.2.le⟩
  have hUφ' : ∀ q ∈ U ∩ {q : ℝ × ℝ | q.2 < 1}, 0 ≤ q.2 → Γ q ∈ φ.source := fun q hq h =>
    hUφ ⟨hq.1, hUs ⟨hq, h⟩⟩
  have hC₀ : ContDiffOn ℝ ∞ (fun q => φ (Γ q)) (U ∩ {q : ℝ × ℝ | q.2 < 1} ∩ {q | 0 ≤ q.2}) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp (hΓ.mono hUs)
      fun q hq => by simpa [hφ] using hUφ' q hq.1 hq.2)
  obtain ⟨C, O, hO, hO₀, hC, hCΓ⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (e := ((0, 1) : ℝ × ℝ)) rfl hC₀ (x := (s₀, (0 : ℝ)))
    (hU1.mem_nhds ⟨h₀, by simp⟩)
  -- the distance from the boundary, along the arc
  have hd : ∀ q ∈ O, HasDerivAt (fun t => C (q.1, t) 0) (fderiv ℝ C q (0, 1) 0) q.2 := fun q hq =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt q.2
      (HasFDerivAt.comp_hasDerivAt (l := C) (f := fun t => (q.1, t)) q.2
        ((hC.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)))
  have hpos : ∀ q ∈ O ∩ (U ∩ {q : ℝ × ℝ | q.2 < 1}), 0 ≤ q.2 → 0 ≤ C q 0 := fun q hq h => by
    have h2 : φ (Γ q) ∈ range (𝓡∂ 2) :=
      extChartAt_target_subset_range _ (φ.map_source (hUφ' q hq.2 h))
    rw [hCΓ q hq.1 h]
    rwa [range_modelWithCornersEuclideanHalfSpace] at h2
  have hzero : ∀ q ∈ O ∩ (U ∩ {q : ℝ × ℝ | q.2 < 1}), q.2 = 0 → C q 0 = 0 := fun q hq h => by
    rw [hCΓ q hq.1 h.ge]
    refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (by simpa [hφ] using hUφ' q hq.2 h.ge)).1 ?_
    have := hb q.1
    rwa [← h] at this
  have hO₁ : (s₀, (0 : ℝ)) ∈ O ∩ (U ∩ {q : ℝ × ℝ | q.2 < 1}) := ⟨hO₀, h₀, by simp⟩
  have hd0 : 0 < fderiv ℝ C (s₀, 0) (0, 1) 0 := by
    refine lt_of_le_of_ne ?_ fun h => hv ((Manifold.mem_boundaryTangentSpace_iff (hb s₀) _).2 ?_)
    · have hlim := (hasDerivAt_iff_tendsto_slope.1 (hd _ hO₀)).mono_left
        (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)
      have hcont : Tendsto (fun t => (s₀, t)) (𝓝 (0 : ℝ)) (𝓝 (s₀, 0)) :=
        Continuous.tendsto (by fun_prop) _
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hcont.eventually ((hO.inter hU1).mem_nhds hO₁))] with t ht htO
      rw [slope_def_field]
      simp only [hzero _ hO₁ rfl, sub_zero]
      exact div_nonneg (hpos _ htO (le_of_lt ht)) (le_of_lt ht)
    · have h1 := Skein.SurfaceDiagram.hasDerivWithinAt_extChartAt_comp
        (γ := fun t => Γ (s₀, t)) (s := Icc 0 1) (t := 0) (J := 𝓡∂ 2)
        (((hΓ _ hmem).comp (0 : ℝ) (contMDiff_const.prodMk_space
          contMDiff_id).contMDiffAt.contMDiffWithinAt
            fun t ht => ⟨mem_univ _, ht⟩).mdifferentiableWithinAt (by simp))
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt
        (0 : ℝ) h1
      have hcont : Tendsto (fun t => (s₀, t)) (𝓝 (0 : ℝ)) (𝓝 (s₀, 0)) :=
        Continuous.tendsto (by fun_prop) _
      refine ((uniqueDiffOn_Icc zero_lt_one 0 (by simp)).eq_deriv _ h2
        (((hd _ hO₀).hasDerivWithinAt (s := Icc 0 1)).congr_of_eventuallyEq ?_ ?_)).trans h.symm
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hcont.eventually (hO.mem_nhds hO₀))] with t ht htO
        exact congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (hCΓ _ htO ht.1).symm
      · exact congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (hCΓ _ hO₀ le_rfl).symm
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.ball (s₀, (0 : ℝ)) r ⊆
      O ∩ (U ∩ {q : ℝ × ℝ | q.2 < 1}) ∩ {q | 0 < fderiv ℝ C q (0, 1) 0} := by
    have hcd : ContinuousOn (fun q => fderiv ℝ C q (0, 1) 0) O :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((hC.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)
    exact Metric.mem_nhds_iff.1 (inter_mem ((hO.inter hU1).mem_nhds hO₁)
      ((hcd.continuousAt (hO.mem_nhds hO₀)).eventually (lt_mem_nhds hd0)))
  have hR : ∀ q ∈ Metric.ball (s₀, (0 : ℝ)) r, 0 ≤ C q 0 ↔ 0 ≤ q.2 := by
    refine fun q hq => ⟨fun h => ?_, hpos q (hball hq).1⟩
    by_contra! hlt
    have hsub : ∀ t ∈ Icc q.2 0, (q.1, t) ∈ Metric.ball (s₀, (0 : ℝ)) r := fun t ht => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq ⊢
      refine ⟨hq.1, lt_of_le_of_lt ?_ hq.2⟩
      rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonpos ht.2, abs_of_neg hlt]
      exact neg_le_neg ht.1
    have hmono : StrictMonoOn (fun t => C (q.1, t) 0) (Icc q.2 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
        (hd _ (hball (hsub t ht)).1.1).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      have ht' := hsub t (Ioo_subset_Icc_self ht)
      rw [(hd _ (hball ht').1.1).deriv]
      exact (hball ht').2
    have h1 := hmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    have h2 := hzero _ (hball (hsub 0 (right_mem_Icc.2 hlt.le))).1 rfl
    simp only [h2] at h1
    exact h1.not_ge h
  obtain ⟨g, τ, V, hV, hg⟩ := exists_localMotion (x₀ := Γ (s₀, 0)) Metric.isOpen_ball
    (hC.mono fun q hq => (hball hq).1.1) (Metric.mem_ball_self hr)
    (hCΓ _ hO₀ le_rfl) (EuclideanSpace.proj 0) hd0.ne' (Or.inr ⟨fun _ => rfl, hR⟩)
  refine ⟨g, τ, V ∩ Metric.ball (s₀, 0) r, inter_mem hV (Metric.ball_mem_nhds _ hr), ?_⟩
  filter_upwards [hg] with q hq
  refine ⟨⟨hq.1, hq.2.1⟩, hq.2.2.1, fun t ht htV hΓt => ?_⟩
  obtain ⟨hτ, hfol⟩ :=
    hq.2.2.2 t htV.1 ((hCΓ _ (hball htV.2).1.1 ht.1).trans (congrArg φ hΓt))
  have hcont : Tendsto (fun v => (q.1 + v, t)) (𝓝 0) (𝓝 (q.1, t)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨hτ, ?_⟩
  filter_upwards [hfol, hcont.eventually (Metric.isOpen_ball.mem_nhds htV.2)] with v hv hvO
  rw [← hv, hCΓ _ (hball hvO).1.1 ht.1]
  exact (φ.left_inv (hUφ' _ (hball hvO).1.2 ht.1)).symm

/-- An arc moves with its ends on the boundary of the surface, transverse to the boundary, and its
inner points inside the surface.  Near each of its points a smooth family of maps of the surface
moves the points of the arc. -/
theorem exists_isFollowedAt_of_arc {Γ : ℝ × ℝ → F}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Γ (univ ×ˢ Icc 0 1))
    (hi : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (Γ (s, t)))
    (hb : ∀ s, (𝓡∂ 2).IsBoundaryPoint (Γ (s, 0)) ∧ (𝓡∂ 2).IsBoundaryPoint (Γ (s, 1)))
    (hv : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (s, t)) (Icc 0 1) t (1 : ℝ) ≠ 0)
    (ht : ∀ s, ∀ t ∈ ({0, 1} : Set ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (s, t)) (Icc 0 1) t
      (1 : ℝ) ∉ Manifold.boundaryTangentSpace (𝓡∂ 2) (Γ (s, t)))
    (s₀ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ g τ, IsFollowedAt Γ (Icc 0 1) (s₀, t₀) g τ := by
  rcases eq_or_ne t₀ 0 with rfl | h0
  · exact exists_isFollowedAt_of_isBoundaryPoint hΓ (fun s => (hb s).1) (ht s₀ 0 (by simp))
  rcases eq_or_ne t₀ 1 with rfl | h1
  · -- turn the arc round
    have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, 1 - q.2) := by fun_prop
    have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, 1 - q.2)) (univ ×ˢ Icc (0 : ℝ) 1)
        (univ ×ˢ Icc (0 : ℝ) 1) := fun q hq =>
      ⟨mem_univ _, by linarith [hq.2.2], by linarith [hq.2.1]⟩
    obtain ⟨g, τ, V, hV, hg⟩ := exists_isFollowedAt_of_isBoundaryPoint (s₀ := s₀)
      (hΓ.comp hρ.contMDiff.contMDiffOn hmaps) (fun s => by simpa using (hb s).2) (by
        have h1 : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (s₀, t)) (Icc 0 1) (1 - 0)
            (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (s₀, t)) (Icc 0 1) (1 - 0)) :=
          (((hΓ _ ⟨mem_univ _, by simp⟩).comp (1 - 0 : ℝ) (contMDiff_const.prodMk_space
            contMDiff_id).contMDiffAt.contMDiffWithinAt
              fun t ht => ⟨mem_univ _, ht⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
        have h2 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 - t) (Icc 0 1) 0
            (-ContinuousLinearMap.id ℝ ℝ) :=
          ((hasFDerivAt_id (0 : ℝ)).const_sub 1).hasFDerivWithinAt.hasMFDerivWithinAt
        have h3 := (h1.comp (0 : ℝ) h2 fun t ht =>
          ⟨by linarith [ht.2], by linarith [ht.1]⟩).mfderivWithin
            (uniqueDiffOn_Icc zero_lt_one 0 (by simp)).uniqueMDiffWithinAt
        have hb1 : (𝓡∂ 2).IsBoundaryPoint (Γ (s₀, 1 - 0)) := by simpa using (hb s₀).2
        refine fun h => ht s₀ (1 - 0) (by simp) ((Manifold.mem_boundaryTangentSpace_iff hb1 _).2 ?_)
        have h4 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1 0) h3
        have h5 := h4.symm.trans ((Manifold.mem_boundaryTangentSpace_iff hb1 _).1 h)
        generalize mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun t => Γ (s₀, t)) (Icc 0 1) (1 - 0) = A at h5 ⊢
        have h6 : ∀ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
            (A ∘SL (-ContinuousLinearMap.id ℝ ℝ)) 1 0 = 0 → A 1 0 = 0 := fun A hA => by
          simpa using hA
        exact h6 A h5)
    simp only [Function.comp_apply, sub_zero] at hg
    refine ⟨g, fun q => 1 - τ q, (fun q : ℝ × ℝ => (q.1, 1 - q.2)) ⁻¹' V,
      hρ.continuous.continuousAt (by simpa using hV), hg.mono fun q hq =>
        ⟨hq.1, contMDiffAt_const.sub hq.2.1, fun t ht htV hΓt => ?_⟩⟩
    obtain ⟨hτ, hfol⟩ :=
      hq.2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ htV (by simpa using hΓt)
    exact ⟨by simp [hτ], by simpa using hfol⟩
  · have hIoo : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht₀.1 h0.symm, lt_of_le_of_ne ht₀.2 h1⟩
    obtain ⟨g, τ, V, hV, hg⟩ := exists_isFollowedAt_of_isInteriorPoint
      (isOpen_univ.prod isOpen_Ioo : IsOpen ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1))
      (hΓ.mono (prod_mono subset_rfl Ioo_subset_Icc_self)) (q₀ := (s₀, t₀)) ⟨mem_univ _, hIoo⟩
      (hi s₀ t₀ hIoo) (by
        rw [← mfderivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)]
        exact hv s₀ t₀ ht₀)
    exact ⟨g, τ, V, hV, hg.mono fun q hq => ⟨hq.1, hq.2.1, fun t _ => hq.2.2 t (mem_univ t)⟩⟩

/-- Near a given time and a given point of the surface, the parameters at which a moving curve meets
the points of the surface are near those at which it meets the given one. -/
theorem eventually_forall_mem_of_eq {X : Type*} [TopologicalSpace X] [T2Space X] {Γ : ℝ × ℝ → X}
    (hΓ : ContinuousOn Γ (univ ×ˢ Icc 0 1)) {V : Set (ℝ × ℝ)} {s₀ : ℝ} {x₀ : X}
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, Γ (s₀, t) = x₀ → V ∈ 𝓝 (s₀, t)) :
    ∀ᶠ q : ℝ × X in 𝓝 (s₀, x₀), ∀ t ∈ Icc (0 : ℝ) 1, Γ (q.1, t) = q.2 → (q.1, t) ∈ V := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z : (ℝ × X) × ℝ in 𝓝 ((s₀, x₀), t),
      z.2 ∈ Icc (0 : ℝ) 1 → Γ (z.1.1, z.2) = z.1.2 → (z.1.1, z.2) ∈ V := fun t ht => by
    have hcont : Tendsto (fun z : (ℝ × X) × ℝ => (z.1.1, z.2)) (𝓝 ((s₀, x₀), t))
        (𝓝 (s₀, t)) := Continuous.tendsto (f := fun z : (ℝ × X) × ℝ => (z.1.1, z.2)) (by fun_prop) _
    by_cases h : Γ (s₀, t) = x₀
    · exact (hcont.eventually (hV t ht h)).mono fun z hz _ _ => hz
    · obtain ⟨A, B, hA, hB, hAΓ, hBx, hAB⟩ := t2_separation h
      filter_upwards [hcont.eventually (mem_nhdsWithin_iff_eventually.1
        ((hΓ (s₀, t) ⟨mem_univ _, ht⟩) (hA.mem_nhds hAΓ))),
        (continuous_snd.comp continuous_fst).continuousAt.eventually (hB.mem_nhds hBx)]
        with z h1 h2 hz heq
      exact (disjoint_left.1 hAB (h1 ⟨mem_univ _, hz⟩) (heq ▸ h2)).elim
  exact (isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (q : ℝ × X) t =>
    t ∈ Icc (0 : ℝ) 1 → Γ (q.1, t) = q.2 → (q.1, t) ∈ V) key).mono fun q hq t ht => hq t ht ht

end Links5
