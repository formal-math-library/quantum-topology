/-
The velocities and frames at the two ends of a rectangle between punctures.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.ArcModel
import Canon.Lemmas.Skein.RogerYang.Classical.End
import Canon.Lemmas.Skein.Wall.ThinEnds

/-!
# The ends of the band of an arc

In the chart at a puncture the derivative of the core of an arc at its end is the horizontal part
of its velocity, and the frame of the band there is the frame at the puncture of the angle and
the slope of this velocity.  In a smooth family of rectangles both depend continuously on the
parameter.

## Main statements

* `Skein.RogerYang.Classical.hasDerivWithinAt_chart_core`: the derivative of the core in a chart.
* `Skein.RogerYang.Classical.rectFrame_end`: the frame at an end.
* `Skein.RogerYang.Classical.continuousOn_rectFrame`, `continuousOn_endSlope`: families.
-/

open scoped Manifold ContDiff
open Set Skein.FrameSign Manifold

noncomputable section

namespace Skein.RogerYang.Classical

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {j N : Sbar → EuclideanSpace ℝ (Fin 3)}

/-- A point of the core is a point of the rectangle. -/
theorem core_mem_bandRect {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((t, 0) : ℝ × ℝ) ∈ bandRect :=
  ⟨ht, by norm_num, zero_le_one⟩

/-- The derivative of the core, in the chart at the point where it is taken, is the horizontal
part of the velocity. -/
theorem hasDerivWithinAt_chart_core {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect) {c : ℝ → ℝ} {c' : ℝ}
    (hc : HasDerivWithinAt c c' (Icc 0 1) 0) (hm : MapsTo c (Icc 0 1) (Icc 0 1)) :
    HasDerivWithinAt
      (fun s => chartAt (EuclideanSpace ℝ (Fin 2)) (β (c 0, 0)).1 (β (c s, 0)).1)
      (c' • (coreVelocity β (c 0)).1) (Icc 0 1) 0 := by
  have h0 : c 0 ∈ Icc (0 : ℝ) 1 := hm (left_mem_Icc.2 zero_le_one)
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => ((c s, 0) : ℝ × ℝ)) (Icc 0 1) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((c', 0) : ℝ × ℝ)) :=
    (hc.prodMk (hasDerivWithinAt_const _ _ (0 : ℝ))).hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := HasMFDerivWithinAt.comp (f := fun s => ((c s, 0) : ℝ × ℝ)) (0 : ℝ)
    ((hβ (c 0, 0) (core_mem_bandRect h0)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt h1
    fun s hs => core_mem_bandRect (hm hs)
  have h3 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (β (c 0, 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) h2
  have h4 := h3.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.trans_refl,
    modelWithCornersSelf_partialEquiv, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id, preimage_id_eq,
    id_eq] at h4
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (c 0, 0)
  refine (HasFDerivWithinAt.hasDerivWithinAt
    (f' := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
      (D.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight ((c', 0) : ℝ × ℝ))))
    (h4.mono (fun s hs => ⟨hs, s, rfl⟩))).congr_deriv ?_
  change (D ((1 : ℝ) • ((c', 0) : ℝ × ℝ))).1 = c' • (D (1, 0)).1
  rw [one_smul, show ((c', 0) : ℝ × ℝ) = c' • ((1, 0) : ℝ × ℝ) by ext <;> simp, map_smul]
  rfl

section Frame

variable {V : Set Sbar} {κ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- A unit direction has length one. -/
theorem norm_planeDir (θ : ℝ) : ‖planeDir κ θ‖ = 1 := by
  rw [planeDir, LinearIsometryEquiv.norm_map, Circle.norm_coe]

/-- Half a turn reverses a direction. -/
theorem planeDir_add_pi (θ : ℝ) : planeDir κ (θ + Real.pi) = -planeDir κ θ := by
  rw [planeDir, planeDir, ← map_neg, Circle.exp_add, Circle.coe_mul,
    show ((Circle.exp Real.pi : Circle) : ℂ) = -1 by simp [Circle.coe_exp, Complex.exp_pi_mul_I],
    mul_neg_one]

/-- **The frame at an end** of an arc is the frame at the puncture of the angle and the slope of
the velocity. -/
theorem rectFrame_end {β : ℝ × ℝ → Sbar × ℝ}
    (hβ : IsLinkParam V Fin.elim0 (fun _ : Fin 1 => β)) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ))
    {s ψ : ℝ} (hs : 0 < s) (hv : (coreVelocity β t).1 = s • planeDir κ ψ) :
    rectFrame (thickenedParallelization (𝓡 2) j N) β (t, 0) =
      punctureFrame j N (β (t, 0)).1 κ ψ (endSlope β t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hw := hβ.mfderivWithin_end_snd 0 ht h0
  have hpos := hβ.snd_mfderivWithin_end_pos 0 ht h0
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β bandRect (t, 0)
  change (D (0, 1)).1 = 0 at hw
  change 0 < (D (0, 1)).2 at hpos
  change (D (1, 0)).1 = s • planeDir κ ψ at hv
  have ha : endSlope β t = (D (1, 0)).2 / s := by
    change (D (1, 0)).2 / ‖(D (1, 0)).1‖ = _
    rw [hv, norm_smul, norm_planeDir, mul_one, Real.norm_of_nonneg hs.le]
  set x : Sbar := (β (t, 0)).1
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Fin 3 → ℝ := immersionDeriv (𝓡 2) j x
  have key : ∀ w : ℝ × ℝ,
      thickenedParallelization (𝓡 2) j N ⟨β (t, 0), D w⟩ =
        A (D w).1 + (D w).2 • WithLp.ofLp (N x) := fun w => rfl
  change flagFrame (thickenedParallelization (𝓡 2) j N ⟨β (t, 0), D (1, 0)⟩)
      (thickenedParallelization (𝓡 2) j N ⟨β (t, 0), D (0, 1)⟩) =
    flagFrame (A (planeDir κ ψ) + endSlope β t • WithLp.ofLp (N x)) (WithLp.ofLp (N x))
  rw [key, key, hw, hv, map_zero, zero_add, map_smul, ha,
    ← flagFrame_smul_add (A (planeDir κ ψ) + ((D (1, 0)).2 / s) • WithLp.ofLp (N x))
      (WithLp.ofLp (N x)) hs 0 hpos, zero_smul, zero_add, smul_add, smul_smul,
    mul_div_cancel₀ _ hs.ne']

end Frame

variable [IsManifold (𝓡 2) ∞ Sbar]

section Family

variable {B : ℝ → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The slices of a smooth family of rectangles are smooth. -/
theorem contMDiffOn_slice
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ bandRect)) (r : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (B r) bandRect :=
  hB.comp (f := fun q : ℝ × ℝ => ((r, q) : ℝ × ℝ × ℝ))
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun _ hq => ⟨mem_univ _, hq⟩

/-- The tangent vectors of a fixed direction along the cores of a smooth family of rectangles
depend continuously on parameter and time. -/
theorem continuousOn_core_tangent
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ bandRect)) (w : ℝ × ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => (⟨B q.1 (q.2, 0),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (B q.1) bandRect (q.2, 0) w⟩ :
        TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ))) (univ ×ˢ Icc 0 1) := by
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((univ : Set ℝ) ×ˢ bandRect) :=
    (uniqueDiffOn_univ.prod
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))).uniqueMDiffOn
  have hv : Continuous fun q : ℝ × ℝ => (⟨((q.1, q.2, 0) : ℝ × ℝ × ℝ), ((0 : ℝ), w)⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp
      ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).prodMk continuous_const)
  refine ((hB.continuousOn_tangentMapWithin (by simp) hu).comp hv.continuousOn
    fun q hq => ⟨mem_univ _, core_mem_bandRect hq.2⟩).congr fun q hq =>
    Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ => ((q.1, x) : ℝ × ℝ × ℝ)) bandRect (q.2, 0)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) :=
    ((hasFDerivAt_const q.1 (q.2, 0)).prodMk
      (hasFDerivAt_id ((q.2, 0) : ℝ × ℝ))).hasFDerivWithinAt.hasMFDerivWithinAt
  have hc := ((hB (q.1, q.2, 0) ⟨mem_univ _, core_mem_bandRect hq.2⟩).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp (q.2, (0 : ℝ)) hd fun x hx => ⟨mem_univ _, hx⟩
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L w)
    (hc.mfderivWithin (KRel.uniqueMDiffOn_bandRect _ (core_mem_bandRect hq.2)))

/-- The frames along the cores of a smooth family of immersed rectangles are continuous. -/
theorem continuousOn_rectFrame
    {τ : TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ) → Fin 3 → ℝ}
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) τ)
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ bandRect))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (B r) bandRect (t, 0))) :
    ContinuousOn (fun q : ℝ × ℝ => rectFrame τ (B q.2) (q.1, 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hsw : ContinuousOn (fun q : ℝ × ℝ => ((q.2, q.1) : ℝ × ℝ))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := Continuous.continuousOn (by fun_prop)
  have h : ∀ w : ℝ × ℝ, ContinuousOn (fun q : ℝ × ℝ => τ ⟨B q.2 (q.1, 0),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (B q.2) bandRect (q.1, 0) w⟩)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun w =>
    hτ.continuous.comp_continuousOn
      ((continuousOn_core_tangent hB w).comp hsw fun q hq => ⟨mem_univ _, hq.1⟩)
  refine continuousOn_flagFrame_comp (h (1, 0)) (h (0, 1)) fun q hq => ?_
  refine hτ.cross_ne_zero (LinearIndependent.pair_iff.2 fun a b hab => ?_)
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (B q.2) bandRect (q.1, 0)
  change a • D (1, 0) + b • D (0, 1) = 0 at hab
  have e : D ((a, b) : ℝ × ℝ) = 0 := by
    rw [show ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by ext <;> simp,
      map_add, map_smul, map_smul, hab]
  have e' : ((a, b) : ℝ × ℝ) = 0 := hinj q.2 hq.2 q.1 hq.1 (e.trans (map_zero D).symm)
  exact ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩

/-- The slope at an end depends continuously on the parameter, as long as the end stays over one
point with a horizontal velocity. -/
theorem continuousOn_endSlope
    (hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ × ℝ => B q.1 q.2)
      (univ ×ˢ bandRect)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : Sbar}
    (hv : ∀ r ∈ Icc (0 : ℝ) 1, (B r (t, 0)).1 = v)
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, (coreVelocity (B r) t).1 ≠ 0) :
    ContinuousOn (fun r => endSlope (B r) t) (Icc 0 1) := by
  have hr : ContinuousOn (fun r : ℝ => (⟨B r (t, 0), coreVelocity (B r) t⟩ :
      TangentBundle ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Sbar × ℝ))) (Icc 0 1) :=
    (continuousOn_core_tangent hB (1, 0)).comp
      (Continuous.continuousOn (f := fun r : ℝ => ((r, t) : ℝ × ℝ)) (by fun_prop))
      fun r _ => ⟨mem_univ _, ht⟩
  -- the vertical part
  have h2 : ContinuousOn (fun r => (coreVelocity (B r) t).2) (Icc 0 1) := by
    have h := (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
      ((contMDiff_snd : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : Sbar × ℝ → ℝ)).continuous_tangentMap (by simp))
    refine (h.comp_continuousOn hr).congr fun r _ => ?_
    simp only [Function.comp_apply, tangentMap, mfderiv_snd]
    rfl
  -- the horizontal part, in the chart at the fixed point
  have h1 : ContinuousOn (fun r => (coreVelocity (B r) t).1) (Icc 0 1) := by
    have h := ((contMDiff_fst : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞
      (Prod.fst : Sbar × ℝ → Sbar)).continuous_tangentMap (by simp)).comp_continuousOn hr
    have h' : ContinuousOn (fun r => (⟨v, (coreVelocity (B r) t).1⟩ : TangentBundle (𝓡 2) Sbar))
        (Icc 0 1) := h.congr fun r hrI => by
      refine Bundle.TotalSpace.ext (hv r hrI).symm (heq_of_eq ?_)
      simp only [Function.comp_apply, tangentMap, mfderiv_fst]
      rfl
    set e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2) : Sbar → Type _) v
    have he := continuous_snd.comp_continuousOn (e.continuousOn.comp h' fun r _ =>
      e.mem_source.2 (FiberBundle.mem_baseSet_trivializationAt' v))
    refine he.congr fun r _ => ?_
    simp only [e, Function.comp_apply, TangentBundle.trivializationAt_apply]
    exact (tangentCoordChange_self (I := 𝓡 2) (x := v) (z := v) (mem_extChartAt_source v)).symm
  exact h2.div h1.norm fun r hrI => norm_ne_zero_iff.2 (hne r hrI)

end Family

end Skein.RogerYang.Classical
