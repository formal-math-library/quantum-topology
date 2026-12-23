/-
Families of immersed circles and arcs in the proofs agree with proper immersions.
-/
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Lemmas.Checks.Manifold.NeatCurve
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Published3.ProperLink.Immersion

/-!
# Immersed circles and arcs, and proper immersions

`Canon.IsProperImmersionFamily` asks that circles of period one and arcs on `[0, 1]` are smooth,
immersed and meet the boundary of the manifold exactly in the end points of the arcs, where the
velocity does not lie in the tangent cone of the boundary.  The official
`Published3.ProperLink.IsProperImmersion` has circles of period `2π` and tests transversality by a
smooth function that vanishes on the boundary.  The two agree exactly when the boundary is smooth at
the end points of the arcs, so always in a manifold with boundary; only arcs that end at a corner
can separate them.

## Main definitions and results

* `Published3.Links.curveSystem`: the curve system of circles of period one and arcs on `[0, 1]`.
* `Published3.Links.IsSmoothBoundaryAt`: the boundary of a manifold is smooth at a point.
* `Published3.Links.isProperImmersion_curveSystem_iff`: the two notions, for all models.
* `Published3.Links.isProperImmersionFamily_iff_isProperImmersion`: the two notions agree in
  manifolds with boundary.
-/

open Set Filter Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}

/-- The curve system formed by arcs on `[0, 1]` and by circles of period one, the circles being run
through in the time `2π`. -/
def curveSystem (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) : CurveParam a c → M :=
  Sum.elim (fun p => arc p.1 p.2) fun p => circle p.1 ((2 * Real.pi)⁻¹ * p.2)

variable (J) in
/-- The boundary of the manifold is smooth at the point `x`: some smooth function vanishes on the
boundary and has a differential at `x` that is not zero. -/
def IsSmoothBoundaryAt (x : M) : Prop :=
  ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f ∧ (∀ y ∈ J.boundary M, f y = 0) ∧ mfderiv J 𝓘(ℝ) f x ≠ 0

/-- In a manifold with boundary, modelled on half-spaces, the boundary is smooth at every
point. -/
theorem isSmoothBoundaryAt_of_halfSpace {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] (x : M) :
    IsSmoothBoundaryAt (𝓡∂ n) x := by
  obtain ⟨f, hf, -, hf0, he⟩ := Checks.NeatCurve.exists_contMDiff_eventually_eq_chart_zero
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ n) (n := ∞) x) (mem_chart_source _ x)
  refine ⟨f, hf, hf0, fun h => ?_⟩
  let π : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he' : f =ᶠ[𝓝 x] π ∘ extChartAt (𝓡∂ n) x := he
  have hχ : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) x) x :=
    mdifferentiableAt_extChartAt (mem_chart_source _ x)
  rw [he'.mfderiv_eq, mfderiv_comp x π.mdifferentiableAt hχ, π.mfderiv_eq] at h
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ n) (mem_extChartAt_source x)
  obtain ⟨v, hv⟩ := L.surjective (EuclideanSpace.single 0 1)
  have h1 : π (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) x) x v) = 0 :=
    DFunLike.congr_fun h v
  rw [← hL] at h1
  have h2 : π (EuclideanSpace.single 0 1) = 0 := by rw [← hv]; exact h1
  simp [π] at h2

/-- An arc that meets the boundary exactly in its end points and is not tangent to it there sets
out from each end, in the chart there, in an inward direction. -/
theorem exists_inwardDirection_of_arc [IsManifold J ∞ M] {α : ℝ → M}
    (hα : ContMDiffOn 𝓘(ℝ) J ∞ α (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, J.IsBoundaryPoint (α t) ↔ t = 0 ∨ t = 1) (b : Bool)
    (ht : ¬Canon.IsTangentToBoundary J (α (fromEnd b 0))
      (mfderivWithin 𝓘(ℝ) J α (Icc 0 1) (fromEnd b 0) (1 : ℝ))) :
    ∃ v ∈ Canon.inwardDirections (range J)
        (extChartAt J (α (fromEnd b 0)) (α (fromEnd b 0))),
      HasDerivWithinAt (fun t => extChartAt J (α (fromEnd b 0)) (α (fromEnd b t))) v
        (Icc 0 1) 0 := by
  set x := α (fromEnd b 0) with hx
  set κ := extChartAt J x
  have hb0 : fromEnd b 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc (by simp)
  set D : E := mfderivWithin 𝓘(ℝ) J α (Icc 0 1) (fromEnd b 0) (1 : ℝ)
  have hD : HasDerivWithinAt (fun t => κ (α t)) D (Icc 0 1) (fromEnd b 0) := by
    have h := ((hα _ hb0).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id,
      Function.comp_def, id] at h
    have h' : HasFDerivWithinAt (fun t => κ (α t))
        (show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ) J α (Icc 0 1) (fromEnd b 0))
        (Icc 0 1) (fromEnd b 0) := h
    exact HasFDerivWithinAt.hasDerivWithinAt h'
  have hfe : HasDerivWithinAt (fromEnd b) (if b then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
    cases b
    · exact hasDerivWithinAt_id _ _
    · exact (hasDerivWithinAt_id _ _).const_sub 1
  have hv := hD.scomp (0 : ℝ) hfe fun t ht => fromEnd_mem_Icc ht
  refine ⟨_, ?_, hv⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ α (fromEnd b t) ∈ κ.source := by
    have hc : ContinuousWithinAt (fun t => α (fromEnd b t)) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp (hα _ hb0).continuousWithinAt
        (contDiff_fromEnd b).continuous.continuousWithinAt fun t ht => fromEnd_mem_Icc ht
    have h := hc.preimage_mem_nhdsWithin ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source (I := J) x))
    rw [nhdsWithin_Icc_eq_nhdsGE one_pos] at h
    exact Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_mono _ Ioi_subset_Ici_self h)
  refine Canon.mem_inwardDirections_of_entering J.convex_range J.nonempty_interior
    (mem_range_self _) rfl (hv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos))
    (hev.mono fun t ht => ?_) ?_
  · refine (Canon.Skein.isInteriorPoint_iff_extChartAt ht.2).1 ?_
    rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    rcases (hb _ (fromEnd_mem_Icc (Ioo_subset_Icc_self ht.1))).1 hbd with h | h <;>
      cases b <;> simp [fromEnd] at h <;> linarith [ht.1.1, ht.1.2]
  · exact Canon.not_isTangentToBoundary_smul (x := x) (by cases b <;> simp) ht

/-- A smooth function that vanishes on the boundary and whose differential at an end of the arc is
not zero changes at the first order along the arc there. -/
theorem derivWithin_comp_arc_ne_zero [IsManifold J ∞ M] {α : ℝ → M}
    (hα : ContMDiffOn 𝓘(ℝ) J ∞ α (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, J.IsBoundaryPoint (α t) ↔ t = 0 ∨ t = 1) (b : Bool)
    (ht : ¬Canon.IsTangentToBoundary J (α (fromEnd b 0))
      (mfderivWithin 𝓘(ℝ) J α (Icc 0 1) (fromEnd b 0) (1 : ℝ))) {f : M → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf0 : ∀ y ∈ J.boundary M, f y = 0)
    (hne : mfderiv J 𝓘(ℝ) f (α (fromEnd b 0)) ≠ 0) :
    derivWithin (fun t => f (α t)) (Icc 0 1) (fromEnd b 0) ≠ 0 := by
  have hb0 : fromEnd b 0 ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc (by simp)
  obtain ⟨v, hv, hd⟩ := exists_inwardDirection_of_arc hα hb b ht
  set x := α (fromEnd b 0) with hx
  set κ := extChartAt J x
  set g : E → ℝ := fun z => f (κ.symm z)
  set y := κ x with hy
  set L : E →L[ℝ] ℝ := mfderiv J 𝓘(ℝ) f x
  have hbd : J.IsBoundaryPoint x := (hb _ hb0).2 (fromEnd_zero_mem b)
  have hgd : HasFDerivWithinAt g L (range J) y := by
    have h := (hf.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_def, id] at h
    exact h
  obtain ⟨e, he⟩ : ∃ e, L e ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  have hLv : L v ≠ 0 := by
    refine IsotopyExtension.apply_ne_zero_of_mem_inwardDirections J.convex_range J.isClosed_range
      (mem_range_self _) ((J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hbd) hgd ?_ he hv
    have htgt : κ.target ∈ 𝓝[frontier (range J)] y :=
      nhdsWithin_mono _ J.isClosed_range.frontier_subset (extChartAt_target_mem_nhdsWithin x)
    filter_upwards [htgt, self_mem_nhdsWithin] with z hz hzf
    refine hf0 _ ((J.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => hzf.2 ?_)
    rw [← κ.right_inv hz]
    exact (Canon.Skein.isInteriorPoint_iff_extChartAt (κ.map_target hz)).1 hi
  have hc : HasDerivWithinAt (fun t => f (α (fromEnd b t))) (L v) (Icc 0 1) 0 := by
    refine (hgd.comp_hasDerivWithinAt_of_eq (0 : ℝ) hd (fun t _ => mem_range_self _)
      (by simp [hy, hx])).congr_of_eventuallyEq ?_
      (by simp [g, ← hx, κ.left_inv (mem_extChartAt_source x)])
    have hcont : ContinuousWithinAt (fun t => α (fromEnd b t)) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp (hα _ hb0).continuousWithinAt
        (contDiff_fromEnd b).continuous.continuousWithinAt fun t ht => fromEnd_mem_Icc ht
    filter_upwards [hcont.preimage_mem_nhdsWithin ((isOpen_extChartAt_source (I := J) x).mem_nhds
      (mem_extChartAt_source x))] with t ht
    simp [g, κ.left_inv ht]
  intro h0
  have hfe : HasDerivWithinAt (fromEnd b) (if b then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
    cases b
    · exact hasDerivWithinAt_id _ _
    · exact (hasDerivWithinAt_id _ _).const_sub 1
  have hd' : DifferentiableWithinAt ℝ (fun t => f (α t)) (Icc 0 1) (fromEnd b 0) :=
    ((hf.comp_contMDiffOn hα).contDiffOn _ hb0).differentiableWithinAt (by simp)
  have h1 := hd'.hasDerivWithinAt.scomp (0 : ℝ) hfe fun t ht => fromEnd_mem_Icc ht
  rw [h0, smul_zero] at h1
  exact hLv ((uniqueDiffOn_Icc one_pos 0 (by simp)).eq_deriv _ hc h1)

/-- The differential of an arc, as a map of the interval, applied to the unit tangent vector is its
velocity. -/
theorem mfderiv_arc_one {α : ℝ → M} (t : Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) J (fun s : Icc (0 : ℝ) 1 => α s) t 1 =
      mfderivWithin 𝓘(ℝ) J α (Icc 0 1) t (1 : ℝ) := by
  have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun s : Icc (0 : ℝ) 1 => α s) (w := t)
  rw [mfderivWithin_congr (f := α) (fun s hs => by simp [projIcc_of_mem _ hs]) (by simp)] at h
  exact h.symm

/-- An end of the interval, as the point from which one counts. -/
theorem exists_fromEnd_eq {t : ℝ} (ht : t = 0 ∨ t = 1) : ∃ b, fromEnd b 0 = t := by
  rcases ht with rfl | rfl
  exacts [⟨false, by simp [fromEnd]⟩, ⟨true, by simp [fromEnd]⟩]

/-- A circle of period one, run through in the time `2π`, has the velocity divided by `2π`. -/
theorem velocity_curveSystem_inr {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} {j : Fin c}
    (h : ContMDiff 𝓘(ℝ) J ∞ (circle j)) (s : ℝ) :
    velocity J (curveSystem circle arc) (Sum.inr (j, s)) =
      ((2 * Real.pi)⁻¹ * 1 : ℝ) • Canon.curveVelocity J (circle j) ((2 * Real.pi)⁻¹ * s) := by
  have hv := Canon.curveVelocity_comp (I := J) (γ := circle j)
    (h := fun s => (2 * Real.pi)⁻¹ * s) (t := s) (h.mdifferentiableAt (by simp)) (by fun_prop)
  rw [deriv_const_mul_field, deriv_id''] at hv
  exact hv

/-- **Immersed circles and arcs form a proper immersion exactly when the boundary of the manifold is
smooth at the end points of the arcs.**  So the two notions agree for all families whose arcs do not
end at corners. -/
theorem isProperImmersion_curveSystem_iff [IsManifold J ∞ M] [T2Space M] {circle : Fin c → ℝ → M}
    {arc : Fin a → ℝ → M} :
    ProperLink.IsProperImmersion J (curveSystem circle arc) ↔
      Canon.IsProperImmersionFamily J circle arc ∧
        ∀ i b, IsSmoothBoundaryAt J (arc i (fromEnd b 0)) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro h
    have hcirc : ∀ j, circle j = (fun s => curveSystem circle arc (Sum.inr (j, s))) ∘
        fun t => 2 * Real.pi * t := fun j => funext fun t => by
      simp only [curveSystem, Function.comp_apply, Sum.elim_inr, inv_mul_cancel_left₀ hπ]
    have hsm : ∀ j, ContMDiff 𝓘(ℝ) J ∞ (circle j) := fun j => by
      rw [hcirc]
      exact (h.contMDiff_circle j).comp (contDiff_const.mul contDiff_id).contMDiff
    have harc : ∀ i, ContMDiffOn 𝓘(ℝ) J ∞ (arc i) (Icc 0 1) := fun i =>
      ((h.contMDiff_arc i).comp_contMDiffOn contMDiffOn_projIcc).congr fun t ht => by
        simp [curveSystem, projIcc_of_mem _ ht]
    -- the function that tests transversality at an end
    have hend : ∀ i, ∀ t : Icc (0 : ℝ) 1, ((t : ℝ) = 0 ∨ (t : ℝ) = 1) →
        ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f ∧ (∀ y ∈ J.boundary M, f y = 0) ∧
          mfderiv J 𝓘(ℝ) f (arc i t) (mfderivWithin 𝓘(ℝ) J (arc i) (Icc 0 1) t (1 : ℝ)) ≠
            (0 : ℝ) := fun i t ht => by
      obtain ⟨f, hf, hf0, hne⟩ := h.isProper.2.1 i t ht
      refine ⟨f, hf, hf0, fun h0 => hne (eq_zero_of_apply_one_Icc_eq_zero _ _ ?_)⟩
      rw [show (fun s => f (curveSystem circle arc (Sum.inl (i, s)))) =
          f ∘ fun s => curveSystem circle arc (Sum.inl (i, s)) from rfl,
        mfderiv_comp _ (hf.mdifferentiableAt (by simp))
          ((h.contMDiff_arc i).mdifferentiableAt (by simp))]
      rw [← mfderiv_arc_one] at h0
      exact h0
    refine ⟨⟨hsm, fun j t => ?_, fun j t h0 => ?_, fun j t => ?_, harc, fun i t ht h0 => ?_,
      fun i t ht => h.isProper.1 i ⟨t, ht⟩, fun i t ht hT => ?_⟩, fun i b => ?_⟩
    · rw [hcirc]
      simp only [Function.comp_apply, mul_add, mul_one]
      exact h.eq_of_sameParam _ _ (sameParam_add_two_pi j _)
    · refine h.velocity_ne_zero (Sum.inr (j, 2 * Real.pi * t)) ?_
      rw [velocity_curveSystem_inr (hsm j), inv_mul_cancel_left₀ hπ, h0, smul_zero]
      rfl
    · have h1 := h.isProper.2.2 j (2 * Real.pi * t)
      simp only [curveSystem, Sum.elim_inr, inv_mul_cancel_left₀ hπ] at h1
      exact h1
    · refine h.velocity_ne_zero (Sum.inl (i, ⟨t, ht⟩)) ?_
      rw [velocity_inl]
      exact (mfderiv_arc_one ⟨t, ht⟩).trans h0
    · have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      obtain ⟨f, hf, hf0, hne⟩ := hend i ⟨t, ht'⟩ ht
      exact hne (mfderiv_apply_eq_zero_of_isTangentToBoundary
        ((h.isProper.1 i ⟨t, ht'⟩).2 ht) hf hf0 hT)
    · obtain ⟨f, hf, hf0, hne⟩ := hend i ⟨fromEnd b 0, fromEnd_mem_Icc (by simp)⟩
        (fromEnd_zero_mem b)
      exact ⟨f, hf, hf0, fun h0 => hne (by rw [h0]; rfl)⟩
  · rintro ⟨⟨hsm, hper, hvel, hint, harc, hvel', hb, htr⟩, hS⟩
    have harc' : ∀ i, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => arc i t := fun i =>
      (harc i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
    refine ⟨inferInstance, inferInstance, ?_, harc', fun j => (hsm j).comp
      (contDiff_const.mul contDiff_id).contMDiff, ?_, fun i t => hb i t t.2, fun i t ht => ?_,
      fun j s => hint j _⟩
    · rintro (p | ⟨j, s⟩) (q | ⟨j', s'⟩) hs
      · rw [sameParam_inl_inl.1 hs]
      · exact (not_sameParam_inl_inr hs).elim
      · exact (not_sameParam_inr_inl hs).elim
      · obtain ⟨h1, n, hn⟩ := sameParam_inr_inr.1 hs
        simp only at h1 hn
        subst h1
        have h2 : (2 * Real.pi)⁻¹ * s = (2 * Real.pi)⁻¹ * s' + n * 1 := by
          field_simp
          linarith
        change circle j _ = circle j _
        rw [h2]
        exact (hper j).int_mul n _
    · rintro (⟨i, t⟩ | ⟨j, s⟩)
      · rw [velocity_inl]
        exact fun h0 => hvel' i t t.2 ((mfderiv_arc_one t).symm.trans h0)
      · rw [velocity_curveSystem_inr (hsm j)]
        exact smul_ne_zero (by positivity) (hvel j _)
    · obtain ⟨b, hbt⟩ := exists_fromEnd_eq ht
      obtain ⟨f, hf, hf0, hne⟩ := hS i b
      refine ⟨f, hf, hf0, fun h0 => derivWithin_comp_arc_ne_zero (harc i) (hb i) b
        (htr i _ (fromEnd_zero_mem b)) hf hf0 hne ?_⟩
      have h1 := Link.derivWithin_comp_projIcc (f := fun s : Icc (0 : ℝ) 1 => f (arc i s)) t
      rw [derivWithin_congr (f := fun s => f (arc i s)) (fun s hs => by simp [projIcc_of_mem _ hs])
        (by simp)] at h1
      rw [hbt, h1]
      exact congrArg (fun A => A 1) h0

/-- **Properly immersed circles and arcs are proper immersions.**  In a manifold with boundary,
circles of period one and arcs on `[0, 1]` are a family in the sense of
`Canon.IsProperImmersionFamily` exactly when the curve system that they form is a proper
immersion. -/
theorem isProperImmersionFamily_iff_isProperImmersion {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [T2Space M] {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M} :
    Canon.IsProperImmersionFamily (𝓡∂ n) circle arc ↔
      ProperLink.IsProperImmersion (𝓡∂ n) (curveSystem circle arc) := by
  rw [isProperImmersion_curveSystem_iff]
  exact ⟨fun h => ⟨h, fun _ _ => isSmoothBoundaryAt_of_halfSpace _⟩, fun h => h.1⟩

end Published3.Links

end
