/-
Stein fillability does not depend on the coorientation of the contact structure.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Manifold3.SteinFillable
import Canon.Published3.RiemannSurface.Conjugate

/-!
# The conjugate of a complex surface

The charts of a complex surface followed by complex conjugation of both coordinates are the charts
of another complex surface.  The identity map between the two reverses multiplication by `i` and
keeps the orientation, so the complex tangencies of the levels of a function are the same planes
with the other coorientation.  Hence it does not matter by which of the two the boundary of a Stein
domain is cooriented.

## Main results

* `RefinedNotions.ConjugateCharts.hasMFDerivAt_of`: the differential of the identity map.
* `RefinedNotions.isSteinFillable_of_ker_eq`: on a connected manifold Stein fillability depends on the
  planes of the structure only.
-/

open scoped Manifold ContDiff Topology
open Set Module Manifold3 Published3

noncomputable section

namespace RefinedNotions

namespace ConjugateCharts

/-- Complex conjugation of both coordinates. -/
def bar : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  Complex.conjCLE.prodCongr Complex.conjCLE

theorem bar_bar (p : ℂ × ℂ) : bar (bar p) = p :=
  star_star p

theorem bar_I_smul_bar (p : ℂ × ℂ) : bar (Complex.I • bar p) = -(Complex.I • p) := by
  refine Prod.ext ?_ ?_ <;> simp [bar]

variable {V : Type*} [TopologicalSpace V]

/-- The chart `e` of a complex surface followed by complex conjugation of both coordinates. -/
def chart (e : OpenPartialHomeomorph V (ℂ × ℂ)) :
    OpenPartialHomeomorph (ConjugateSurface V) (ℂ × ℂ) :=
  (ConjugateSurface.of V).symm.transOpenPartialHomeomorph (e.transHomeomorph bar.toHomeomorph)

variable [ChartedSpace (ℂ × ℂ) V]

instance : ChartedSpace (ℂ × ℂ) (ConjugateSurface V) where
  atlas := chart '' atlas (ℂ × ℂ) V
  chartAt p := chart (chartAt (ℂ × ℂ) ((ConjugateSurface.of V).symm p))
  mem_chart_source p := mem_chart_source (ℂ × ℂ) ((ConjugateSurface.of V).symm p)
  chart_mem_atlas _ := mem_image_of_mem _ (chart_mem_atlas (ℂ × ℂ) _)

instance [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] : IsManifold 𝓘(ℂ, ℂ × ℂ) ω (ConjugateSurface V) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, ℂ × ℂ) ω _ ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  have hs : 𝓘(ℂ, ℂ × ℂ).symm ⁻¹' ((chart e).symm.trans (chart e')).source ∩
      Set.range 𝓘(ℂ, ℂ × ℂ) = bar ⁻¹' (e.symm.trans e').source := by
    rw [modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
    rfl
  rw [hs]
  have ho := (e.symm.trans e').open_source
  have h : ContDiffOn ℂ ω _ _ := ((contDiffGroupoid ω 𝓘(ℂ, ℂ × ℂ)).compatible he he').1
  simp only [mfld_simps, Function.comp_id, Function.id_comp, preimage_id, inter_univ] at h
  refine StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn
    (ho.preimage bar.continuous) fun z hz => ?_
  have h1 := ((h.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hz)).star_star
  rw [show star (bar z) = z from star_star z] at h1
  exact h1.differentiableWithinAt

/-- Near every point the identity map to the conjugate is complex conjugation in charts. -/
theorem writtenInExtChartAt_of (x : V) :
    writtenInExtChartAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) x (ConjugateSurface.of V)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ × ℂ) x x)] bar := by
  filter_upwards [(chartAt (ℂ × ℂ) x).open_target.mem_nhds (mem_chart_target (ℂ × ℂ) x)] with z hz
  exact congrArg bar ((chartAt (ℂ × ℂ) x).right_inv hz)

/-- Near every point the identity map back from the conjugate is complex conjugation in charts. -/
theorem writtenInExtChartAt_of_symm (x : ConjugateSurface V) :
    writtenInExtChartAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) x (ConjugateSurface.of V).symm
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℂ × ℂ) x x)] bar := by
  filter_upwards [(chartAt (ℂ × ℂ) x).open_target.mem_nhds (mem_chart_target (ℂ × ℂ) x)] with z hz
  exact (chartAt (ℂ × ℂ) ((ConjugateSurface.of V).symm x)).right_inv hz

variable (V) in
/-- The identity map to the conjugate surface is smooth. -/
theorem contMDiff_of : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (ConjugateSurface.of V) := fun x =>
  contMDiffAt_iff.2 ⟨(ConjugateSurface.of V).continuous.continuousAt,
    (bar.contDiff.contDiffAt.congr_of_eventuallyEq (writtenInExtChartAt_of x)).contDiffWithinAt⟩

variable (V) in
/-- The identity map from the conjugate surface is smooth. -/
theorem contMDiff_of_symm :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (ConjugateSurface.of V).symm := fun x =>
  contMDiffAt_iff.2 ⟨(ConjugateSurface.of V).symm.continuous.continuousAt,
    (bar.contDiff.contDiffAt.congr_of_eventuallyEq
      (writtenInExtChartAt_of_symm x)).contDiffWithinAt⟩

/-- The differential of the identity map to the conjugate surface is complex conjugation. -/
theorem hasMFDerivAt_of (x : V) : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ConjugateSurface.of V) x
    (bar : ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
  ⟨(ConjugateSurface.of V).continuous.continuousAt,
    (bar.hasFDerivAt.congr_of_eventuallyEq (writtenInExtChartAt_of x)).hasFDerivWithinAt⟩

/-- The differential of the identity map from the conjugate surface is complex conjugation. -/
theorem hasMFDerivAt_of_symm (x : ConjugateSurface V) : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
    (ConjugateSurface.of V).symm x (bar : ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
  ⟨(ConjugateSurface.of V).symm.continuous.continuousAt,
    (bar.hasFDerivAt.congr_of_eventuallyEq (writtenInExtChartAt_of_symm x)).hasFDerivWithinAt⟩

/-- The second derivative after complex conjugation. -/
theorem fderiv_fderiv_comp_bar {f : ℂ × ℂ → ℝ} {p : ℂ × ℂ} (hf : ContDiffAt ℝ 2 f (bar p))
    (v w : ℂ × ℂ) : fderiv ℝ (fderiv ℝ (f ∘ bar)) p v w =
      fderiv ℝ (fderiv ℝ f) (bar p) (bar v) (bar w) := by
  have h1 : fderiv ℝ (f ∘ bar) = fun q => (fderiv ℝ f (bar q)).comp (bar : ℂ × ℂ →L[ℝ] ℂ × ℂ) :=
    funext fun q => bar.comp_right_fderiv
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (bar p)) (bar p) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h3 := (h2.comp p bar.hasFDerivAt).clm_comp
    (hasFDerivAt_const (bar : ℂ × ℂ →L[ℝ] ℂ × ℂ) p)
  rw [h1]
  refine (congrArg (fun L => L v w) h3.fderiv).trans ?_
  simp

/-- Complex conjugation of both coordinates keeps the sign of a frame. -/
theorem isPositiveFrame_bar {u : Fin 4 → ℂ × ℂ} (h : IsSteinFillable.IsPositiveFrame u) :
    IsSteinFillable.IsPositiveFrame fun i => bar (u i) := by
  have h1 : (Matrix.of fun i => ![(bar (u i)).1.re, (bar (u i)).1.im, (bar (u i)).2.re,
      (bar (u i)).2.im]) = (Matrix.of fun i => ![(u i).1.re, (u i).1.im, (u i).2.re, (u i).2.im]) *
        Matrix.diagonal ![1, -1, 1, -1] := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases j <;> simp [bar]
  refine lt_of_lt_of_eq h ?_
  rw [h1, Matrix.det_mul, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The differential of a function on the conjugate surface. -/
theorem mfderiv_comp_of_symm {ρ : V → ℝ} {x : ConjugateSurface V}
    (h : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ ((ConjugateSurface.of V).symm x)) (v : ℂ × ℂ) :
    (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (ρ ∘ (ConjugateSurface.of V).symm) x v) =
      (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ ((ConjugateSurface.of V).symm x) (bar v)) :=
  congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L v)
    (h.hasMFDerivAt.comp x (hasMFDerivAt_of_symm x)).mfderiv

/-- The conjugate of a compact Stein domain is a compact Stein domain. -/
theorem isSteinDomain [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ρ : V → ℝ} {c : ℝ}
    (h : IsSteinFillable.IsSteinDomain ρ c) :
    IsSteinFillable.IsSteinDomain (ρ ∘ (ConjugateSurface.of V).symm) c := by
  refine ⟨h.1.comp (contMDiff_of_symm V), h.2.1, fun x hx v hv => ?_, fun x hx h0 => ?_⟩
  · set e := chartAt (ℂ × ℂ) ((ConjugateSurface.of V).symm x) with he
    set p := e ((ConjugateSurface.of V).symm x) with hp
    have h1 : ContDiffAt ℝ 2 (ρ ∘ e.symm) p := by
      have h2 := (h.1.contMDiffAt (x := e.symm p)).comp p
        ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_target.mem_nhds (mem_chart_target (ℂ × ℂ) _)))
      exact (contMDiffAt_iff_contDiffAt.1 h2).of_le (WithTop.coe_le_coe.2 le_top)
    have h2 (w : ℂ × ℂ) : fderiv ℝ (fderiv ℝ ((ρ ∘ e.symm) ∘ bar)) (bar p) w w =
        fderiv ℝ (fderiv ℝ (ρ ∘ e.symm)) p (bar w) (bar w) := by
      rw [fderiv_fderiv_comp_bar (by rwa [bar_bar]), bar_bar]
    have h3 := h.2.2.1 _ hx (bar v) (by simpa using hv)
    have h4 : bar (Complex.I • v) = -(Complex.I • bar v) := by
      conv_lhs => rw [← bar_bar v, bar_I_smul_bar]
    refine lt_of_lt_of_eq h3 ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (h2 v) (h2 (Complex.I • v))).symm
    rw [h4, map_neg, map_neg, neg_apply, neg_neg]
  · refine h.2.2.2 _ hx (ContinuousLinearMap.ext fun v => ?_)
    have h1 := mfderiv_comp_of_symm (x := x) (h.1.mdifferentiable (by simp) _) (bar v)
    refine ((congrArg _ (bar_bar v)).symm.trans h1.symm).trans ?_
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L (bar v)) h0

end ConjugateCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of a one-form at a point is a linear form. -/
theorem exists_covector (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (y : M) :
    ∃ a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ∀ v, a v = α y (fun _ => v) :=
  ⟨(show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from α y).toContinuousLinearMap 0 0,
    fun v => congrArg (α y) (funext fun i => by fin_cases i; rfl)⟩

open ConjugateCharts in
/-- A Stein fillable structure stays Stein fillable when its coorientation is reversed. -/
theorem isSteinFillable_of_reverse (h : IsSteinFillable o α) (hβ : IsContactForm o β)
    (hs : ∀ y v, 0 < β y (fun _ => v) ↔ α y (fun _ => v) < 0) : IsSteinFillable o β := by
  obtain ⟨-, V, _, _, _, _, ρ, c, ι, hρ, hι, hιs, hιi, hr, ho, ht⟩ := h
  have hd (y : M) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) (ConjugateSurface.of V ∘ ι) y =
      (bar : ℂ × ℂ →L[ℝ] ℂ × ℂ).comp (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y) :=
    ((hasMFDerivAt_of (ι y)).comp y (hιs.mdifferentiable (by simp) y).hasMFDerivAt).mfderiv
  have hρd := hρ.1.mdifferentiable (by simp)
  refine ⟨hβ, ConjugateSurface V, inferInstance, inferInstanceAs (T2Space V), inferInstance,
    inferInstance, ρ ∘ (ConjugateSurface.of V).symm, c, ConjugateSurface.of V ∘ ι,
    ConjugateCharts.isSteinDomain hρ, (ConjugateSurface.of V).isEmbedding.comp hι,
    (contMDiff_of V).comp hιs, fun y => ?_, ?_, fun y b hb n hn => ?_, fun y v => ?_⟩
  · rw [hd]
    exact bar.injective.comp (hιi y)
  · exact hr
  · have h1 := lt_of_lt_of_eq hn (mfderiv_comp_of_symm (hρd _) n)
    refine (congrArg IsSteinFillable.IsPositiveFrame (funext fun i => ?_)).mp
      (isPositiveFrame_bar (ho y b hb (bar n) h1))
    refine Fin.cases ?_ (fun j => ?_) i
    · exact bar_bar n
    · exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ => L _) (hd y)).symm
  · obtain ⟨a, ha⟩ := exists_covector α y
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
    let φ : ℂ × ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y)
    have h1 : (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (ρ ∘ (ConjugateSurface.of V).symm)
        (ConjugateSurface.of V (ι y)) (Complex.I • bar (L v) : ℂ × ℂ)) =
          φ (bar (Complex.I • bar (L v))) :=
      mfderiv_comp_of_symm (x := ConjugateSurface.of V (ι y)) (hρd _) _
    have h2 (u : EuclideanSpace ℝ (Fin 3)) : a u < 0 ↔ -φ (Complex.I • L u) < 0 := by
      have h3 : 0 < a (-u) ↔ φ (Complex.I • L (-u)) < 0 := (ha (-u)).symm ▸ ht y (-u)
      rwa [map_neg, map_neg, smul_neg, map_neg, neg_pos] at h3
    rw [bar_I_smul_bar, map_neg] at h1
    refine (hs y v).trans ((iff_of_eq (congrArg (· < 0) (ha v).symm)).trans ((h2 v).trans ?_))
    refine iff_of_eq (congrArg (· < 0) (h1.symm.trans ?_))
    exact congrArg (fun K : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ =>
      (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (ρ ∘ (ConjugateSurface.of V).symm)
        (ConjugateSurface.of V (ι y)) (Complex.I • K v : ℂ × ℂ))) (hd y).symm

/-- A smooth one-form depends continuously on the point when the vector has constant coordinates. -/
theorem continuousAt_apply_tangentCoordChange (hα : Manifold.IsSmoothForm (𝓡 3) α) (x : M)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ContinuousAt (fun y => α y (fun _ => tangentCoordChange (𝓡 3) x y y w)) x := by
  have h1 : ContinuousAt (fun z => Manifold.formInChartB (𝓡 3) x α z (fun _ => w))
      (extChartAt (𝓡 3) x x) :=
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      fun _ => w).continuous.continuousAt.comp ((hα x).continuousOn.continuousAt
        ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
  refine (h1.comp (continuousAt_extChartAt x)).congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x] with y hy
  exact congrArg (fun z => α z (fun _ => tangentCoordChange (𝓡 3) x z z w))
    ((extChartAt (𝓡 3) x).left_inv hy)

/-- **Stein fillability does not depend on the coorientation**: on a connected three-manifold it is
a property of the planes of the contact structure. -/
theorem isSteinFillable_of_ker_eq [PreconnectedSpace M] (h : IsSteinFillable o α)
    (hβ : IsContactForm o β) (hk : ∀ y v, α y (fun _ => v) = 0 → β y (fun _ => v) = 0) :
    IsSteinFillable o β := by
  have key (y : M) : ∃ c : ℝ, c ≠ 0 ∧ ∀ v, β y (fun _ => v) = c * α y (fun _ => v) := by
    obtain ⟨a, ha⟩ := exists_covector α y
    obtain ⟨b, hb⟩ := exists_covector β y
    obtain ⟨R, hR, -⟩ := (Reeb.existsUnique_isReebVector h.1 y).exists
    obtain ⟨R', hR', -⟩ := (Reeb.existsUnique_isReebVector hβ y).exists
    have h1 (v : EuclideanSpace ℝ (Fin 3)) : b v = b R * a v := by
      have h2 : b (v - a v • R) = 0 := (hb _).trans (hk y _ ((ha _).symm.trans (by
        rw [map_sub, map_smul, (ha R).trans hR, smul_eq_mul, mul_one, sub_self])))
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
      rw [h2, mul_comm]
    refine ⟨b R, fun h0 => ?_, fun v =>
      (hb v).symm.trans ((h1 v).trans (congrArg (b R * ·) (ha v)))⟩
    have h2 := (hb R').trans hR'
    rw [h1, h0, zero_mul] at h2
    exact zero_ne_one h2
  choose c hc hcβ using key
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨R, hR, -⟩ := (Reeb.existsUnique_isReebVector h.1 x).exists
    have h1 := continuousAt_apply_tangentCoordChange h.1.1 x R
    have h2 : α x (fun _ => tangentCoordChange (𝓡 3) x x x R) ≠ 0 := fun h0 =>
      one_ne_zero (hR.symm.trans ((congrArg (fun u => α x fun _ => u)
        (tangentCoordChange_self (I := 𝓡 3) (v := R) (mem_extChartAt_source x))).symm.trans h0))
    refine ((continuousAt_apply_tangentCoordChange hβ.1 x R).div h1 h2).congr ?_
    filter_upwards [h1.eventually_ne h2] with y hy
    exact (div_eq_iff hy).2 (hcβ y _)
  obtain hpos | ⟨y, hy⟩ := forall_or_exists_not fun y => 0 < c y
  · obtain ⟨-, V, i₁, i₂, i₃, i₄, ρ, r, ι, hρ, hι, hιs, hιi, hr, ho, ht⟩ := h
    refine ⟨hβ, V, i₁, i₂, i₃, i₄, ρ, r, ι, hρ, hι, hιs, hιi, hr, ho, fun y v => ?_⟩
    exact (iff_of_eq (congrArg (0 < ·) (hcβ y v))).trans
      ((mul_pos_iff_of_pos_left (hpos y)).trans (ht y v))
  · have hneg (z : M) : c z < 0 := by
      by_contra hz
      obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨y, not_lt.1 hy⟩
        ⟨z, not_lt.1 hz⟩
      exact hc w hw
    refine isSteinFillable_of_reverse h hβ fun y v => ?_
    rw [hcβ]
    exact ⟨fun hv => neg_of_mul_pos_right hv (hneg y).le, mul_pos_of_neg_of_neg (hneg y)⟩

end RefinedNotions
