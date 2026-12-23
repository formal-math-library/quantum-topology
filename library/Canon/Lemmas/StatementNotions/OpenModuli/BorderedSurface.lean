/-
Riemann surfaces with boundary as smooth surfaces with complex structures on their tangent planes.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.HalfTurn
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Complex structures of Riemann surfaces with boundary

In holomorphic charts multiplication by `i` does not depend on the chart, so it is a smooth complex
structure on the tangent planes, up to the boundary.  Smooth maps that are holomorphic inside
respect it.

## Main results

* `StatementNotions.OpenModuli.contMDiff_timesI`: the complex structure of a Riemann surface
  with boundary is smooth.
* `StatementNotions.OpenModuli.mfderiv_timesI`: smooth maps that are holomorphic inside respect it.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

/-- Multiplication by `i` on the plane. -/
def timesI : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toComplex.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp toComplex.toContinuousLinearMap)

theorem toComplex_timesI (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (timesI v) = Complex.I * toComplex v :=
  toComplex.apply_symm_apply _

theorem timesI_apply (v : EuclideanSpace ℝ (Fin 2)) : timesI v = !₂[v 1, -v 0] := by
  apply toComplex.injective
  rw [toComplex_timesI, toComplex_apply, toComplex_apply]
  apply Complex.ext <;> simp

theorem timesI_timesI (v : EuclideanSpace ℝ (Fin 2)) : timesI (timesI v) = -v := by
  apply toComplex.injective
  rw [toComplex_timesI, toComplex_timesI, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    map_neg]

theorem ofComplex_toComplex (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanHalfSpace.ofComplex (toComplex v) = (𝓡∂ 2).symm v :=
  congrArg (𝓡∂ 2).symm (by ext i; fin_cases i <;> rfl)

theorem toComplex_symm_toComplex (w : EuclideanHalfSpace 2) :
    toComplex.symm (EuclideanHalfSpace.toComplex w) = (𝓡∂ 2) w :=
  toComplex.symm_apply_eq.2 rfl

theorem halfSpace_symm_val (y : EuclideanHalfSpace 2) : (𝓡∂ 2).symm y.1 = y := (𝓡∂ 2).left_inv y

theorem halfSpace_val_symm {v : EuclideanSpace ℝ (Fin 2)} (h : 0 ≤ v 0) : ((𝓡∂ 2).symm v).1 = v :=
  (𝓡∂ 2).right_inv ⟨⟨v, h⟩, rfl⟩

theorem continuous_ofComplex : Continuous EuclideanHalfSpace.ofComplex :=
  (𝓡∂ 2).continuous_symm.comp toComplex.symm.continuous

section Model

variable {F : EuclideanHalfSpace 2 → EuclideanHalfSpace 2} {s : Set (EuclideanHalfSpace 2)}
  (hs : IsOpen s) (hF : BorderedRiemannSurface.IsHolomorphicInside F s)
include hs hF

/-- A map of the half-plane that is holomorphic inside has complex linear derivatives there. -/
theorem fderivWithin_comp_timesI_of_pos {y : EuclideanHalfSpace 2} (hy : y ∈ s)
    (h0 : 0 < y.1 0) :
    (fderivWithin ℝ ((𝓡∂ 2) ∘ F ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) y.1).comp timesI =
      timesI.comp (fderivWithin ℝ ((𝓡∂ 2) ∘ F ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) y.1) := by
  set G := EuclideanHalfSpace.toComplex ∘ F ∘ EuclideanHalfSpace.ofComplex with hG
  have hf : (𝓡∂ 2) ∘ F ∘ (𝓡∂ 2).symm = toComplex.symm ∘ G ∘ toComplex :=
    funext fun v => by
      simp only [hG, Function.comp_apply, ofComplex_toComplex, toComplex_symm_toComplex]
  have hopen : IsOpen {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ s} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (hs.preimage continuous_ofComplex)
  have hz : toComplex y.1 ∈ {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ s} :=
    ⟨h0, by rwa [ofComplex_toComplex, halfSpace_symm_val]⟩
  have hd := (hF.differentiableAt (hopen.mem_nhds hz)).hasFDerivAt
  have hfy := (toComplex.symm.hasFDerivAt).comp y.1
    ((hd.restrictScalars ℝ).comp _ toComplex.hasFDerivAt)
  have hr : range (𝓡∂ 2) ∈ 𝓝 y.1 :=
    mem_of_superset ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0)).mem_nhds h0)
        fun v hv => ⟨⟨v, le_of_lt hv⟩, rfl⟩
  rw [hf, fderivWithin_of_mem_nhds hr, hfy.fderiv]
  ext1 v
  apply toComplex.injective
  simp [toComplex_timesI, mul_assoc]

/-- A smooth map of the half-plane that is holomorphic inside has complex linear derivatives up to
the boundary. -/
theorem fderivWithin_comp_timesI {y : EuclideanHalfSpace 2} (hy : y ∈ s)
    (hd : ContDiffWithinAt ℝ 2 ((𝓡∂ 2) ∘ F ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) y.1) :
    (fderivWithin ℝ ((𝓡∂ 2) ∘ F ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) y.1).comp timesI =
      timesI.comp (fderivWithin ℝ ((𝓡∂ 2) ∘ F ∘ (𝓡∂ 2).symm) (range (𝓡∂ 2)) y.1) := by
  have hD := (hd.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by norm_num)
    (mem_range_self y)).continuousWithinAt
  let p : ℝ → EuclideanHalfSpace 2 := fun t => (𝓡∂ 2).symm (y.1 + t • !₂[1, 0])
  have hp0 : ∀ t, 0 < t → (p t).1 0 = y.1 0 + t := fun t ht => by
    have h : (y.1 + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) 0 = y.1 0 + t := by simp
    rw [halfSpace_val_symm (h.symm ▸ add_nonneg y.2 ht.le), h]
  have hp : Tendsto p (𝓝[>] 0) (𝓝 y) := by
    refine (Continuous.tendsto' ?_ 0 y ?_).mono_left nhdsWithin_le_nhds
    · exact (𝓡∂ 2).continuous_symm.comp (by fun_prop)
    · simp [p, halfSpace_symm_val]
  have hD' := hD.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨((𝓡∂ 2).continuous.tendsto y).comp hp, .of_forall fun _ => mem_range_self _⟩)
  let c := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))
  refine tendsto_nhds_unique (((c.flip timesI).continuous.tendsto _).comp hD')
    ((((c timesI).continuous.tendsto _).comp hD').congr' ?_)
  filter_upwards [hp.eventually (hs.mem_nhds hy), self_mem_nhdsWithin] with t ht h0
  exact (fderivWithin_comp_timesI_of_pos hs hF ht
    ((hp0 t h0).symm ▸ add_pos_of_nonneg_of_pos y.2 h0)).symm

end Model

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- A smooth map of Riemann surfaces with boundary that is holomorphic inside has complex linear
derivatives up to the boundary. -/
theorem mfderiv_timesI {f : M → N} {x : M} (hf : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 2 f x)
    {s : Set (EuclideanHalfSpace 2)} (hs : IsOpen s) (hx : chartAt (EuclideanHalfSpace 2) x x ∈ s)
    (hF : BorderedRiemannSurface.IsHolomorphicInside (chartAt (EuclideanHalfSpace 2) (f x) ∘ f ∘
      (chartAt (EuclideanHalfSpace 2) x).symm) s) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) f x (timesI v) =
      timesI (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) := by
  have h := (hf.mdifferentiableAt (by norm_num)).mfderiv
  exact (DFunLike.congr_fun h _).trans ((DFunLike.congr_fun (fderivWithin_comp_timesI hs hF hx
    (contMDiffAt_iff.1 hf).2) v).trans (congrArg timesI (DFunLike.congr_fun h v).symm))

section Structure

variable [BorderedRiemannSurface M]

/-- Changes of charts have complex linear derivatives. -/
theorem coordChange_timesI (e e' : atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ e.1.source)
    (hx' : x ∈ e'.1.source) (v : EuclideanSpace ℝ (Fin 2)) :
    (tangentBundleCore (𝓡∂ 2) M).coordChange e e' x (timesI v) =
      timesI ((tangentBundleCore (𝓡∂ 2) M).coordChange e e' x v) := by
  have : IsManifold (𝓡∂ 2) 2 M := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  refine DFunLike.congr_fun (fderivWithin_comp_timesI (F := e'.1 ∘ e.1.symm) (y := e.1 x)
    (e.1.symm ≫ₕ e'.1).open_source
    (BorderedRiemannSurface.isHolomorphicInside e.1 e.2 e'.1 e'.2) ?_ ?_) v
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.1.map_source hx, by rwa [mem_preimage, e.1.left_inv hx]⟩
  · exact (𝓡∂ 2).contDiffWithinAt_extendCoordChange' (IsManifold.subset_maximalAtlas e.2)
      (IsManifold.subset_maximalAtlas e'.2) hx hx'

/-- The complex structure of a Riemann surface with boundary, in every chart the multiplication by
`i`, is smooth. -/
theorem contMDiff_timesI {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] :
    ContMDiff (I.prod (𝓡∂ 2))
      ((𝓡∂ 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) ∞
      fun p : B × M => Bundle.TotalSpace.mk'
        (E := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) p.2 timesI := fun p => by
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ?_⟩
  refine (contMDiffAt_const (c := timesI)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually
    ((chartAt (EuclideanHalfSpace 2) p.2).open_source.mem_nhds (mem_chart_source _ _))] with q hq
  have hq' := mem_chart_source (EuclideanHalfSpace 2) q.2
  refine (inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓡∂ 2) (N := B × M) Prod.snd
    Prod.snd (fun _ => timesI) (x₀ := p) (x := q) hq hq).trans ?_
  refine ContinuousLinearMap.ext fun v => (coordChange_timesI _ _ hq' hq _).trans
    (congrArg timesI ?_)
  exact ((tangentBundleCore (𝓡∂ 2) M).coordChange_comp (achart _ p.2) (achart _ q.2)
    (achart _ p.2) q.2 ⟨⟨hq, hq'⟩, hq⟩ v).trans
      ((tangentBundleCore (𝓡∂ 2) M).coordChange_self (achart _ p.2) q.2 hq v)

/-- An open part of a Riemann surface with boundary is one. -/
theorem borderedRiemannSurface_opens (U : TopologicalSpace.Opens M) : BorderedRiemannSurface U where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside c hc c' hc' := by
    rcases isEmpty_or_nonempty U with hU | hU
    · exact fun z _ => (hU.false (c.symm (EuclideanHalfSpace.ofComplex z))).elim
    obtain ⟨a, rfl⟩ := TopologicalSpace.Opens.chart_eq hU hc
    obtain ⟨a', rfl⟩ := TopologicalSpace.Opens.chart_eq hU hc'
    set f := chartAt (EuclideanHalfSpace 2) (a : M)
    refine ((BorderedRiemannSurface.isHolomorphicInside f (chart_mem_atlas _ _)
      (chartAt (EuclideanHalfSpace 2) (a' : M)) (chart_mem_atlas _ _)).mono ?_).congr ?_
    · rintro z ⟨hz, hzt, hzs⟩
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hzs
      refine ⟨hz, f.subtypeRestr_target_subset hU hzt, ?_⟩
      show f.symm _ ∈ (chartAt (EuclideanHalfSpace 2) (a' : M)).source
      rw [← f.subtypeRestr_symm_apply hU hzt]
      exact hzs
    · rintro z ⟨hz, hzt, -⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.subtypeRestr_coe, domRestrict_apply]
      rw [← f.subtypeRestr_symm_apply hU hzt]
      rfl

end Structure

end StatementNotions.OpenModuli

end
