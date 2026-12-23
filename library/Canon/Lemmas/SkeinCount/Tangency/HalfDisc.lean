/-
Half-disc coordinates of a surface at a boundary point.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.BoundaryTurn
import Mathlib.RingTheory.Complex

/-!
# Half-disc coordinates at a boundary point

A chart at a boundary point of a Riemann surface with boundary, moved along the real line, gives
coordinates of the surface in the closed upper half of a disc.  They are smooth up to the diameter,
they preserve the orientation, and they carry `i` to vectors that point into the surface.

## Main results

* `SkeinsOnBranes.NodalMap.exists_isHalfDiscParam`: small half-disc coordinates exist.
-/

open Set Filter Topology EuclideanHalfSpace
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The complex coordinate of the model plane. -/
private def planeCoord : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 1) +
    (Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 0) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)

private theorem planeCoord_apply (v : EuclideanSpace ℝ (Fin 2)) : planeCoord v = ⟨v 1, v 0⟩ :=
  Complex.ext (by simp [planeCoord]) (by simp [planeCoord])

/-- The point of the model plane with given complex coordinate. -/
private def planePoint : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (ContinuousLinearMap.pi ![Complex.imCLM, Complex.reCLM])

private theorem planePoint_apply (w : ℂ) : planePoint w = WithLp.toLp 2 ![w.im, w.re] := by
  ext i
  fin_cases i <;> rfl

/-- The open upper half of the disc of radius `R`, with its diameter. -/
def openHalfDisc (R : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ 0 ≤ z.im}

/-- The half-disc with its diameter is the closure of an open set up to the outer circle. -/
theorem uniqueDiffOn_openHalfDisc {R : ℝ} (hR : 0 < R) : UniqueDiffOn ℝ (openHalfDisc R) := by
  have h : openHalfDisc R = Metric.ball 0 R ∩ {z | 0 ≤ z.im} := by
    ext z
    simp [openHalfDisc]
  refine uniqueDiffOn_convex (h ▸ (convex_ball _ _).inter
    (convex_halfSpace_ge (f := Complex.im) Complex.imLm.isLinear 0)) ⟨(R / 2 : ℝ) * Complex.I, ?_⟩
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖((R / 2 : ℝ) : ℂ) *
    Complex.I‖ < R by simp [abs_of_pos hR, hR]), (isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds (show 0 < (((R / 2 : ℝ) : ℂ) * Complex.I).im by simp [hR])]
    with z h1 h2 using ⟨h1, h2.le⟩

/-- Above its diameter the half-disc is open. -/
theorem openHalfDisc_mem_nhds {R : ℝ} {z : ℂ} (hz : ‖z‖ < R) (hi : 0 < z.im) :
    openHalfDisc R ∈ 𝓝 z := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz,
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with w h1 h2 using ⟨h1, h2.le⟩

section Chart

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The point whose complex coordinate in the chart `e` is `z + x₀`. -/
def halfDiscParam (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (x₀ : ℝ) (z : ℂ) : S :=
  e.symm (ofComplex (z + x₀))

/-- The derivative of half-disc coordinates, also at the points of the diameter. -/
def halfDiscDeriv (e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (x₀ R : ℝ) (z : ℂ) :
    ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (halfDiscParam e x₀) (openHalfDisc R) z

variable [BorderedRiemannSurface S]

/-- The point with a given complex coordinate depends smoothly on it up to the real line. -/
theorem contMDiffWithinAt_symm_ofComplex {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {z : ℂ} (hz : 0 ≤ z.im)
    (ht : ofComplex z ∈ e.target) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z => e.symm (ofComplex z)) {z | 0 ≤ z.im} z := by
  have hmaps : MapsTo planePoint {z : ℂ | 0 ≤ z.im} (range (𝓡∂ 2)) := fun w hw => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa [planePoint_apply] using hw
  have h : ofComplex = (𝓡∂ 2).symm ∘ planePoint := funext fun w => by
    rw [Function.comp_apply, planePoint_apply, ofComplex]
  refine ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds ht)).comp_contMDiffWithinAt z (f := ofComplex) ?_
  rw [h]
  exact ((𝓡∂ 2).contMDiffOn_symm (planePoint z) (hmaps hz)).comp z
    planePoint.contDiff.contMDiff.contMDiffAt.contMDiffWithinAt hmaps

/-- The complex coordinate of a chart is smooth. -/
theorem contMDiffAt_toComplex {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) {q : S} (hq : q ∈ e.source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun q => toComplex (e q)) q := by
  have h : (fun q => toComplex (e q)) = planeCoord ∘ (𝓡∂ 2) ∘ e := funext fun q => by
    rw [Function.comp_apply, planeCoord_apply]
    rfl
  rw [h]
  exact planeCoord.contDiff.contMDiff.contMDiffAt.comp q
    ((𝓡∂ 2).contMDiff.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he) hq))

variable {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
  (he : e ∈ atlas (EuclideanHalfSpace 2) S) {x₀ R : ℝ}
  (ht : ∀ z ∈ openHalfDisc R, ofComplex (z + x₀) ∈ e.target)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] in
include ht in
/-- The coordinate of the point with a given coordinate. -/
theorem toComplex_halfDiscParam {z : ℂ} (hz : z ∈ openHalfDisc R) :
    toComplex (e (halfDiscParam e x₀ z)) = z + x₀ := by
  rw [halfDiscParam, e.right_inv (ht z hz), toComplex_ofComplex (by simpa using hz.2)]

include he ht

/-- Half-disc coordinates are smooth up to the diameter. -/
theorem contMDiffOn_halfDiscParam :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (halfDiscParam e x₀) (openHalfDisc R) :=
  fun z hz => (contMDiffWithinAt_symm_ofComplex he (z := z + x₀) (by simpa using hz.2)
    (ht z hz)).comp z (f := fun z : ℂ => z + x₀)
      ((contDiff_id.add contDiff_const).contMDiff.contMDiffAt.contMDiffWithinAt)
      fun w hw => by simpa using hw.2

/-- Half-disc coordinates have the derivative `halfDiscDeriv`. -/
theorem hasMFDerivWithinAt_halfDiscParam {z : ℂ} (hz : z ∈ openHalfDisc R) :
    HasMFDerivWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (halfDiscParam e x₀) (openHalfDisc R) z
      (halfDiscDeriv e x₀ R z) :=
  ((contMDiffOn_halfDiscParam he ht z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt

/-- The derivative of half-disc coordinates in the direction of `i` is continuous. -/
theorem continuousOn_halfDiscDeriv_I (hR : 0 < R) : ContinuousOn
    (fun z => (⟨halfDiscParam e x₀ z, halfDiscDeriv e x₀ R z Complex.I⟩ : TangentBundle (𝓡∂ 2) S))
    (openHalfDisc R) := by
  have h1 : Continuous fun z : ℂ => (⟨z, Complex.I⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := by
    have h : Continuous fun z : ℂ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm
        (z, Complex.I) := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact h
  refine (((contMDiffOn_halfDiscParam he ht).continuousOn_tangentMapWithin (by simp)
    (uniqueDiffOn_openHalfDisc hR).uniqueMDiffOn).comp (s := openHalfDisc R) h1.continuousOn
      fun z hz => hz).congr fun z hz => ?_
  rw [halfDiscDeriv]
  rfl

/-- The derivative of half-disc coordinates is injective. -/
theorem injective_halfDiscDeriv {z : ℂ} (hz : z ∈ openHalfDisc R) {v : ℂ}
    (hv : halfDiscDeriv e x₀ R z v = 0) : v = 0 := by
  let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => toComplex (e q)) (halfDiscParam e x₀ z)
  have hc : ∀ w ∈ openHalfDisc R, w + (x₀ : ℂ) =
      ((fun q => toComplex (e q)) ∘ halfDiscParam e x₀) w := fun w hw =>
    (toComplex_halfDiscParam ht hw).symm
  have h1 : HasFDerivWithinAt (fun z : ℂ => z + x₀) (K.comp (halfDiscDeriv e x₀ R z))
      (openHalfDisc R) z :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 <|
      ((((contMDiffAt_toComplex he (e.map_target (ht z hz))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
          (hasMFDerivWithinAt_halfDiscParam he ht hz)).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall hc) (hc z hz))
  have h2 : K.comp (halfDiscDeriv e x₀ R z) = ContinuousLinearMap.id ℝ ℂ :=
    (uniqueDiffOn_openHalfDisc ((norm_nonneg z).trans_lt hz.1) z hz).eq h1
      ((hasFDerivWithinAt_id z (openHalfDisc R)).add_const (x₀ : ℂ))
  have h3 : K (halfDiscDeriv e x₀ R z v) = v := DFunLike.congr_fun h2 v
  rw [← h3, hv, map_zero]

/-- The derivative of half-disc coordinates is read in the preferred chart. -/
theorem hasFDerivWithinAt_halfDiscParam {z : ℂ} (hz : z ∈ openHalfDisc R) :
    HasFDerivWithinAt (fun w => (chartAt (EuclideanHalfSpace 2) (halfDiscParam e x₀ z)
      (halfDiscParam e x₀ w)).val) (halfDiscDeriv e x₀ R z) (openHalfDisc R) z := by
  have h := (hasMFDerivWithinAt_halfDiscParam he ht hz).2
  simpa only [writtenInExtChartAt, mfld_simps] using! h

/-- At the diameter half-disc coordinates carry `i` to a vector that points into the surface. -/
theorem halfDiscDeriv_I_pos {x : ℝ} (hx : |x| < R) : 0 < halfDiscDeriv e x₀ R x Complex.I 0 := by
  have hxs : (x : ℂ) ∈ openHalfDisc R := ⟨by simpa using hx, by simp⟩
  set D := halfDiscDeriv e x₀ R x
  set q := halfDiscParam e x₀ x with hq
  have hqb : (chartAt (EuclideanHalfSpace 2) q q).val 0 = 0 := by
    refine (mem_boundary_iff_chart (chart_mem_atlas _ q) (mem_chart_source _ q)).1 ?_
    refine (mem_boundary_iff_chart he (e.map_target (ht _ hxs))).2 ?_
    exact (congrArg Complex.im (toComplex_halfDiscParam ht hxs)).trans (by simp)
  have h1 : HasFDerivWithinAt (fun w : ℂ => (chartAt (EuclideanHalfSpace 2) q
      (halfDiscParam e x₀ w)).val 0) ((EuclideanSpace.proj 0).comp D) (openHalfDisc R) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt _
      (hasFDerivWithinAt_halfDiscParam he ht hxs)
  have hmin : IsLocalMinOn (fun w : ℂ => (chartAt (EuclideanHalfSpace 2) q
      (halfDiscParam e x₀ w)).val 0) (openHalfDisc R) x :=
    eventually_of_mem univ_mem fun w _ =>
      hqb.trans_le (chartAt (EuclideanHalfSpace 2) q (halfDiscParam e x₀ w)).2
  have hcone : ∀ y : ℂ, 0 ≤ y.im → y ∈ posTangentConeAt (openHalfDisc R) (x : ℂ) := fun y hy => by
    refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    have hc : Continuous fun t : ℝ => ‖(x : ℂ) + t • y‖ := by fun_prop
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc.continuousAt.eventually_lt_const
      (show ‖(x : ℂ) + (0 : ℝ) • y‖ < R by simpa using hx))] with t ht0 ht1
    refine ⟨ht1, ?_⟩
    simpa using mul_nonneg (le_of_lt ht0) hy
  have hI : 0 ≤ D Complex.I 0 := hmin.hasFDerivWithinAt_nonneg h1 (hcone _ (by simp))
  have hone : D 1 0 = 0 := hmin.hasFDerivWithinAt_eq_zero h1 (hcone _ (by simp)) (hcone _ (by simp))
  refine hI.lt_of_ne fun h0 => ?_
  have hker : D (((D Complex.I 1 : ℝ) : ℂ) - (D 1 1 : ℝ) * Complex.I) = 0 := by
    have h2 : D (((D Complex.I 1 : ℝ) : ℂ) - (D 1 1 : ℝ) * Complex.I) =
        (D Complex.I 1) • D 1 - (D 1 1) • D Complex.I := by
      rw [← map_smul, ← map_smul, ← map_sub]
      simp
    rw [h2]
    ext i
    fin_cases i
    · simp [← h0, hone]
    · simp [mul_comm]
  have h3 := injective_halfDiscDeriv he ht hxs hker
  have h4 : D 1 1 = 0 := by simpa using congrArg Complex.im h3
  refine one_ne_zero (injective_halfDiscDeriv he ht hxs (v := 1) (PiLp.ext fun i => ?_))
  fin_cases i
  · exact hone
  · exact h4

/-- Above the diameter half-disc coordinates preserve the orientation. -/
theorem det_halfDiscParam_pos {z : ℂ} (hz : z ∈ openHalfDisc R) (hi : 0 < z.im) :
    0 < LinearMap.det ((fderiv ℝ (toComplex ∘ chartAt (EuclideanHalfSpace 2)
      (halfDiscParam e x₀ z) ∘ halfDiscParam e x₀) z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  set q := halfDiscParam e x₀ z with hq
  set c := chartAt (EuclideanHalfSpace 2) q
  have hreal : HasFDerivAt (toComplex ∘ c ∘ halfDiscParam e x₀)
      (planeCoord.comp (halfDiscDeriv e x₀ R z)) z := by
    have h1 := planeCoord.hasFDerivAt.comp z
      ((hasFDerivWithinAt_halfDiscParam he ht hz).hasFDerivAt (openHalfDisc_mem_nhds hz.1 hi))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    exact (planeCoord_apply _).symm
  have hhol : DifferentiableAt ℂ (toComplex ∘ c ∘ halfDiscParam e x₀) z := by
    have h1 := (BorderedRiemannSurface.isHolomorphicInside e he c (chart_mem_atlas _ _))
    have h2 : DifferentiableAt ℂ (toComplex ∘ (c ∘ e.symm) ∘ ofComplex) (z + x₀) := by
      refine (h1 (z + x₀) ⟨by simpa using hi, ?_⟩).differentiableAt ?_
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨ht z hz, mem_chart_source _ q⟩
      · exact ((isOpen_lt continuous_const Complex.continuous_im).inter
          ((e.symm ≫ₕ c).open_source.preimage continuous_ofComplex)).mem_nhds
            ⟨by simpa using hi, by
              rw [mem_preimage, OpenPartialHomeomorph.trans_source]
              exact ⟨ht z hz, mem_chart_source _ q⟩⟩
    exact h2.comp z (f := fun w : ℂ => w + x₀) (differentiableAt_id.add_const _)
  have hdet : ∀ h : ℂ →L[ℂ] ℂ, LinearMap.det ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Complex.normSq (h 1) := fun h => by
    have h1 : ((h.restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (h 1) :=
      LinearMap.ext fun w => by
        show h w = h 1 * w
        rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [h1, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  have heq : fderiv ℝ (toComplex ∘ c ∘ halfDiscParam e x₀) z =
      (fderiv ℂ (toComplex ∘ c ∘ halfDiscParam e x₀) z).restrictScalars ℝ :=
    (hhol.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [heq, hdet]
  refine Complex.normSq_pos.2 fun h0 => one_ne_zero (injective_halfDiscDeriv he ht hz (v := 1) ?_)
  have h3 : planeCoord (halfDiscDeriv e x₀ R z 1) = 0 := by
    rw [← h0]
    exact DFunLike.congr_fun (hreal.fderiv.symm.trans heq) 1
  rw [planeCoord_apply, Complex.ext_iff] at h3
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h3.2
  · exact h3.1

end Chart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- The closed upper half of the disc of radius `R`. -/
def halfDisc (R : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}

/-- Half-disc coordinates `χ` of a surface at a boundary point, with their derivative `τ` in the
direction of `I`. -/
structure NodalMap.IsHalfDiscParam (u : NodalMap E X) (p : u.carrier) (R : ℝ) (χ : ℂ → u.carrier)
    (τ : ℂ → EuclideanSpace ℝ (Fin 2)) : Prop where
  pos : 0 < R
  map_zero : χ 0 = p
  injOn : InjOn χ (halfDisc R)
  continuousOn : ContinuousOn χ (halfDisc R)
  isOpen_image : ∀ r, r ≤ R → IsOpen (χ '' {z | ‖z‖ < r ∧ 0 ≤ z.im})
  mem_interior_iff : ∀ z ∈ halfDisc R, χ z ∈ (𝓡∂ 2).interior u.carrier ↔ 0 < z.im
  continuousOn_deriv : ContinuousOn
    (fun z => (⟨χ z, τ z⟩ : TangentBundle (𝓡∂ 2) u.carrier)) (halfDisc R)
  contMDiffAt : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ z
  mfderiv_I : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ z Complex.I : EuclideanSpace ℝ (Fin 2)) = τ z
  det_pos : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → 0 < LinearMap.det ((fderiv ℝ
    (toComplex ∘ chartAt (EuclideanHalfSpace 2) (χ z) ∘ χ) z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  inward : ∀ x : ℝ, |x| ≤ R → 0 < τ x 0
  hasMFDerivAt_real : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x : ℝ => χ x) 0
    (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1))

/-- Every boundary point has small half-disc coordinates. -/
theorem NodalMap.exists_isHalfDiscParam (u : NodalMap E X) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) {N : Set u.carrier} (hN : N ∈ 𝓝 p) :
    ∃ R χ τ, u.IsHalfDiscParam p R χ τ ∧ MapsTo χ (halfDisc R) N := by
  set e := chartAt (EuclideanHalfSpace 2) p with hedef
  have he : e ∈ atlas (EuclideanHalfSpace 2) u.carrier := chart_mem_atlas _ _
  have hps : p ∈ e.source := mem_chart_source _ p
  set x₀ := (toComplex (e p)).re with hx₀
  have hpx : toComplex (e p) = x₀ :=
    Complex.ext (by simp [hx₀]) (by simp [(mem_boundary_iff_chart he hps).1 hp])
  have hpo : ofComplex (x₀ : ℂ) = e p := by rw [← hpx, ofComplex_toComplex]
  have hcp : ContinuousAt (fun z : ℂ => ofComplex (z + x₀)) 0 :=
    (continuous_ofComplex.comp (continuous_id.add continuous_const)).continuousAt
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, ofComplex (z + x₀) ∈ e.target ∧ halfDiscParam e x₀ z ∈ N := by
    have h1 : ofComplex ((0 : ℂ) + x₀) ∈ e.target := by
      rw [zero_add, hpo]
      exact e.map_source hps
    refine (hcp.eventually_mem (e.open_target.mem_nhds h1)).and
      (((e.continuousAt_symm h1).comp (f := fun z : ℂ => ofComplex (z + x₀)) hcp).eventually_mem ?_)
    rw [Function.comp_apply, zero_add, hpo, e.left_inv hps]
    exact hN
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set R := ε / 2 with hR
  have hR0 : 0 < R := half_pos hε
  have ht : ∀ z ∈ openHalfDisc ε, ofComplex (z + x₀) ∈ e.target := fun z hz =>
    (hball z (by simpa using hz.1)).1
  have hsub : halfDisc R ⊆ openHalfDisc ε := fun z hz => ⟨hz.1.trans_lt (half_lt_self hε), hz.2⟩
  have hsub' : ∀ {z : ℂ}, ‖z‖ < R → 0 < z.im → z ∈ openHalfDisc ε := fun h h' => hsub ⟨h.le, h'.le⟩
  have hsmooth := contMDiffOn_halfDiscParam he ht
  refine ⟨R, halfDiscParam e x₀, fun z => halfDiscDeriv e x₀ ε z Complex.I,
    ⟨hR0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun z hz => (hball z (by simpa using (hsub hz).1)).2⟩
  · rw [halfDiscParam, zero_add, hpo, e.left_inv hps]
  · intro z hz w hw h
    have h1 := congrArg (fun q => toComplex (e q)) h
    simp only [toComplex_halfDiscParam ht (hsub hz), toComplex_halfDiscParam ht (hsub hw)] at h1
    exact add_right_cancel h1
  · exact hsmooth.continuousOn.mono hsub
  · intro r hr
    have himg : halfDiscParam e x₀ '' {z | ‖z‖ < r ∧ 0 ≤ z.im} =
        e.source ∩ (fun q => toComplex (e q)) ⁻¹' Metric.ball (x₀ : ℂ) r := by
      refine Subset.antisymm ?_ fun q hq => ⟨toComplex (e q) - x₀, ⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hz' : z ∈ openHalfDisc ε := hsub ⟨hz.1.le.trans hr, hz.2⟩
        refine ⟨e.map_target (ht z hz'), ?_⟩
        rw [mem_preimage, toComplex_halfDiscParam ht hz']
        simpa using hz.1
      · exact mem_ball_iff_norm.1 hq.2
      · show 0 ≤ (toComplex (e q) - x₀).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact (e q).2
      · rw [halfDiscParam, sub_add_cancel, ofComplex_toComplex, e.left_inv hq.1]
    rw [himg]
    exact (continuous_toComplex.comp_continuousOn e.continuousOn).isOpen_inter_preimage
      e.open_source Metric.isOpen_ball
  · intro z hz
    have h1 := mem_interior_iff_chart he (e.map_target (ht z (hsub hz)))
    have h2 := congrArg Complex.im (toComplex_halfDiscParam ht (hsub hz))
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at h2
    exact h1.trans (iff_of_eq (congrArg (0 < ·) h2))
  · exact (continuousOn_halfDiscDeriv_I he ht hε).mono hsub
  · exact fun z hz hi => (hsmooth z (hsub' hz hi)).contMDiffAt
      (openHalfDisc_mem_nhds (hsub' hz hi).1 hi)
  · intro z hz hi
    have := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℂ)) (I' := 𝓡∂ 2) (f := halfDiscParam e x₀)
      (openHalfDisc_mem_nhds (hsub' hz hi).1 hi)
    exact (DFunLike.congr_fun this Complex.I).symm
  · exact fun z hz hi => det_halfDiscParam_pos he ht (hsub' hz hi) hi
  · exact fun x hx => halfDiscDeriv_I_pos he ht (hx.trans_lt (half_lt_self hε))
  · have h0 : halfDiscParam e x₀ ((0 : ℝ) : ℂ) = p := by
      rw [Complex.ofReal_zero, halfDiscParam, zero_add, hpo, e.left_inv hps]
    have hreal : ∀ x : ℝ, |x| < ε → (x : ℂ) ∈ openHalfDisc ε := fun x hx =>
      ⟨by simpa using hx, by simp⟩
    have h1 : HasFDerivAt (fun x : ℝ => (e (halfDiscParam e x₀ x)).val)
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1)) 0 := by
      have h2 : HasFDerivAt (fun x : ℝ => planePoint ((x : ℂ) + x₀))
          (planePoint.comp Complex.ofRealCLM) 0 :=
        planePoint.hasFDerivAt.comp 0 (Complex.ofRealCLM.hasFDerivAt.add_const _)
      refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
      · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |(0 : ℝ)| < ε by simpa using hε)] with x hx
        rw [halfDiscParam, e.right_inv (ht x (hreal x hx)), planePoint_apply]
        have h3 := ofComplex_val (z := (x : ℂ) + x₀) (by simp)
        refine PiLp.ext fun i => ?_
        fin_cases i
        · exact h3.1
        · exact h3.2
      · ext i
        fin_cases i <;> simp [planePoint_apply]
    refine ⟨?_, ?_⟩
    · exact ((hsmooth.continuousOn _ (hreal 0 (by simpa using hε))).comp
        (Complex.continuous_ofReal.continuousAt (x := 0)).continuousWithinAt (s := {x | |x| < ε})
          fun x hx => hreal x hx).continuousAt ((isOpen_lt continuous_abs continuous_const).mem_nhds
            (show |(0 : ℝ)| < ε by simpa using hε))
    · have h4 : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (0 : ℝ) (fun x : ℝ => halfDiscParam e x₀ x) =
          fun x : ℝ => (e (halfDiscParam e x₀ x)).val := by
        ext1 x
        simp only [writtenInExtChartAt, h0, mfld_simps]
        rfl
      rw [h4]
      exact h1.hasFDerivWithinAt

end SkeinsOnBranes
