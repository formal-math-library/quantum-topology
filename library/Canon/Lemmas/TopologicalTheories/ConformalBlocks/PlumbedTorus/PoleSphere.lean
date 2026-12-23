/-
The round sphere as a Riemann sphere with coordinates at the poles of the third axis.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The sphere with coordinates at the north and south pole

The cyclic turn of the axes carries the atlas of `FarTopology.RoundSphere` to one whose coordinates
`u = (p₀ + i p₁) / (1 + p₂)` and `(p₀ - i p₁) / (1 - p₂) = 1 / u` are centred at the poles at which
`BordismB.SphereTorus` glues the sphere to a torus.

## Main definitions and results

* `FarTopology.PoleSphere.complexStructure`: the complex structure.
* `FarTopology.PoleSphere.trans_mem_maximalAtlas`: a chart followed by a holomorphic change.
-/

open Set Module BordismB FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.PoleSphere

open RoundSphere (Sign pos neg planeCoordinate)

attribute [local instance] RoundSphere.fact_finrank

/-- A chart of a Riemann surface followed by a holomorphic change of variable is a chart. -/
theorem trans_mem_maximalAtlas {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) {h : OpenPartialHomeomorph ℂ ℂ}
    (hh : DifferentiableOn ℂ h h.source) (hh' : DifferentiableOn ℂ h.symm h.target) :
    e ≫ₕ h ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    ((hh.contDiffOn h.open_source).contMDiffOn.comp
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left) fun _ hy => hy.2)
    ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      ((hh'.contDiffOn h.open_target).contMDiffOn.mono inter_subset_left) fun _ hu => hu.2)

/-- The sphere `S²`. -/
abbrev UnitSphere : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The cyclic turn `(p₀, p₁, p₂) ↦ (p₂, p₀, p₁)` of three-space. -/
def turn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)

/-- The coordinates of a turned point. -/
theorem turn_apply (p : EuclideanSpace ℝ (Fin 3)) :
    turn p 0 = p 2 ∧ turn p 1 = p 0 ∧ turn p 2 = p 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- The turn of the sphere. -/
def sphereTurn : UnitSphere ≃ₜ UnitSphere :=
  turn.toHomeomorph.subtype fun p => by simp

/-- The coordinate centred at the pole `(0, 0, σ)`. -/
def chart (σ : Sign) : OpenPartialHomeomorph UnitSphere ℂ :=
  sphereTurn.toOpenPartialHomeomorph ≫ₕ RoundSphere.poleChart σ

/-- The coordinate at the pole `(0, 0, σ)` in the coordinates of three-space. -/
theorem chart_apply (σ : Sign) (p : UnitSphere) :
    chart σ p = ((p.1 0 : ℂ) + (σ : ℝ) * p.1 1 * Complex.I) / ((1 + (σ : ℝ) * p.1 2 : ℝ) : ℂ) :=
  rfl

/-- A coordinate is defined off the opposite pole. -/
theorem mem_chart_source {σ : Sign} {p : UnitSphere} :
    p ∈ (chart σ).source ↔ 1 + (σ : ℝ) * p.1 2 ≠ 0 := by
  simp [chart, sphereTurn, turn_apply, RoundSphere.mem_poleChart_source]

/-- The two coordinates, as an atlas. -/
@[instance_reducible] def chartedSpace : ChartedSpace ℂ UnitSphere where
  atlas := range chart
  chartAt p := if 0 ≤ p.1 2 then chart pos else chart neg
  mem_chart_source p := by
    split_ifs with h <;> simp only [mem_chart_source, pos, neg] <;> linarith
  chart_mem_atlas p := by split_ifs <;> exact mem_range_self _

attribute [local instance] chartedSpace

/-- The two coordinates make the sphere a complex manifold. -/
theorem isManifold : IsManifold 𝓘(ℂ) ω UnitSphere := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  let := RoundSphere.chartedSpace
  have : IsManifold 𝓘(ℂ) ω UnitSphere := RoundSphere.isManifold
  have h := IsManifold.compatible_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (mem_range_self
        (f := RoundSphere.poleChart) σ))
    (IsManifold.subset_maximalAtlas (mem_range_self (f := RoundSphere.poleChart) τ))
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id_eq, id_eq, range_id, inter_univ] at h ⊢
  refine h.1.congr_mono (fun z _ => ?_) fun z hz => ?_
  · exact congrArg (RoundSphere.poleChart τ) (sphereTurn.apply_symm_apply _)
  · refine ⟨hz.1.1, ?_⟩
    simpa [chart] using hz.2

/-- The two coordinates are holomorphic charts. -/
theorem mem_maximalAtlas (σ : Sign) : chart σ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω UnitSphere :=
  haveI := isManifold
  IsManifold.subset_maximalAtlas ⟨σ, rfl⟩

/-- The sphere with the two coordinates is a Riemann surface. -/
theorem riemannSurface : RiemannSurface UnitSphere :=
  @RiemannSurface.mk _ _ chartedSpace isManifold inferInstance

/-- The turn of the sphere is smooth. -/
theorem contMDiff_sphereTurn : ContMDiff (𝓡 2) (𝓡 2) ∞ sphereTurn :=
  (turn.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _

/-- The inverse turn of the sphere is smooth. -/
theorem contMDiff_sphereTurn_symm : ContMDiff (𝓡 2) (𝓡 2) ∞ sphereTurn.symm :=
  (turn.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
    contMDiff_coe_sphere).codRestrict_sphere _

/-- The coordinates are smooth for the standard structure. -/
theorem contMDiffOn_chart (σ : Sign) : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (chart σ) (chart σ).source :=
  (RoundSphere.contMDiffOn_poleChart σ).comp contMDiff_sphereTurn.contMDiffOn fun _ hp => hp.2

/-- The inverse of a coordinate, on the plane. -/
def planeInverse (σ : Sign) (v : EuclideanSpace ℝ (Fin 2)) : UnitSphere :=
  sphereTurn.symm (RoundSphere.poleInverse σ (planeCoordinate v))

/-- The inverses of the coordinates are smooth. -/
theorem contMDiff_planeInverse (σ : Sign) : ContMDiff (𝓡 2) (𝓡 2) ∞ (planeInverse σ) :=
  contMDiff_sphereTurn_symm.comp ((RoundSphere.contMDiff_poleInverse σ).comp
    planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff)

/-- The inverses of the coordinates preserve the standard orientations. -/
theorem preservesAt_planeInverse (σ : Sign) (x : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2)
      (planeInverse σ) x := by
  have hm : ContMDiff (𝓡 2) (𝓡 2) ∞ fun v => RoundSphere.poleInverse σ (planeCoordinate v) :=
    (RoundSphere.contMDiff_poleInverse σ).comp
      planeCoordinate.toContinuousLinearEquiv.contDiff.contMDiff
  have h := (Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (hm.mdifferentiableAt (by simp))).1 (RoundSphere.preservesAt_poleInverse σ x)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    ((contMDiff_planeInverse σ).mdifferentiableAt (by simp))]
  refine lt_of_lt_of_eq h ?_
  simp only [Basis.det_apply]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  have hd : ∀ v, fderiv ℝ (fun y => (planeInverse σ y).1) x v =
      turn.symm (fderiv ℝ (fun y => (RoundSphere.poleInverse σ (planeCoordinate y)).1) x v) := by
    intro v
    rw [show (fun y => (planeInverse σ y).1) = turn.symm.toContinuousLinearEquiv ∘
      fun y => (RoundSphere.poleInverse σ (planeCoordinate y)).1 from rfl,
      ContinuousLinearEquiv.comp_fderiv]
    rfl
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hd]
  have hs : ∀ p : EuclideanSpace ℝ (Fin 3),
      turn.symm p 0 = p 1 ∧ turn.symm p 1 = p 2 ∧ turn.symm p 2 = p 0 := fun p => ⟨rfl, rfl, rfl⟩
  simp [Fin.cons, Fin.cases, Fin.induction, Fin.induction.go, planeInverse, sphereTurn, hs]
  ring

/-- The coordinates preserve the standard orientations. -/
theorem preservesAt_chart (σ : Sign) {p : UnitSphere} (hp : p ∈ (chart σ).source) :
    (Manifold.sphereOrientation 2).PreservesAt planeOrientation (chart σ) p := by
  obtain ⟨v, rfl⟩ : ∃ v, planeInverse σ v = p := by
    refine ⟨planeCoordinate.symm (chart σ p), ?_⟩
    simp only [planeInverse, LinearIsometryEquiv.apply_symm_apply]
    exact (chart σ).left_inv hp
  have he : chart σ ∘ planeInverse σ = planeCoordinate := funext fun y =>
    (congrArg (RoundSphere.poleChart σ) (sphereTurn.apply_symm_apply _)).trans
      (RoundSphere.poleCoordinate_poleInverse σ _)
  refine Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_planeInverse σ v) ?_
    ((contMDiffOn_chart σ).contMDiffAt ((chart σ).open_source.mem_nhds hp) |>.mdifferentiableAt
      (by simp)) ((contMDiff_planeInverse σ).mdifferentiableAt (by simp))
  rw [he]
  exact RoundSphere.preservesAt_planeCoordinate v

/-- The complex structure on the sphere. -/
def complexStructure : ComplexStructure (ClosedOrientedManifold.sphere 2) where
  chartedSpace := chartedSpace
  isRiemannSurface := riemannSurface
  contMDiffOn_chart := by
    rintro _ ⟨σ, rfl⟩
    exact contMDiffOn_chart σ
  preservesAt_chart := by
    rintro _ ⟨σ, rfl⟩ p hp
    exact preservesAt_chart σ hp

end FarTopology.PoleSphere

end
