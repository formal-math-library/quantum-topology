/-
The periods of the holomorphic form of a complex torus.
-/
import Canon.TopologicalTheories.ConformalBlocks.Periods
import Canon.Lemmas.Bordism.TorusHomologyPairing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.TorusStructure
import Canon.Lemmas.SingularHomology.ChainSupport

/-!
# Periods on the torus

On the torus with the coordinate `ℓ t + 2 π i (s + k β t)` the differential of the coordinate is
a holomorphic form.  Its integrals along the two circles are `P + 2 π i k`, with `P` the period of
`ℓ`, and `2 π i`, and the circles are Poincaré dual to the winding class in the second direction
and to minus that in the first.

## Main results

* `FarTopology.PlumbedTorus.differential_mem_holomorphicForms`: the form is holomorphic.
* `FarTopology.PlumbedTorus.pathIntegral_differential`: its integral along a straight loop.
* `FarTopology.PlumbedTorus.isDualLoop_segmentOne`,
  `FarTopology.PlumbedTorus.isDualLoop_segmentTwo`: the circles are dual loops.
-/

open Set Filter CategoryTheory AlgebraicTopology FarTopology.ConformalBlocks
open Manifold (FlatTorus)
open Manifold.FlatTorus (pt projMap)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarTopology.PlumbedTorus

variable {k : ℤ}

/-- The complex charts, read on the closed oriented surface. -/
@[instance_reducible] def surfaceChartedSpace (k : ℤ) : ChartedSpace ℂ BordismB.flatTorus.carrier :=
  chartedSpace k

/-- The differential of the coordinate, which does not depend on the chart. -/
def differential (k : ℤ) : CovectorField (FlatTorus 2) :=
  fun q => coordinateDifferential (torusChart k (FlatTorus.lift q)) q

/-- Near a common point two coordinates differ by a constant. -/
theorem eventually_torusChart_sub {z z' : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2}
    (hq : q ∈ (torusChart k z).source) (hq' : q ∈ (torusChart k z').source) :
    ∀ᶠ x in 𝓝 q, torusChart k z' x = torusChart k z x + (torusChart k z' q - torusChart k z q) := by
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective q
  have h : ∀ᶠ u in 𝓝 v, torusChart k z' (FlatTorus.proj u) = torusChart k z (FlatTorus.proj u) +
      (torusChart k z' (FlatTorus.proj v) - torusChart k z (FlatTorus.proj v)) := by
    filter_upwards [eventually_torusChart hq, eventually_torusChart hq'] with u hu hu'
    linear_combination hu' - hu
  exact Filter.mem_of_superset (FlatTorus.isOpenMap_proj.image_mem_nhds h)
    (by rintro x ⟨u, hu, rfl⟩; exact hu)

/-- A coordinate is differentiable on the torus. -/
theorem mdifferentiableAt_torusChart {z : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2}
    (hq : q ∈ (torusChart k z).source) : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (torusChart k z) q :=
  ((contMDiffOn_torusChart z).contMDiffAt ((torusChart k z).open_source.mem_nhds hq))
    |>.mdifferentiableAt (by simp)

/-- Functions which differ near a point by a constant have the same differential there. -/
theorem coordinateDifferential_eq_of_sub_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {F G : X → ℂ} {c : ℂ} {q : X}
    (hG : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) G q) (h : ∀ᶠ x in 𝓝 q, F x = G x + c) :
    coordinateDifferential F q = coordinateDifferential G q :=
  (((hG.hasMFDerivAt.add (hasMFDerivAt_const c q)).congr_of_eventuallyEq h).mfderiv).trans
    (add_zero _)

/-- The form is the differential of every coordinate. -/
theorem differential_eq {z : EuclideanSpace ℝ (Fin 2)} {q : FlatTorus 2}
    (hq : q ∈ (torusChart k z).source) (v : TangentSpace (𝓡 2) q) :
    differential k q v = coordinateDifferential (torusChart k z) q v := by
  have hl : q ∈ (torusChart k (FlatTorus.lift q)).source := by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (FlatTorus.lift q)
  rw [differential, coordinateDifferential_eq_of_sub_eq (mdifferentiableAt_torusChart hq)
    (eventually_torusChart_sub hq hl)]

/-- The differential of a function which is `g ∘ e` near a point, with `g` holomorphic, is
`g' (e q) de`. -/
theorem coordinateDifferential_comp {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {F e : X → ℂ} {g : ℂ → ℂ} {q : X}
    (he : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e q) (hg : DifferentiableAt ℂ g (e q))
    (hF : F =ᶠ[𝓝 q] g ∘ e) (v : TangentSpace (𝓡 2) q) :
    coordinateDifferential F q v = deriv g (e q) * coordinateDifferential e q v := by
  unfold coordinateDifferential
  rw [hF.mfderiv_eq, mfderiv_comp q (hg.restrictScalars ℝ).mdifferentiableAt he,
    mfderiv_eq_fderiv]
  show fderiv ℝ g (e q) _ = _
  rw [hg.fderiv_restrictScalars ℝ]
  show fderiv ℂ g (e q) _ = _
  have hl : ∀ w : ℂ, fderiv ℂ g (e q) w = deriv g (e q) * w := fun w => by
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  exact hl _

/-- The differential of the coordinate is a holomorphic form. -/
theorem differential_mem_holomorphicForms (k : ℤ) :
    letI := chartedSpace k
    differential k ∈ holomorphicForms (FlatTorus 2) := by
  let := chartedSpace k
  intro e he
  have : IsManifold 𝓘(ℂ) ω (FlatTorus 2) := isManifold (k := k)
  have hchange : ∀ z, DifferentiableOn ℂ (e.symm ≫ₕ torusChart k z)
      (e.symm ≫ₕ torusChart k z).source :=
    fun z => by
      have h := IsManifold.compatible_of_mem_maximalAtlas he (mem_maximalAtlas z)
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
      simpa using h.1.differentiableOn (by simp)
  set f : ℂ → ℂ := fun u => deriv (fun w => torusChart k (FlatTorus.lift (e.symm u)) (e.symm w)) u
  have hlift : ∀ q : FlatTorus 2, q ∈ (torusChart k (FlatTorus.lift q)).source := fun q => by
    simpa only [FlatTorus.proj_lift] using proj_mem_torusChart_source (FlatTorus.lift q)
  have hloc : ∀ u ∈ e.target, ∀ z, e.symm u ∈ (torusChart k z).source →
      f u = deriv (fun w => torusChart k z (e.symm w)) u := by
    intro u hu z hz
    have h := (e.symm.continuousAt hu).eventually
      (eventually_torusChart_sub hz (hlift (e.symm u)))
    exact (Filter.EventuallyEq.deriv_eq h).trans (deriv_add_const _)
  refine ⟨f, ?_, fun x hx v => ?_⟩
  · rintro u ⟨x, hx, rfl⟩
    set z := FlatTorus.lift x
    have hu : e x ∈ (e.symm ≫ₕ torusChart k z).source :=
      ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hlift x⟩
    have hd := ((hchange z).deriv (e.symm ≫ₕ torusChart k z).open_source).differentiableAt
      ((e.symm ≫ₕ torusChart k z).open_source.mem_nhds hu)
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(e.symm ≫ₕ torusChart k z).open_source.mem_nhds hu] with w hw
    exact hloc w hw.1 z hw.2
  · set z := FlatTorus.lift x
    have hu : e x ∈ (e.symm ≫ₕ torusChart k z).source :=
      ⟨e.map_source hx.1, by simpa [e.left_inv hx.1] using hlift x⟩
    rw [differential_eq (hlift x), hloc (e x) hu.1 z hu.2]
    have hg : DifferentiableAt ℂ (fun w => torusChart k z (e.symm w)) (e x) :=
      (hchange z).differentiableAt ((e.symm ≫ₕ torusChart k z).open_source.mem_nhds hu)
    have hF : (torusChart k z : FlatTorus 2 → ℂ) =ᶠ[𝓝 x]
        (fun w => torusChart k z (e.symm w)) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hx.1] with y hy
      simp [e.left_inv hy]
    have hsym : DifferentiableAt ℂ ((torusChart k z).symm ≫ₕ e) (torusChart k z x) := by
      have h := IsManifold.compatible_of_mem_maximalAtlas (mem_maximalAtlas z) he
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
      exact (show DifferentiableOn ℂ ((torusChart k z).symm ≫ₕ e)
        ((torusChart k z).symm ≫ₕ e).source by simpa using h.1.differentiableOn (by simp))
        |>.differentiableAt (((torusChart k z).symm ≫ₕ e).open_source.mem_nhds
          ⟨(torusChart k z).map_source (hlift x), by
            simpa [(torusChart k z).left_inv (hlift x)] using hx.1⟩)
    have he' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) e x := by
      refine ((hsym.restrictScalars ℝ).mdifferentiableAt.comp x
        (mdifferentiableAt_torusChart (hlift x))).congr_of_eventuallyEq ?_
      filter_upwards [(torusChart k z).open_source.mem_nhds (hlift x)] with y hy
      simp [(torusChart k z).left_inv hy]
    exact coordinateDifferential_comp he' hg hF v

/-- The integral of the form along the image of a smooth path of the plane is the increase of the
coordinate. -/
theorem pathIntegral_differential {l : ℝ → EuclideanSpace ℝ (Fin 2)} (hl : ContDiff ℝ ∞ l) :
    pathIntegral (differential k) (FlatTorus.proj ∘ l) = (cylinder k) (l 1) - (cylinder k) (l 0) := by
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (FlatTorus.proj ∘ l) :=
    (FlatTorus.contMDiff_proj ∞).comp hl.contMDiff
  have hc : ContDiff ℝ ∞ ((cylinder k) ∘ l) := contDiff_cylinder.comp hl
  have hd : ∀ t, differential k (FlatTorus.proj (l t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (FlatTorus.proj ∘ l) t (1 : ℝ)) = deriv ((cylinder k) ∘ l) t := by
    intro t
    have hs := proj_mem_torusChart_source (k := k) (l t)
    rw [differential_eq hs]
    have h := mfderiv_comp_apply t (g := torusChart k (l t))
      (mdifferentiableAt_torusChart hs) (hp.mdifferentiableAt (by simp)) (1 : ℝ)
    refine h.symm.trans ?_
    rw [mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
    refine congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (Filter.EventuallyEq.fderiv_eq ?_)
    filter_upwards [hl.continuous.continuousAt.eventually (eventually_torusChart hs)] with s hs'
    simpa [torusChart_proj] using hs'
  unfold pathIntegral
  simp only [Function.comp_apply, hd]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (hc.differentiable (by simp)).differentiableAt)
    ((hc.continuous_deriv (by simp)).intervalIntegrable _ _)

/-- The straight path from the origin through `p`. -/
def segment (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • p

/-- A straight path through an integral point closes up in the torus after time one. -/
theorem periodic_segment {p : EuclideanSpace ℝ (Fin 2)} (hp : ∀ i, ∃ n : ℤ, p i = n) :
    Function.Periodic (FlatTorus.proj ∘ segment p) 1 := fun t => by
  refine (FlatTorus.proj_eq_proj_iff.2 fun i => ?_).symm
  obtain ⟨n, hn⟩ := hp i
  exact ⟨n, by simp [segment, hn, add_mul]⟩

/-- The straight loop through `p` is dual to every class dual to the side from `0` to `p`. -/
theorem isDualLoop_segment {p : EuclideanSpace ℝ (Fin 2)} (hp : ∀ i, ∃ n : ℤ, p i = n)
    {a : singularCohomologyB ℤ BordismB.flatTorus.carrier ℤ 1}
    (ha : BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) BordismB.flatTorus a
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1
        ((singularChainLinearEquivFinsupp ℤ (FlatTorus 2) 1).symm
          (affineChain (projMap 2) ![pt 0 0, p])))) :
    IsDualLoop BordismB.flatTorus a (FlatTorus.proj ∘ segment p) := by
  have hl : ContDiff ℝ ∞ (segment p) := contDiff_id.smul contDiff_const
  refine ⟨(FlatTorus.contMDiff_proj ∞).comp hl.contMDiff, periodic_segment hp,
    FlatTorus.continuous_proj.comp hl.continuous, ?_⟩
  refine (congrArg (fun c => BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1)
    BordismB.flatTorus a (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 2)) 1 c)) ?_).mpr ha
  refine (LinearEquiv.eq_symm_apply _).2
    ((singularChainLinearEquivFinsupp_ofSimplex _ _ _).trans ?_)
  refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (congrArg _ (ContinuousMap.ext fun s => ?_))
  refine congrArg FlatTorus.proj ?_
  ext i
  fin_cases i <;>
    simp [segment, simplexParameter, SingularSimplex.affine_apply, Fin.sum_univ_two, pt] <;>
    exact Or.inl rfl

/-- The circle in the first direction is dual to the second winding class. -/
theorem isDualLoop_segmentOne : IsDualLoop BordismB.flatTorus
    (Manifold.FlatTorus.windingClassTwo ℤ) (FlatTorus.proj ∘ segment (pt 1 0)) := by
  refine isDualLoop_segment (fun i => by
    fin_cases i <;> [exact ⟨1, by simp [pt]⟩; exact ⟨0, by simp [pt]⟩]) ?_
  have h := Manifold.FlatTorus.isPoincareDual_dualEquiv (Manifold.FlatTorus.windingClassTwo ℤ)
  rwa [Manifold.FlatTorus.dualEquiv_apply, Manifold.FlatTorus.dualMap_windingClassTwo] at h

/-- The circle in the second direction is dual to minus the first winding class. -/
theorem isDualLoop_segmentTwo : IsDualLoop BordismB.flatTorus
    (-Manifold.FlatTorus.windingClassOne ℤ) (FlatTorus.proj ∘ segment (pt 0 1)) := by
  refine isDualLoop_segment (fun i => by
    fin_cases i <;> [exact ⟨0, by simp [pt]⟩; exact ⟨1, by simp [pt]⟩]) ?_
  have h := Manifold.FlatTorus.isPoincareDual_dualEquiv (Manifold.FlatTorus.windingClassOne ℤ)
  rw [Manifold.FlatTorus.dualEquiv_apply, Manifold.FlatTorus.dualMap_windingClassOne] at h
  exact Eq.mp (congrArg (fun y => BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1)
    BordismB.flatTorus (-Manifold.FlatTorus.windingClassOne ℤ) y) (neg_neg _)) h.neg

end FarTopology.PlumbedTorus

end
