/-
Framed curves of metrics with marked points and tangent vectors.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Canon.Lemmas.StableMappingClass.Recon.Framed.Trivialisation
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance

/-!
# Framed curves of metrics

A metric on an oriented surface, marked points and a nonzero tangent vector at each give a framed
curve: the complex structure identifies the tangent planes with the tangent lines.  Its class is
invariant under conformal homeomorphisms carrying the marks and the vectors.

## Main definitions

* `StableMappingClass.Recon.framedOfMetric`: the framed curve.

## Main results

* `StableMappingClass.Recon.IsIsothermalChart.curveDeriv_coe`: isothermal coordinates on vectors.
* `StableMappingClass.Recon.IsConformal.curveDeriv_isothermalMap`: the differential on vectors.
* `StableMappingClass.Recon.IsConformal.mk_framedOfMetric_eq`: the invariance.
-/

open Set Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X) {g : MetricField X} (hg : IsMetric g)

/-- A tangent vector of the surface as a tangent vector of the Riemann surface. -/
def tangentVector (x : X) (w : Plane) : ℂ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (isothermalChartAt o hg x) x w

/-- Nonzero vectors stay nonzero. -/
theorem tangentVector_ne_zero {x : X} {w : Plane} (hw : w ≠ 0) : tangentVector o hg x w ≠ 0 := by
  obtain ⟨-, hx, he⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) x
  exact fun h => hw ((he.isIsothermalAt x hx).bijective_mfderiv.1 (h.trans (map_zero _).symm))

/-- **The framed curve of a metric, marks and vectors.** -/
def framedOfMetric [T2Space X] [CompactSpace X] [ConnectedSpace X] {G n : ℕ}
    (hgen : Surface.genus X = G) (marks : Fin n → X) (hm : Injective marks)
    (hst : 3 ≤ 2 * G + n) (w : Fin n → Plane) (hw : ∀ j, w j ≠ 0) : FramedCurve G n :=
  ⟨structCurve o hg hgen marks hm hst, rfl, fun j => tangentVector o hg (marks j) (w j),
    fun j => tangentVector_ne_zero o hg (hw j)⟩

variable {o hg} in
/-- An isothermal coordinate is holomorphic, with the differential of the surface on vectors. -/
theorem IsIsothermalChart.curveDeriv_coe {e : OpenPartialHomeomorph X ℂ}
    (he : IsIsothermalChart o g e) {x : X} (hx : x ∈ e.source) (w : Plane) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (toIsothermal o hg).symm) (toIsothermal o hg x) ∧
      curveDeriv (e ∘ (toIsothermal o hg).symm) (toIsothermal o hg x) (tangentVector o hg x w) =
        mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x w := by
  obtain ⟨-, hx₀, he₀⟩ := isIsothermalChart_chartAt (o := o) (hg := hg) x
  set e₀ := isothermalChartAt o hg x
  have hz : e₀ x ∈ (e₀.symm.trans e).source := ⟨e₀.map_source hx₀, by
    change e₀.symm (e₀ x) ∈ e.source
    rwa [e₀.left_inv hx₀]⟩
  have hG := he₀.differentiableAt_transition he hz
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (toIsothermal o hg).symm) (toIsothermal o hg x) :=
    (mdifferentiableAt_iff (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) _ _).2
      ⟨(e.continuousAt hx).comp (toIsothermal o hg).symm.continuous.continuousAt,
        hG.differentiableWithinAt⟩
  refine ⟨hd, ?_⟩
  have hL : curveDeriv (e ∘ (toIsothermal o hg).symm) (toIsothermal o hg x) =
      fderiv ℂ (e ∘ e₀.symm) (e₀ x) := by
    rw [curveDeriv, hd.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hev : (e : X → ℂ) =ᶠ[𝓝 x] (e ∘ e₀.symm) ∘ e₀ := by
    filter_upwards [e₀.open_source.mem_nhds hx₀] with y hy
    simp [e₀.left_inv hy]
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x = (fderiv ℝ (e ∘ e₀.symm) (e₀ x)).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e₀ x) := by
    rw [hev.mfderiv_eq, mfderiv_comp x (hG.restrictScalars ℝ).mdifferentiableAt
      (he₀.isIsothermalAt x hx₀).1, mfderiv_eq_fderiv]
    rfl
  rw [hL, hcomp, hG.fderiv_restrictScalars ℝ]
  rfl

namespace IsConformal

variable {o hg} {Y : Type} [TopologicalSpace Y] [ChartedSpace Plane Y] [IsManifold (𝓡 2) ∞ Y]
  {o' : Manifold.Orientation (𝓡 2) Y} {g' : MetricField Y} {hg' : IsMetric g'} {f : X ≃ₜ Y}
  (h : IsConformal o o' g g' f)
include h

/-- The differential of a conformal homeomorphism on tangent vectors. -/
theorem curveDeriv_isothermalMap (x : X) (w : Plane) :
    curveDeriv (isothermalMap o hg o' hg' f) (toIsothermal o hg x) (tangentVector o hg x w) =
      tangentVector o' hg' (f x) (planeDeriv f x w) := by
  have e := mfderiv_isothermalMap (o := o) (hg := hg) (o' := o') (hg' := hg') (h.contMDiff x)
    (orientedModel o x w)
  rw [(hasMFDerivAt_real (h.mdifferentiable (toIsothermal o hg x))
    (L := curveDeriv (isothermalMap o hg o' hg' f) _) rfl).mfderiv] at e
  have key : ∀ (A : Plane →L[ℝ] ℂ) (τ : Plane ≃L[ℝ] ℂ) (u : Plane),
      A.comp (τ.symm : ℂ →L[ℝ] Plane) (τ u) = A u := fun A τ u => congrArg A (τ.symm_apply_apply u)
  exact ((congrArg (curveDeriv (isothermalMap o hg o' hg' f) (toIsothermal o hg x))
    (key _ (orientedModel o x) w)).symm.trans e).trans
      ((key (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (isothermalChartAt o' hg' (f x)) (f x))
        (orientedModel o' (f x)) _).trans (congrArg _ (congrArg (planeDeriv f x)
          ((orientedModel o x).symm_apply_apply w))))

/-- **The class of the framed curve is invariant.** -/
theorem mk_framedOfMetric_eq [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] {G n : ℕ} {hgen : Surface.genus X = G}
    {hgen' : Surface.genus Y = G} {m : Fin n → X} {m' : Fin n → Y} {hm : Injective m}
    {hm' : Injective m'} {hst : 3 ≤ 2 * G + n} {w w' : Fin n → Plane} {hw : ∀ j, w j ≠ 0}
    {hw' : ∀ j, w' j ≠ 0} (hmm : ∀ i, f (m i) = m' i)
    (hww : ∀ i, planeDeriv f (m i) (w i) = w' i) :
    FramedModuli.mk (framedOfMetric o hg hgen m hm hst w hw) =
      FramedModuli.mk (framedOfMetric o' hg' hgen' m' hm' hst w' hw') := by
  refine FramedModuli.mk_eq_mk_iff.2 ⟨{
    toEquiv := (((toIsothermal o hg).symm.trans f).trans (toIsothermal o' hg')).toEquiv
    mdifferentiable_toFun := h.mdifferentiable
    mdifferentiable_invFun := h.mdifferentiable_symm },
    ⟨?_, fun i => congrArg (toIsothermal o' hg') (hmm i).symm⟩, fun j => ?_⟩
  · simp [StableNodalCurve.nodePairs, framedOfMetric, structCurve]
  · change curveDeriv (isothermalMap o hg o' hg' f) (toIsothermal o hg (m j))
      (tangentVector o hg (m j) (w j)) = tangentVector o' hg' (m' j) (w' j)
    rw [h.curveDeriv_isothermalMap, hww, hmm]

end IsConformal

end StableMappingClass.Recon
