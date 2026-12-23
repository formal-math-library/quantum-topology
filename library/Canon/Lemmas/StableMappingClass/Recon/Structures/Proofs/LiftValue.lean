/-
The framed curves of a lift, and continuity of the map from orbits to framed curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.MetricFamilies
import Canon.Lemmas.StableMappingClass.Recon.Structures.ConformalMetric
import Canon.Lemmas.StableMappingClass.Recon.Structures.Proofs.Lift

/-!
# The value of a lift

The class of the framed curve at one parameter of a family of normalised metrics varies
continuously.  For a lift of a family of framed curves, with a model that is the identity to
first order at the centres, it is the given family.

## Main results

* `StableMappingClass.Recon.continuous_orbitPoint`: continuity.
* `StableMappingClass.Recon.IsFibreMap.mk_framedOfMetric_eq`: the curve of an adapted map.
* `StableMappingClass.Recon.IsLift.orbitPoint_eq`: the value of a lift.
-/

open Set Filter Topology Function Metric HigherBord StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint simplexPoint_val)

/-- A preferred chart of a curve leaves the differential of a map unchanged. -/
theorem curveDeriv_chart_comp {P R : Type} [TopologicalSpace P] [ChartedSpace ℂ P]
    [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R] {E : P → R} {p : P}
    (hE : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E p) :
    curveDeriv (chartAt ℂ (E p) ∘ E) p = curveDeriv E p := by
  have h1 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (E p)) (E p) (ContinuousLinearMap.id ℂ ℂ) :=
    hasMFDerivAt_extChartAt (I := 𝓘(ℂ)) (mem_chart_source ℂ (E p)) |>.congr_mfderiv
      mfderiv_extChartAt_self
  exact (h1.comp p hE.hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.id_comp _)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {o' : Manifold.Orientation (𝓡 2) X} {G n d l : ℕ} {κ : QuantumRep.Capping S X n}
  {g₀ : MetricField X} (hgen : Surface.genus X = G) (hst : 3 ≤ 2 * G + n)

/-- **The class of the framed curve of a family of normalised metrics is continuous.** -/
theorem continuous_orbitPoint (κ : QuantumRep.Capping S X n)
    {g : X → ExtSimplex l → PlaneForm} (hg : (metricClass g₀).good l g) :
    Continuous (orbitPoint κ o' hgen hst hg) := by
  let ι : ExtSimplex l → (univ : Set (Fin (l + 1) → ℝ)) := fun s => ⟨s.1, mem_univ _⟩
  have hc := (continuous_mk_framedOfMetric o' hgen (injective_capMark κ) hst isOpen_univ hg.1
    (capVector_ne_zero κ)).comp
      (show Continuous ι from continuous_subtype_val.subtype_mk _)
  refine hc.congr fun s => ?_
  have key : ∀ (h h' : MetricField X) (hh : IsMetric h) (hh' : IsMetric h'), h = h' →
      FramedModuli.mk (framedOfMetric o' hh hgen (capMark κ) (injective_capMark κ) hst
        (capVector κ) (capVector_ne_zero κ)) =
      FramedModuli.mk (framedOfMetric o' hh' hgen (capMark κ) (injective_capMark κ) hst
        (capVector κ) (capVector_ne_zero κ)) := by
    rintro h h' hh hh' rfl
    rfl
  exact key _ _ _ (isMetric_of_good hg s)
    (funext fun x => congrArg (g x) (simplexPoint_val s))

variable {K : Set (FramedModuli G n)} {μ : MarkCoordinates d K} {lam : Fin n → Plane → ℂ}

/-- **An adapted map gives the framed curve.** -/
theorem IsFibreMap.mk_framedOfMetric_eq {g : MetricField X} (hg : IsMetric g)
    {X₀ : FramedCurve G n} {f : X ≃ₜ X₀.curve.carrier}
    (hf : IsFibreMap o' κ μ lam g X₀ f) (hK : FramedModuli.mk X₀ ∈ K)
    (hlam : ∀ j, lam j 0 = 0) (hlam' : ∀ j, ∃ T : Plane →L[ℝ] ℂ,
      HasFDerivAt (lam j) T 0 ∧ T (planeBasis 0) = 1) :
    FramedModuli.mk (framedOfMetric o' hg hgen (capMark κ) (injective_capMark κ) hst
      (capVector κ) (capVector_ne_zero κ)) = FramedModuli.mk X₀ := by
  have hdet : ∀ x, 0 < (coordDeriv o' (chartAt ℂ (f x) ∘ f) x).det := fun x =>
    (hf.isIsothermalAt x).2.1
  obtain ⟨g₁, hg₁, hch⟩ := exists_metric_isIsothermalChart o' f hf.contMDiff hdet
  have hscale : ∀ x, ∃ c > (0 : ℝ), g x = c • g₁ x := fun x =>
    (hf.isIsothermalAt x).exists_eq_smul ((hch _ (chart_mem_atlas ℂ (f x))).isIsothermalAt x
      ⟨trivial, mem_chart_source ℂ (f x)⟩)
  have hchart : ∀ e ∈ atlas ℂ X₀.curve.carrier,
      IsIsothermalChart o' g (f.toOpenPartialHomeomorph.trans e) := fun e he =>
    ⟨(hch e he).contMDiffOn, fun x hx => by
      obtain ⟨c, hc, hcx⟩ := hscale x
      exact ((hch e he).isIsothermalAt x hx).of_smul hc hcx⟩
  let P := IsothermalSurface o' hg
  let F : P ≃ₜ X₀.curve.carrier := (toIsothermal o' hg).symm.trans f
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.symm := by
    refine ⟨fun p => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := (toIsothermal o' hg).surjective p
      set c := chartAt ℂ (f x)
      have hc : f x ∈ c.source := mem_chart_source ℂ _
      have h1 := mdifferentiableAt_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le
        (m := 1) le_top (mem_maximalAtlas_of_isIsothermalChart (hg := hg)
          (hchart c (chart_mem_atlas ℂ _)))) (x := toIsothermal o' hg x) ⟨trivial, hc⟩
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c (f x)) :=
        (mdifferentiable_chart (I := 𝓘(ℂ)) (f x)).mdifferentiableAt_symm (c.map_source hc)
      refine (h2.comp (toIsothermal o' hg x) h1).congr_of_eventuallyEq ?_
      filter_upwards [F.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hc)]
        with q hq
      exact (c.left_inv hq).symm
    · set c := chartAt ℂ y
      have hc : y ∈ c.source := mem_chart_source ℂ _
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c y :=
        (mdifferentiable_chart (I := 𝓘(ℂ)) y).mdifferentiableAt hc
      have h2 := (contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1)
        (IsManifold.maximalAtlas_subset_of_le (m := 1) le_top
          (mem_maximalAtlas_of_isIsothermalChart (hg := hg) (hchart c (chart_mem_atlas ℂ _))))
        (x := c y) ⟨c.map_source hc, trivial⟩).mdifferentiableAt one_ne_zero
      refine (h2.comp y h1).congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hc] with q hq
      exact congrArg f.symm (c.left_inv hq).symm
  let b : RiemannSurface.Biholomorph P X₀.curve.carrier := ⟨F.toEquiv, hF.1, hF.2⟩
  have hmark : ∀ j, f (capMark κ j) = X₀.curve.mark j := fun j => by
    obtain ⟨h1, h2⟩ := hf.adapted j 0 (by simp)
    exact μ.injOn X₀ hK j h1 (μ.mark_mem X₀ hK j)
      ((h2.trans (hlam j)).trans (μ.coord_mark X₀ hK j).symm)
  refine FramedModuli.mk_eq_mk_iff.2 ⟨b, Moduli.isNodalIso_of_equiv (finCongr X₀.nodes_eq.symm)
    (fun k => Fin.elim0 k) fun j => (hmark j).symm, fun j => ?_⟩
  set x := capMark κ j
  obtain ⟨-, hv⟩ := (hchart _ (chart_mem_atlas ℂ (f x))).curveDeriv_coe (hg := hg)
    (x := x) ⟨trivial, mem_chart_source ℂ (f x)⟩ (capVector κ j)
  change curveDeriv F (toIsothermal o' hg x) (tangentVector o' hg x (capVector κ j)) = X₀.vector j
  have hFx : F (toIsothermal o' hg x) = f x := rfl
  rw [← curveDeriv_chart_comp (hF.1 _), hFx]
  refine hv.trans ?_
  -- the differential of `f` at the centre takes the vector of the disc to that of the curve
  obtain ⟨T, hT, hT1⟩ := hlam' j
  have hfd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f x := (hf.contMDiff x).mdifferentiableAt (by simp)
  have hchd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (f x)) (f x)
      (ContinuousLinearMap.id ℝ ℂ) :=
    hasMFDerivAt_extChartAt (I := 𝓘(ℝ, ℂ)) (mem_chart_source ℂ (f x)) |>.congr_mfderiv
      mfderiv_extChartAt_self
  obtain ⟨A, hA⟩ : ∃ A : Plane →L[ℝ] ℂ, HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) f x A :=
    ⟨_, hfd.hasMFDerivAt⟩
  have hcf : (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f x) ∘ f) x : Plane →L[ℝ] ℂ) = A :=
    (hchd.comp x hA).mfderiv.trans (ContinuousLinearMap.id_comp A)
  refine (DFunLike.congr_fun hcf (capVector κ j)).trans ?_
  have hd : HasMFDerivAt (𝓡 2) (𝓡 2) (κ.disc j) 0 (planeDeriv (κ.disc j) 0) :=
    ((κ.contMDiff_disc j).mdifferentiableAt (by simp)).hasMFDerivAt
  have hco : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (μ.coord X₀ j) (f x)
      (ContinuousLinearMap.mul ℝ ℂ (X₀.vector j)⁻¹) := (hmark j).symm ▸ μ.hasMFDerivAt X₀ hK j
  have hev : lam j =ᶠ[𝓝 0] μ.coord X₀ j ∘ f ∘ κ.disc j := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (two_pos : (0 : ℝ) < 2))] with z hz
    exact (hf.adapted j z (mem_ball_zero_iff.1 hz)).2.symm
  have hc := ((hco.comp (0 : Plane) (hA.comp (0 : Plane) hd)).congr_of_eventuallyEq hev).mfderiv
  rw [mfderiv_eq_fderiv, hT.fderiv] at hc
  have hval : (X₀.vector j)⁻¹ * A (capVector κ j) = 1 :=
    (DFunLike.congr_fun hc (planeBasis 0)).symm.trans hT1
  exact (inv_mul_eq_one₀ (X₀.vector_ne j)).1 hval |>.symm

/-- **The framed curves of a lift are the given ones.** -/
theorem IsLift.orbitPoint_eq {σ : ExtSimplex l → FramedModuli G n}
    {g : X → ExtSimplex l → PlaneForm} (hg : IsLift o' κ μ lam g₀ σ g) (hσ : ∀ s, σ s ∈ K)
    (hlam : ∀ j, lam j 0 = 0) (hlam' : ∀ j, ∃ T : Plane →L[ℝ] ℂ,
      HasFDerivAt (lam j) T 0 ∧ T (planeBasis 0) = 1) (s : ExtSimplex l) :
    orbitPoint κ o' hgen hst hg.1 s = σ s := by
  obtain ⟨P, hP⟩ := hg.2 s.1
  obtain ⟨f, hf, -⟩ := P.fibre s.1 hP
  have e : (fun x => g x (simplexPoint s.1)) = fun x => g x s := by rw [simplexPoint_val]
  rw [e] at hf
  have hc := P.class_eq s.1 hP
  rw [simplexPoint_val, ← Framing.classMap_scale] at hc
  have hK : FramedModuli.mk ((P.framing.scale (P.factor s.1)).framedCurve (P.base s.1)) ∈ K := by
    change (P.framing.scale (P.factor s.1)).classMap (P.base s.1) ∈ K
    rw [← hc]
    exact hσ s
  exact (hf.mk_framedOfMetric_eq hgen hst (isMetric_of_good hg.1 s) hK hlam hlam').trans hc.symm

end StableMappingClass.Recon
