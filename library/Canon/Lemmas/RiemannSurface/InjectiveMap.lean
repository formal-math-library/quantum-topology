/-
Injective holomorphic maps of plane domains into Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Injective holomorphic maps into Riemann surfaces

An injective holomorphic map of an open set of the plane into a Riemann surface is the inverse of a
holomorphic chart.  If the unit circle lies in the open set, then its image is a smoothly embedded
circle, and whether two such circles cross transversely is seen in any holomorphic function.

## Main results

* `RiemannSurfaceInjective.exists_chart`: the chart.
* `RiemannSurfaceInjective.isSmoothEmbedding`: the circle.
* `RiemannSurfaceInjective.im_velocity_ne_zero`: transverse crossings.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace RiemannSurfaceInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {f : ℂ → S} {U : Set ℂ}

/-- In the chart at the image of a point a holomorphic map is differentiable. -/
theorem eventually_differentiableAt [RiemannSurface S] (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {z : ℂ} (hz : z ∈ U) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun u => chartAt ℂ (f z) (f u)) w := by
  have hc : ContinuousAt f z := hf.continuousOn.continuousAt (hU.mem_nhds hz)
  filter_upwards [hU.eventually_mem hz,
    hc.eventually ((chartAt ℂ (f z)).open_source.eventually_mem (mem_chart_source ℂ (f z)))]
    with w hw hws
  have h1 := hf.mdifferentiableAt (hU.mem_nhds hw)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (f z)) (f w) :=
    mdifferentiableAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z)) hws
  exact (h2.comp w h1).differentiableAt

variable [RiemannSurface S]

/-- **The chart** of an injective holomorphic map. -/
theorem exists_chart (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hinj : InjOn f U) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.source = f '' U ∧ e.target = U ∧ ⇑e.symm = f ∧
      (∀ z ∈ U, e (f z) = z) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  have hinv : ∀ z ∈ U, Function.invFunOn f U (f z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hopen : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) := fun V hV hVo =>
    RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn hVo (hf.mono hV)
      (hinj.mono hV)
  have hcont : ContinuousOn (Function.invFunOn f U) (f '' U) := by
    refine continuousOn_iff'.2 fun V hV =>
      ⟨f '' (U ∩ V), hopen _ inter_subset_left (hU.inter hV), ?_⟩
    ext x
    constructor
    · rintro ⟨hx, z, hz, rfl⟩
      rw [mem_preimage, hinv z hz] at hx
      exact ⟨⟨z, ⟨hz, hx⟩, rfl⟩, z, hz, rfl⟩
    · rintro ⟨⟨z, ⟨hz, hx⟩, rfl⟩, -⟩
      exact ⟨by rwa [mem_preimage, hinv z hz], z, hz, rfl⟩
  let e : OpenPartialHomeomorph S ℂ :=
    { toFun := Function.invFunOn f U
      invFun := f
      source := f '' U
      target := U
      map_source' := by
        rintro _ ⟨z, hz, rfl⟩
        rwa [hinv z hz]
      map_target' := fun z hz => mem_image_of_mem f hz
      left_inv' := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hinv z hz]
      right_inv' := fun z hz => hinv z hz
      open_source := hopen U Subset.rfl hU
      open_target := hU
      continuousOn_toFun := hcont
      continuousOn_invFun := hf.continuousOn }
  refine ⟨e, rfl, rfl, rfl, hinv, ?_, hf⟩
  exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn hU e.open_source hf
    ⟨fun z hz => mem_image_of_mem f hz, hinj, fun _ h => h⟩
    ⟨fun z hz => hinv z hz, e.leftInvOn⟩ hcont

/-- The velocity of the image of the unit circle. -/
theorem velocity_eq (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {s : Circle}
    (hs : (s : ℂ) ∈ U) : velocity (fun z : Circle => f z) s =
      deriv (fun u => chartAt ℂ (f s) (f u)) s * (s * Complex.I) := by
  have hd := (eventually_differentiableAt hU hf hs).self_of_nhds.hasDerivAt
  have he : HasDerivAt (fun θ : ℝ => ((s * Circle.exp θ : Circle) : ℂ)) (s * Complex.I) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simpa using h1.const_mul (s : ℂ)
  have h0 : ((s * Circle.exp (0 : ℝ) : Circle) : ℂ) = s := by simp
  exact (HasDerivAt.comp_of_eq (0 : ℝ) hd he h0.symm).deriv

/-- **The image of the unit circle** under an injective holomorphic map is smoothly embedded. -/
theorem isSmoothEmbedding (hU : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hinj : InjOn f U) (hc : ∀ s : Circle, (s : ℂ) ∈ U) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => f z) ∧
      ∀ s : Circle, velocity (fun z : Circle => f z) s ≠ 0 := by
  have hv : ∀ s : Circle, velocity (fun z : Circle => f z) s ≠ 0 := fun s => by
    rw [velocity_eq hU hf (hc s)]
    refine mul_ne_zero ?_ (mul_ne_zero (Circle.coe_ne_zero s) Complex.I_ne_zero)
    have hcs : ContinuousAt f s := hf.continuousOn.continuousAt (hU.mem_nhds (hc s))
    obtain ⟨V, hV, hVo, hsV⟩ := mem_nhds_iff.1 (((eventually_differentiableAt hU hf (hc s)).and
      (hU.eventually_mem (hc s))).and (hcs.eventually
        ((chartAt ℂ (f s)).open_source.eventually_mem (mem_chart_source ℂ (f s)))))
    refine StableMappingClass.Moduli.deriv_ne_zero_of_injOn hVo
      (fun z hz => (hV hz).1.1.differentiableWithinAt) (fun z hz w hw h => ?_) hsV
    exact hinj (hV hz).1.2 (hV hw).1.2 ((chartAt ℂ (f s)).injOn (hV hz).2 (hV hw).2 h)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  refine ⟨SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun z w h => Subtype.ext (hinj (hc z) (hc w) h)) (fun θ => ?_) hv, hv⟩
  have hs := hc (Circle.exp θ)
  have hcs : ContinuousAt f (Circle.exp θ) := hf.continuousOn.continuousAt (hU.mem_nhds hs)
  refine contMDiffAt_iff_target.2 ⟨?_, ?_⟩
  · exact ContinuousAt.comp (f := fun θ : ℝ => (Circle.exp θ : ℂ)) hcs (by fun_prop)
  · have h1 : ContDiffAt ℝ ∞ (fun u => chartAt ℂ (f (Circle.exp θ)) (f u)) (Circle.exp θ) := by
      obtain ⟨V, hV, hVo, hsV⟩ := mem_nhds_iff.1 (eventually_differentiableAt hU hf hs)
      have h : DifferentiableOn ℂ (fun u => chartAt ℂ (f (Circle.exp θ)) (f u)) V := fun z hz =>
        (hV hz).differentiableWithinAt
      exact ((h.contDiffOn hVo).contDiffAt (hVo.mem_nhds hsV)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun θ : ℝ => (Circle.exp θ : ℂ)) θ := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contDiffAt
    exact (h1.comp θ h2).contMDiffAt

/-- **Transverse crossings** are seen in a holomorphic function. -/
theorem im_velocity_ne_zero {f' : ℂ → S} {U' : Set ℂ} (hU : IsOpen U) (hU' : IsOpen U')
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) (hf' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f' U')
    {s t : Circle} (hs : (s : ℂ) ∈ U) (ht : (t : ℂ) ∈ U') (h : f s = f' t) {ζ : S → ℂ}
    (hζ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ζ (f s))
    (hne : ((starRingEnd ℂ) (s * deriv (fun z => ζ (f z)) s) *
      (t * deriv (fun z => ζ (f' z)) t)).im ≠ 0) :
    ((starRingEnd ℂ) (velocity (fun z : Circle => f z) s) *
      velocity (fun z : Circle => f' z) t).im ≠ 0 := by
  -- the function in the chart at the crossing
  set φ := chartAt ℂ (f s)
  set c := deriv (fun w => ζ (φ.symm w)) (φ (f s))
  have hG : HasDerivAt (fun w => ζ (φ.symm w)) c (φ (f s)) := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm (φ (f s)) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f s))
        (φ.map_source (mem_chart_source ℂ (f s)))
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ζ (φ.symm (φ (f s))) := by
      rwa [φ.left_inv (mem_chart_source ℂ (f s))]
    exact (h2.comp _ h1).differentiableAt.hasDerivAt
  have key : ∀ {F : ℂ → S} {V : Set ℂ} {z : ℂ}, IsOpen V → MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V →
      z ∈ V → F z = f s → deriv (fun w => ζ (F w)) z =
        c * deriv (fun u => chartAt ℂ (F z) (F u)) z := by
    intro F V z hV hF hz he
    have hd := (eventually_differentiableAt hV hF hz).self_of_nhds.hasDerivAt
    rw [he] at hd ⊢
    have hcz : ContinuousAt F z := hF.continuousOn.continuousAt (hV.mem_nhds hz)
    refine ((hG.comp_of_eq z hd (by rw [he])).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hcz.eventually (φ.open_source.eventually_mem
      (he ▸ mem_chart_source ℂ (f s)))] with w hw
    exact congrArg ζ (φ.left_inv hw).symm
  rw [velocity_eq hU hf hs, velocity_eq hU' hf' ht]
  rw [key hU hf hs rfl, key hU' hf' ht h.symm] at hne
  set a := deriv (fun u => chartAt ℂ (f s) (f u)) s
  set b := deriv (fun u => chartAt ℂ (f' t) (f' u)) t
  have e1 : (starRingEnd ℂ) (s * (c * a)) * (t * (c * b)) =
      ((Complex.normSq c : ℝ) : ℂ) * ((starRingEnd ℂ) (a * (s * Complex.I)) *
        (b * (t * Complex.I))) := by
    rw [← Complex.mul_conj]
    simp only [map_mul, Complex.conj_I]
    linear_combination ((starRingEnd ℂ) s * (starRingEnd ℂ) a * t * b * c * (starRingEnd ℂ) c) *
      Complex.I_sq
  rw [e1, Complex.im_ofReal_mul] at hne
  exact right_ne_zero_of_mul hne

end RiemannSurfaceInjective

end
