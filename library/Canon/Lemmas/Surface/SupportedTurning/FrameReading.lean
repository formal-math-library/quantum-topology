/-
Frames of a surface read through parametrised discs.
-/
import Canon.Lemmas.Analysis.PlaneSecant.LinearPart
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.Surface.PlaneDiscs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames read through discs

A trivialisation of the tangent bundle of a surface reads the derivative of a parametrised disc as
linear maps of the plane.  Around every compact set of a simply connected Riemann surface that is
not compact there is a disc, parametrised by the whole plane, that reads positively.

## Main definitions

* `Surface.frameReading`: the derivative of a parametrisation read in a trivialisation.

## Main results

* `Surface.exists_parametrised_disc`: the disc around a compact set.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The derivative of a map of the plane, read in a trivialisation `τ`. -/
def frameReading (τ : ∀ x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ) (f : ℂ → X) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (τ (f z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)

variable {τ : ∀ x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ}

/-- The reading of a composite. -/
theorem frameReading_comp {f : ℂ → X} {T : ℂ → ℂ} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (T z)) (hT : DifferentiableAt ℝ T z) :
    frameReading τ (f ∘ T) z = (frameReading τ f (T z)).comp (fderiv ℝ T z) := by
  rw [frameReading, mfderiv_comp z hf hT.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- A parametrisation with a smooth left inverse reads injectively. -/
theorem injective_frameReading (hτ : ∀ x, Injective (τ x)) {f : ℂ → X} {e : X → ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) {U : Set X} (hU : IsOpen U)
    (he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e U) (hfU : ∀ z, f z ∈ U) (hef : ∀ z, e (f z) = z)
    (z : ℂ) : Injective (frameReading τ f z) := by
  refine (hτ _).comp ?_
  have h := mfderiv_comp z
    ((he.contMDiffAt (hU.mem_nhds (hfU z))).mdifferentiableAt one_ne_zero)
    (hf.mdifferentiableAt one_ne_zero (x := z))
  rw [show e ∘ f = id from funext hef, mfderiv_id] at h
  intro u v huv
  exact ((DFunLike.congr_fun h u).trans
    (congrArg (fun q => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (f z) q) huv)).trans (DFunLike.congr_fun h v).symm

/-- An injective map of the plane has a non-zero determinant. -/
theorem det_ne_zero_of_injective {A : ℂ →L[ℝ] ℂ} (hA : Injective A) : A.det ≠ 0 := fun h =>
  (LinearMap.bot_lt_ker_of_det_eq_zero (f := (A : ℂ →ₗ[ℝ] ℂ)) h).ne'
    (LinearMap.ker_eq_bot.2 hA)

/-- Readings of smooth parametrisations are continuous. -/
theorem continuous_frameReading [IsManifold 𝓘(ℝ, ℂ) 1 X]
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) X => τ v.1 v.2) {f : ℂ → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) : Continuous (frameReading τ f) := by
  refine continuous_clm_apply.2 fun v => ?_
  exact hτc.comp ((hf.continuous_tangentMap le_rfl).comp
    (f := fun z : ℂ => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (z, v))
    ((Homeomorph.continuous _).comp (continuous_id.prodMk continuous_const)))

/-- **A disc around a compact set**, parametrised by the plane and reading positively. -/
theorem exists_parametrised_disc [RiemannSurface X] [SimplyConnectedSpace X]
    [SecondCountableTopology X] [NoncompactSpace X]
    (hτc : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) X => τ v.1 v.2) (hτ : ∀ x, Injective (τ x))
    {K : Set X} (hK : IsCompact K) :
    ∃ (f : ℂ → X) (e : X → ℂ), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f ∧ IsOpenEmbedding f ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e (range f) ∧ (∀ z, e (f z) = z) ∧ K ⊆ range f ∧
      IsCompact (closure (range f)) ∧ ∀ z, 0 < (frameReading τ f z).det := by
  obtain ⟨φ, hKφ, htgt, hcpt, hd, hd'⟩ := exists_conformalDisc hK
  set u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hu : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  have hu' : ContDiffOn ℝ ∞ u.symm (ball 0 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  have hus : u.source = univ := OpenPartialHomeomorph.univUnitBall_source
  have hut : u.target = ball 0 1 := OpenPartialHomeomorph.univUnitBall_target
  set f₀ : ℂ → X := φ.symm ∘ u
  set e₀ : X → ℂ := u.symm ∘ φ
  have humem : ∀ z, u z ∈ φ.target := fun z => htgt ▸ hut ▸ u.map_source (hus ▸ mem_univ z)
  have hr : range f₀ = φ.source := by
    rw [range_comp, show range u = φ.target by
      rw [htgt, ← hut, ← u.image_source_eq_target, hus, image_univ], φ.symm_image_target_eq_source]
  have hf₀ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f₀ :=
    ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn φ.open_target hd').of_le
      (by simp)).comp_contMDiff (hu.contMDiff.of_le (by simp)) humem
  have he₀ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e₀ (range f₀) := hr ▸
    (hu'.contMDiffOn.of_le (by simp)).comp
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn φ.open_source hd).of_le
        (by simp)) fun x hx => htgt ▸ φ.map_source hx
  have hef : ∀ z, e₀ (f₀ z) = z := fun z => by
    show u.symm (φ (φ.symm (u z))) = z
    rw [φ.right_inv (humem z), u.left_inv (hus ▸ mem_univ z)]
  have hemb : IsOpenEmbedding f₀ := by
    refine .of_continuous_injective_isOpenMap hf₀.continuous (LeftInverse.injective hef)
      fun W hW => ?_
    rw [image_comp]
    exact φ.symm.isOpen_image_of_subset_source
      (u.isOpen_image_of_subset_source hW (hus ▸ subset_univ W))
      (image_subset_iff.2 fun z _ => humem z)
  have hKr : K ⊆ range f₀ := hr ▸ hKφ
  have hcl : IsCompact (closure (range f₀)) := hr ▸ hcpt
  have hne : ∀ z, (frameReading τ f₀ z).det ≠ 0 := fun z => det_ne_zero_of_injective
    (injective_frameReading hτ hf₀ hemb.isOpen_range he₀ mem_range_self hef z)
  have hc : Continuous fun z => (frameReading τ f₀ z).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_frameReading hτc hf₀)
  rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
  · -- turn the disc over
    let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
    have hcd : c.det = -1 := Complex.det_conjAe
    refine ⟨f₀ ∘ c, c ∘ e₀, hf₀.comp c.contMDiff,
      hemb.comp Complex.conjCLE.toHomeomorph.isOpenEmbedding, ?_, fun z => ?_, ?_, ?_, fun z => ?_⟩
    · exact c.contMDiff.comp_contMDiffOn (he₀.mono (range_comp_subset_range c f₀))
    · show c (e₀ (f₀ (c z))) = z
      rw [hef]
      exact Complex.conj_conj z
    · rwa [show range (f₀ ∘ c) = range f₀ from Complex.conjCLE.surjective.range_comp f₀]
    · rwa [show range (f₀ ∘ c) = range f₀ from Complex.conjCLE.surjective.range_comp f₀]
    · rw [frameReading_comp (hf₀.mdifferentiableAt one_ne_zero) c.differentiableAt, c.fderiv,
        ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, hcd]
      have : (frameReading τ f₀ (c z)).det < 0 := lt_of_not_ge fun h => by
        obtain ⟨w, hw⟩ := intermediate_value_univ 0 (c z) hc ⟨hneg.le, h⟩
        exact hne w hw
      linarith
  · exact ⟨f₀, e₀, hf₀, hemb, he₀, hef, hKr, hcl, fun z => lt_of_not_ge fun h => by
      obtain ⟨w, hw⟩ := intermediate_value_univ z 0 hc ⟨h, hpos.le⟩
      exact hne w hw⟩

end Surface
