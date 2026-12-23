/-
Antiholomorphic maps are the holomorphic maps into the conjugate of a Riemann surface.
-/
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.SymmetricProduct.Atlas
import Canon.Published3.RiemannSurface.Conjugate
import Mathlib.Analysis.Complex.Conformal

/-!
# Antiholomorphic maps and the conjugate surface

A map of Riemann surfaces is antiholomorphic, that is smooth with a differential that anticommutes
with multiplication by `i`, exactly when it is holomorphic as a map into the conjugate surface.
-/

open scoped Manifold ContDiff

namespace Published3

namespace ConjugateSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The differential of the identity map to the conjugate surface is complex conjugation. -/
theorem hasMFDerivAt_of (p : S) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (of S) p (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ⟨(of S).continuous.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (⇑Complex.conjCLE) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (Set.range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) p p) :=
    Complex.conjCLE.hasFDerivAt.hasFDerivWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    exact congrArg Complex.conjCLE ((chartAt ℂ p).right_inv hz)
  · exact congrArg Complex.conjCLE ((chartAt ℂ p).right_inv (mem_chart_target ℂ p))

/-- The differential of the identity map from the conjugate surface is complex conjugation. -/
theorem hasMFDerivAt_of_symm (q : ConjugateSurface S) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (of S).symm q (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ⟨(of S).symm.continuous.continuousAt, ?_⟩
  have h : HasFDerivWithinAt (⇑Complex.conjCLE) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (Set.range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) q q) :=
    Complex.conjCLE.hasFDerivAt.hasFDerivWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with z hz
    exact (chartAt ℂ ((of S).symm q)).right_inv hz
  · exact (chartAt ℂ ((of S).symm q)).right_inv (mem_chart_target ℂ q)

/-- The identity map to the conjugate surface is smooth as a map of real surfaces. -/
theorem contMDiff_of : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (of S) := fun p => by
  refine contMDiffAt_iff.2 ⟨(of S).continuous.continuousAt, ?_⟩
  have h : ContDiffWithinAt ℝ ∞ (⇑Complex.conjCLE) (Set.range 𝓘(ℝ, ℂ))
      (extChartAt 𝓘(ℝ, ℂ) p p) := Complex.conjCLE.contDiff.contDiffWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    exact congrArg Complex.conjCLE ((chartAt ℂ p).right_inv hz)
  · exact congrArg Complex.conjCLE ((chartAt ℂ p).right_inv (mem_chart_target ℂ p))

/-- The identity map from the conjugate surface is smooth as a map of real surfaces. -/
theorem contMDiff_of_symm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (of S).symm := fun q => by
  refine contMDiffAt_iff.2 ⟨(of S).symm.continuous.continuousAt, ?_⟩
  have h : ContDiffWithinAt ℝ ∞ (⇑Complex.conjCLE) (Set.range 𝓘(ℝ, ℂ))
      (extChartAt 𝓘(ℝ, ℂ) q q) := Complex.conjCLE.contDiff.contDiffWithinAt
  refine h.congr_of_eventuallyEq ?_ ?_
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [(chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with z hz
    exact (chartAt ℂ ((of S).symm q)).right_inv hz
  · exact (chartAt ℂ ((of S).symm q)).right_inv (mem_chart_target ℂ q)

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']

/-- A map is holomorphic as a map into the conjugate surface exactly when it is antiholomorphic. -/
theorem mdifferentiable_of_comp_iff [RiemannSurface S] [RiemannSurface S'] {f : S → S'} :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (of S' ∘ f) ↔ HeegaardFloer.IsAntiholomorphic f := by
  constructor
  · intro h
    have hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (of S' ∘ f) := contMDiffOn_univ.1
      (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_univ
        h.mdifferentiableOn)
    refine ⟨contMDiff_of_symm.comp hr, fun p v => ?_⟩
    obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℂ] ℂ, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (of S' ∘ f) p D :=
      ⟨_, (h p).hasMFDerivAt⟩
    have hDr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (of S' ∘ f) p (D.restrictScalars ℝ) :=
      ⟨hD.1, hD.2.restrictScalars ℝ⟩
    have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (D.restrictScalars ℝ)) :=
      (hasMFDerivAt_of_symm _).comp p hDr
    rw [hf.mfderiv]
    show (starRingEnd ℂ) (D (Complex.I * v)) = -(Complex.I * (starRingEnd ℂ) (D v))
    rw [← smul_eq_mul, map_smul, smul_eq_mul, map_mul, Complex.conj_I, neg_mul]
  · rintro ⟨hs, hI⟩ p
    obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p := ⟨_, rfl⟩
    have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p D :=
      hD ▸ (hs.mdifferentiableAt (by simp)).hasMFDerivAt
    have hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (of S' ∘ f) p ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp D) :=
      (hasMFDerivAt_of _).comp p hf
    have hL : ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp D) Complex.I =
        Complex.I • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp D) 1 := by
      have h1 : D (Complex.I * 1) = -(Complex.I * D 1) := hD ▸ hI p 1
      rw [mul_one] at h1
      show (starRingEnd ℂ) (D Complex.I) = Complex.I * (starRingEnd ℂ) (D 1)
      rw [h1, map_neg, map_mul, Complex.conj_I, neg_mul, neg_neg]
    have hw : HasFDerivWithinAt (𝕜 := ℝ) (E := ℂ) (F := ℂ)
        (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (of S' ∘ f))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp D) (Set.range 𝓘(ℝ, ℂ)) (chartAt ℂ p p) := hg.2
    exact (mdifferentiableAt_iff _ _).2 ⟨hg.1, (hw.complexOfReal hL).differentiableWithinAt⟩

/-- The identity map to the conjugate surface is antiholomorphic. -/
theorem isAntiholomorphic_of : HeegaardFloer.IsAntiholomorphic (of S) := by
  refine ⟨contMDiff_of, fun p v => ?_⟩
  rw [(hasMFDerivAt_of p).mfderiv]
  show (starRingEnd ℂ) (Complex.I * v) = -(Complex.I * (starRingEnd ℂ) v)
  rw [map_mul, Complex.conj_I, neg_mul]

/-- The conjugate of the conjugate surface is the surface: the identity map is holomorphic. -/
theorem mdifferentiable_symm_comp_symm :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((of S).symm ∘ (of (ConjugateSurface S)).symm) := fun q => by
  refine (mdifferentiableAt_iff _ _).2
    ⟨((of S).symm.continuous.comp (of (ConjugateSurface S)).symm.continuous).continuousAt, ?_⟩
  have h : ∀ z ∈ (chartAt ℂ q).target, writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) q
      ((of S).symm ∘ (of (ConjugateSurface S)).symm) z = z := fun z hz =>
    (Complex.conj_conj _).symm.trans ((chartAt ℂ q).right_inv hz)
  refine differentiableWithinAt_id.congr_of_eventuallyEq ?_ (h _ (mem_chart_target ℂ q))
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [(chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q)] with z hz
  exact h z hz

end ConjugateSurface

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] [TopologicalSpace S''] [ChartedSpace ℂ S'']
  [RiemannSurface S'']

/-- An antiholomorphic map followed by a holomorphic one is antiholomorphic. -/
theorem isAntiholomorphic_comp {f : S → S'} {g : S' → S''} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hf : HeegaardFloer.IsAntiholomorphic f) : HeegaardFloer.IsAntiholomorphic (g ∘ f) := by
  have hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := contMDiffOn_univ.1
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_univ
      hg.mdifferentiableOn)
  refine ⟨hr.comp hf.1, fun p v => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℂ] ℂ, HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) g (f p) D :=
    ⟨_, (hg (f p)).hasMFDerivAt⟩
  have hDr : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f p) (D.restrictScalars ℝ) :=
    ⟨hD.1, hD.2.restrictScalars ℝ⟩
  obtain ⟨E, hE⟩ : ∃ E : ℂ →L[ℝ] ℂ, E = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p := ⟨_, rfl⟩
  have hfE : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p E :=
    hE ▸ (hf.1.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [(hDr.comp p hfE).mfderiv]
  have h1 : E (Complex.I * v) = -(Complex.I * E v) := hE ▸ hf.2 p v
  show D (E (Complex.I * v)) = -(Complex.I * D (E v))
  rw [h1, map_neg, ← smul_eq_mul, map_smul, smul_eq_mul]

/-- The composite of two antiholomorphic maps is holomorphic. -/
theorem mdifferentiable_comp [RiemannSurface S] {f : S → S'} {g : S' → S''}
    (hg : HeegaardFloer.IsAntiholomorphic g) (hf : HeegaardFloer.IsAntiholomorphic f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g ∘ f) := by
  have h1 := ConjugateSurface.mdifferentiable_of_comp_iff.2
    (isAntiholomorphic_comp (ConjugateSurface.mdifferentiable_of_comp_iff.2 hg) hf)
  exact ConjugateSurface.mdifferentiable_symm_comp_symm.comp h1

/-- A homeomorphism of Riemann surfaces is anti-biholomorphic as soon as it is antiholomorphic: its
inverse is then antiholomorphic as well. -/
theorem isAntiBiholomorphic_iff [RiemannSurface S] {h : S ≃ₜ S'} :
    IsAntiBiholomorphic h ↔ HeegaardFloer.IsAntiholomorphic h := by
  refine ⟨fun hh => ConjugateSurface.mdifferentiable_of_comp_iff.1 hh.1, fun hh => ?_⟩
  have h1 := ConjugateSurface.mdifferentiable_of_comp_iff.2 hh
  refine ⟨h1, ConjugateSurface.mdifferentiable_of_comp_iff.2 ?_⟩
  have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (h.symm ∘ (ConjugateSurface.of S').symm) := by
    rw [← mdifferentiableOn_univ] at h1 ⊢
    refine RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ isOpen_univ h1
      (Set.bijOn_univ.2 ((ConjugateSurface.of S').bijective.comp h.bijective))
      ⟨fun x _ => ?_, fun y _ => ?_⟩
      (h.symm.continuous.comp (ConjugateSurface.of S').symm.continuous).continuousOn
    · simp
    · simp
  have h3 := isAntiholomorphic_comp (f := ConjugateSurface.of S') h2
    ConjugateSurface.isAntiholomorphic_of
  exact h3

/-- A homeomorphism of Riemann surfaces is anti-biholomorphic exactly when it is antiholomorphic
with injective differentials. -/
theorem isAntiBiholomorphic_iff_injective [RiemannSurface S] {h : S ≃ₜ S'} :
    IsAntiBiholomorphic h ↔ HeegaardFloer.IsAntiholomorphic h ∧
      ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p) := by
  refine ⟨fun hh => ⟨isAntiBiholomorphic_iff.1 hh, fun p => ?_⟩,
    fun hh => isAntiBiholomorphic_iff.2 hh.1⟩
  have h1 := (isAntiBiholomorphic_iff.1 hh).1.mdifferentiableAt (x := p) (by simp)
  have h2 := (ConjugateSurface.mdifferentiable_of_comp_iff.1 hh.2).1.mdifferentiableAt
    (x := h p) (by simp)
  have h3 := mfderiv_comp p h2 h1
  rw [h.symm_comp_self, mfderiv_id] at h3
  refine Function.LeftInverse.injective
    (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (h p)) fun v => ?_
  exact (DFunLike.congr_fun h3 v).symm

end Published3
