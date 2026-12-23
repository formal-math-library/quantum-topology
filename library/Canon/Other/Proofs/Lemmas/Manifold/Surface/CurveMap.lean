import Canon.Other.Proofs.Skein.Curves
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Images of simple closed curves

An injective immersion carries a simple closed curve to a simple closed curve; a diffeomorphism
keeps transversality.

## Main definitions

* `SimpleClosedCurve.map`: the image under an injective immersion;
* `SimpleClosedCurve.mapDiffeomorph`: the image under a diffeomorphism.

## Main results

* `SimpleClosedCurve.IsTransverse.mapDiffeomorph`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

namespace SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

/-- The image of a simple closed curve under an injective immersion. -/
def map (γ : SimpleClosedCurve I F) {f : F → F'} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) : SimpleClosedCurve J F' where
  toFun t := f (γ t)
  contMDiff_toFun := hf.comp γ.contMDiff_toFun
  periodic := γ.periodic.comp f
  injective_mod s t h := γ.injective_mod s t (hinj h)
  immersion t h := by
    have hc := mfderiv_comp t (hf.mdifferentiableAt (x := γ t) (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (x := t) (by simp))
    rw [show (fun u => f (γ u)) = f ∘ γ.toFun from rfl, hc] at h
    exact γ.immersion t (himm (γ t) (h.trans (map_zero _).symm))

@[simp] lemma map_apply (γ : SimpleClosedCurve I F) {f : F → F'} (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) (t : ℝ) :
    γ.map hf hinj himm t = f (γ t) := rfl

lemma range_map (γ : SimpleClosedCurve I F) {f : F → F'} (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) :
    (γ.map hf hinj himm).range = f '' γ.range :=
  range_comp f γ.toFun

/-- The image of a simple closed curve under a diffeomorphism. -/
def mapDiffeomorph (γ : SimpleClosedCurve I F) (φ : F ≃ₘ⟮I, J⟯ F') : SimpleClosedCurve J F' :=
  γ.map φ.contMDiff φ.injective fun x => (φ.mfderivToContinuousLinearEquiv (by simp) x).injective

@[simp] lemma mapDiffeomorph_apply (γ : SimpleClosedCurve I F) (φ : F ≃ₘ⟮I, J⟯ F') (t : ℝ) :
    γ.mapDiffeomorph φ t = φ (γ t) := rfl

lemma range_mapDiffeomorph (γ : SimpleClosedCurve I F) (φ : F ≃ₘ⟮I, J⟯ F') :
    (γ.mapDiffeomorph φ).range = φ '' γ.range :=
  range_map γ _ _ _

/-- Diffeomorphisms carry transverse curves to transverse ones. -/
theorem IsTransverse.mapDiffeomorph {γ δ : SimpleClosedCurve I F} (h : γ.IsTransverse δ)
    (φ : F ≃ₘ⟮I, J⟯ F') : (γ.mapDiffeomorph φ).IsTransverse (δ.mapDiffeomorph φ) := by
  intro s t hst
  have he : γ s = δ t := φ.injective hst
  have hv : ∀ (c : SimpleClosedCurve I F) u,
      (c.mapDiffeomorph φ).velocity u = mfderiv I J φ (c u) (c.velocity u) := fun c u => by
    change mfderiv 𝓘(ℝ, ℝ) J (φ ∘ c.toFun) u (1 : ℝ) = _
    rw [mfderiv_comp u (φ.contMDiff.mdifferentiableAt (by simp))
      (c.contMDiff_toFun.mdifferentiableAt (by simp))]
    rfl
  rw [hv γ, hv δ, show δ t = γ s from he.symm]
  set D : E →L[ℝ] E' := mfderiv I J φ (γ s)
  change Submodule.span ℝ {D (γ.velocity s), D (δ.velocity t)} = ⊤
  rw [← image_pair, ← ContinuousLinearMap.coe_coe, Submodule.span_image, h s t he,
    Submodule.map_top]
  exact LinearMap.range_eq_top.2 (φ.mfderivToContinuousLinearEquiv (by simp) (γ s)).surjective

end SimpleClosedCurve

end Canon
