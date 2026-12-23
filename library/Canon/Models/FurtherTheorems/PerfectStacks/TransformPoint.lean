import Canon.Lemmas.FurtherTheory.DerivedGeometry.ProductOverPoint
import Canon.Lemmas.FurtherTheory.IntegralTransform.Invariance
import Canon.Lemmas.FurtherTheory.QCModule.ModulePullback
import Canon.Lemmas.FurtherTheorems.PerfectStacks.TransformIso
import Canon.Lemmas.FurtherNotions.KernelTransform
import Canon.Models.FurtherTheorems.PerfectStacks.TransformExistence

/-!
# Integral transforms between perfect complexes over the point

Over the point every path is constant, so a prestack is its own path replacement.  Integral
transforms over the point are therefore those of the strictly commutative square of the product.

## Main results

* `FurtherTheorems.PerfectStacks.isPerfectTransform_toPoint_iff`: integral transforms over the point
  are those of the strict square of the product.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet Opposite InfinityCat DerivedGeometry
open DerivedGeometry.Prestack IntegralKernel
open FurtherTheory.IntegralTransform (underlyingFunctor)
open FurtherTheory (isDeltaMonoidal_qc)

namespace FurtherTheorems.PerfectStacks

variable {k : Type u} [CommRing k] {X X' : Prestack k}

/-- Over the point a prestack is its own path replacement. -/
theorem snd_incl_toPoint (X : Prestack k) :
    fibreProduct.snd (𝟙 (point k)) (toPoint X) ≫ pathReplacement.incl (toPoint X) = 𝟙 _ :=
  FurtherTheory.fibreProduct_hom_ext_point (FurtherTheory.hom_ext_point _ _)
    (by rw [Category.assoc, pathReplacement.incl_snd, Category.comp_id, Category.id_comp])

/-- Over the point a prestack has the sheaves of its path replacement. -/
theorem isIso_qcMonoidalPullback_incl (X : Prestack k) :
    IsIso (qcMonoidalPullback (pathReplacement.incl (toPoint X))) := by
  have h : ∀ Y : Prestack k, qcMonoidalPullback (𝟙 Y) = 𝟙 _ :=
    FurtherTheory.associativeFunctor_qcPullback_id
  exact ⟨qcMonoidalPullback (fibreProduct.snd (𝟙 (point k)) (toPoint X)),
    by rw [← qcMonoidalPullback_comp, snd_incl_toPoint, h],
    by rw [← qcMonoidalPullback_comp, pathReplacement.incl_snd, h]⟩

/-- The integral transform of sheaves over the point, for the strictly commutative square of the
product. -/
abbrev IsProductTransform (Φ : integralKernels (toPoint X) (toPoint X') ⟶
    (linearQC (toPoint X) (toPoint X') : SSet.{u + 1})) : Prop :=
  IsIntegralTransform.{u} (associativeMonoidal (qcProj (point k))) (associativeMonoidal (qcProj X))
    (qcMonoidalPullback (toPoint X)) (qcMonoidalPullback (toPoint X'))
    (qcMonoidalPullback (fibreProduct.fst (toPoint X) (toPoint X')))
    (qcMonoidalPullback (fibreProduct.snd (toPoint X) (toPoint X'))) (qcMonoidalPullback_proj _) Φ

/-- Transforms over the point do not change if the family of functors is followed by the
isomorphism from the path replacement. -/
theorem isProductTransform_iff {Φ₀ Φ T}
    (hT : IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (pathReplacement.incl (toPoint X'))) T)
    (h : Φ ≫ Subcomplex.ι _ = Φ₀ ≫ Subcomplex.ι _ ≫ (ihom _).map T) :
    IsProductTransform Φ ↔ IsKernelTransform (toPoint X) (toPoint X') Φ₀ :=
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isIso_qcMonoidalPullback_incl X'
  isIntegralTransform_iff_of_isIso
    (by rw [← qcMonoidalPullback_comp, FurtherTheory.fibreProduct_snd_incl])
    (by rw [← qcMonoidalPullback_comp, pathReplacement.incl_proj]) hT h
    (iff_of_true ⟨isMonoidalFunctor_qcMonoidalPullback hq _,
      isMonoidalFunctor_qcMonoidalPullback hq _⟩ ⟨isMonoidalFunctor_qcMonoidalPullback hq _,
        isMonoidalFunctor_qcMonoidalPullback hq _⟩)

/-- Transforms over the point are invariant under natural equivalence. -/
theorem IsProductTransform.of_areNaturallyEquivalent {Φ Φ'}
    (h : IsProductTransform (X := X) (X' := X') Φ) (e : AreNaturallyEquivalent Φ' Φ) :
    IsProductTransform Φ' :=
  FurtherTheory.IntegralTransform.isIntegralTransform_of_areNaturallyEquivalent
    (isDeltaMonoidal_qc _).isCoCartesianFibration (isDeltaMonoidal_qc X').isCoCartesianFibration
    (isDeltaMonoidal_qc _).isCoCartesianFibration h e

/-- **Integral transforms over the point** are those of the strict square of the product. -/
theorem isPerfectTransform_toPoint_iff {Φ Ψ} :
    IsPerfectTransform (toPoint X) (toPoint X') Φ Ψ ↔
      IsProductTransform Φ ∧ ∃ S R, IsModuleInclusion (toPoint X) S ∧
        IsModuleInclusion (toPoint X') R ∧ IsRestrictedFamily S R (perfKernels _ _ ≫ Φ) Ψ := by
  obtain ⟨T, c, hT, -, ⟨_, _, d, -, hd⟩, hc⟩ :=
    FurtherNotions.KernelTransform.exists_isEquivalence_linearQC (toPoint X) (toPoint X')
  refine and_congr_left fun _ => ⟨?_, fun hΦ => ?_⟩
  · rintro ⟨Φ₀, T, hΦ₀, hT, Φ₁, hΦ₁, e⟩
    rw [Category.id_comp] at e
    exact ((isProductTransform_iff hT hΦ₁).2 hΦ₀).of_areNaturallyEquivalent e.symm
  · have h : (Φ ≫ d ≫ c) ≫ Subcomplex.ι _ = (Φ ≫ d) ≫ Subcomplex.ι _ ≫ (ihom _).map T := by
      simp only [Category.assoc, hc]
    have e := hd.comp_left Φ
    rw [Category.comp_id] at e
    exact ⟨Φ ≫ d, T, (isProductTransform_iff hT h).1 (hΦ.of_areNaturallyEquivalent e), hT, _, h,
      by rwa [Category.id_comp]⟩

end FurtherTheorems.PerfectStacks
