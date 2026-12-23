/-
The skein algebra of a surface upside down.
-/
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.MixedLemmas.Skein.DrawnClosed
import Canon.Lemmas.MixedLemmas.Skein.SkeinClass

/-!
# The skein algebra upside down

On a surface without marked points the reflection `(x, h) ↦ (x, -h)` of the thickened surface gives
a linear bijection of the skein algebra at `A` onto that at `A⁻¹` which reverses products.  The
skein classes of multicurves are fixed.

## Main result

* `Supplements.exists_upsideDown`
-/

open scoped Manifold ContDiff
open Set _root_.Skein MixedLemmas.Skein

namespace Supplements

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- **The thickened surface upside down**: the bijection of the skein algebra at `A` onto that at
`A⁻¹` that the reflection `(x, h) ↦ (x, -h)` induces.  It reverses products and fixes the skein
classes of multicurves. -/
theorem exists_upsideDown :
    ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₗ[R] MarkedSkeinModule o (∅ : Set F) R A⁻¹,
      (∀ L L' : MarkedLink (𝓡∂ 2) (∅ : Set F), L'.1 = (fun p => (p.1, -p.2)) '' L.1 →
        e (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o R A⁻¹ L') ∧
      (∀ x y, e (x * y) = e y * e x) ∧ ∀ x C, IsSkeinClassOf (e x) C ↔ IsSkeinClassOf x C := by
  obtain ⟨e₁, h₁, hm₁⟩ := exists_linearEquiv_skeinModule o R A
  obtain ⟨e₂, h₂, hm₂⟩ := exists_linearEquiv_skeinModule o R A⁻¹
  let Φ : (F × ℝ) ≃ₘ^∞⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) :=
    ⟨⟨heightMirror, heightMirror, heightMirror_heightMirror, heightMirror_heightMirror⟩,
      contMDiff_heightMirror, contMDiff_heightMirror⟩
  let e₀ : SkeinModule (thickenedOrientation o) R A ≃ₗ[R]
      SkeinModule (thickenedOrientation o) R A⁻¹ :=
    (SkeinModule.mapEquiv Φ (preserves_heightMirror o)).trans
      (SkeinModule.negEquiv (thickenedOrientation o) R A)
  have he₀ (x) : e₀ x = SkeinAlgebra.mirror o R A x := rfl
  let e : MarkedSkeinModule o (∅ : Set F) R A ≃ₗ[R] MarkedSkeinModule o (∅ : Set F) R A⁻¹ :=
    e₁.trans (e₀.trans e₂.symm)
  have hmk (L L' : MarkedLink (𝓡∂ 2) (∅ : Set F)) (h : L'.1 = (fun p => (p.1, -p.2)) '' L.1) :
      e (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o R A⁻¹ L' := by
    refine e₂.injective ((e₂.apply_symm_apply _).trans ?_)
    refine (congrArg e₀ (h₁ L L.toFramedLink rfl)).trans ?_
    exact (SkeinAlgebra.mirror_mk_of_coe_eq o R A (L := L.toFramedLink)
      (L' := L'.toFramedLink) h).trans
      (h₂ L' L'.toFramedLink rfl).symm
  -- the class of a multicurve is that of a link at height zero
  have hflat {L : MarkedLink (𝓡∂ 2) (∅ : Set F)} {D : SurfaceDiagram (∅ : Set F)}
      (h : IsDrawnBy o L D) (hD : D.crossings = ∅) : ∃ M : MarkedLink (𝓡∂ 2) (∅ : Set F),
        IsDrawnBy o M D ∧ MarkedLinkClass.mk L = MarkedLinkClass.mk M ∧
          e (MarkedSkeinModule.mk o R A M) = MarkedSkeinModule.mk o R A⁻¹ M := by
    obtain ⟨K, hK⟩ := h.exists_isFlatLift hD
    have hM := (isFlatlyDrawnBy_of_isFlatLift o hK (L := K.toMarkedLink ∅) rfl).isDrawnBy
    refine ⟨K.toMarkedLink ∅, hM, h.mk_eq_mk finite_empty hM hD hD rfl, hmk _ _ ?_⟩
    have h0 (p) (hp : p ∈ (K.toMarkedLink (∅ : Set F)).1) : (p.1, -p.2) = p :=
      Prod.ext rfl (by rw [(hK.2 hp).2, neg_zero])
    exact ((image_congr h0).trans (image_id' _)).symm
  refine ⟨e, hmk, fun x y => ?_, fun x C => ⟨?_, ?_⟩⟩
  · refine e₂.injective ?_
    refine (e₂.apply_symm_apply _).trans (Eq.trans ?_ (hm₂ (e y) (e x)).symm)
    refine (congrArg e₀ (hm₁ x y)).trans ((SkeinAlgebra.mirror_mul o R A _ _).trans ?_)
    exact congrArg₂ (· * ·) (e₂.apply_symm_apply _).symm (e₂.apply_symm_apply _).symm
  · rintro ⟨D, L, rfl, hD, hL, h⟩
    obtain ⟨M, hM, hLM, he⟩ := hflat hL hD.1
    refine ⟨D, M, rfl, hD, hM, e.injective (he.trans (Eq.trans ?_ h))⟩
    exact congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q 1)) hLM.symm
  · rintro ⟨D, L, rfl, hD, hL, rfl⟩
    obtain ⟨M, hM, hLM, he⟩ := hflat hL hD.1
    refine ⟨D, M, rfl, hD, hM, he.symm.trans (congrArg e ?_)⟩
    exact congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q 1)) hLM.symm

end Supplements
