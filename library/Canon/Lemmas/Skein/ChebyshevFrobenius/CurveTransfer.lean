/-
Classes of simple closed curves under diffeomorphisms of surfaces.
-/
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators

/-!
# Classes of simple closed curves under diffeomorphisms

An orientation-preserving diffeomorphism `Φ : F → F'` of oriented surfaces induces an isomorphism
of their skein algebras (`Skein.SkeinAlgebra.mapAlgEquiv`).  This file shows that it carries the
class of a simple closed curve `γ` to the class of the curve `Φ ∘ γ`, and that `Φ ∘ γ` is again
smooth and regular.  Statements about classes of curves are moved with it between a surface over
any model and its copy over the half-plane (`Skein.exists_halfSpace_model`).

## Main results

* `Skein.KCF.exists_framedLink_range`: the vertical band over a simple closed curve in the
  interior of a surface is a framed link of the thickened surface.
* `Skein.KCF.contMDiff_diffeomorph_comp_circle`,
  `Skein.KCF.mfderiv_diffeomorph_comp_circle_ne_zero`: the image of a smooth regular closed curve
  under a diffeomorphism is smooth and regular.
* `Skein.KCF.mapAlgEquiv_curveClass_range`: the isomorphism induced by an orientation-preserving
  diffeomorphism carries the class of a simple closed curve to the class of its image.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

/-- The vertical band of heights between `-1` and `1` over a simple closed curve in the interior
of a surface is a framed link of the thickened surface. -/
theorem exists_framedLink_range [IsManifold I ∞ F] [T2Space F] (γ : C(Circle, F))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = range γ ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨c, hc, hper, hcimm, hcinj, hrange⟩ := exists_periodic_of_circle γ hinj hsm himm
  have hcint : ∀ t, I.IsInteriorPoint (c t) := fun t => by
    obtain ⟨z, hz⟩ : c t ∈ range γ := hrange ▸ mem_range_self t
    exact hz ▸ hint z
  obtain ⟨-, hK⟩ := isBandFamily_verticalBand_standard hc hper hcimm hcinj hcint
  refine ⟨FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range c ×ˢ Icc (-1 : ℝ) 1), ?_⟩
  rw [hK, bandSet_verticalBand_const_const (fun _ : Fin 1 => c) 0 one_pos, iUnion_const,
    zero_sub, zero_add, hrange]

/-- The image of a smooth closed curve under a diffeomorphism is smooth. -/
theorem contMDiff_diffeomorph_comp_circle (Φ : F ≃ₘ^∞⟮I, I'⟯ F') {γ : C(Circle, F)}
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t)) :
    ContMDiff 𝓘(ℝ, ℝ) I' ∞ fun t : ℝ => Φ (γ (Circle.exp t)) :=
  Φ.contMDiff.comp hsm

/-- The image of a smooth regular closed curve under a diffeomorphism is regular. -/
theorem mfderiv_diffeomorph_comp_circle_ne_zero (Φ : F ≃ₘ^∞⟮I, I'⟯ F') {γ : C(Circle, F)}
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I' (fun t : ℝ => Φ (γ (Circle.exp t))) t ≠ 0 := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  intro h0
  have h1 : mfderiv 𝓘(ℝ, ℝ) I' (Φ ∘ fun t : ℝ => γ (Circle.exp t)) t =
      (mfderiv I I' Φ (γ (Circle.exp t))).comp
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t) :=
    mfderiv_comp t ((Φ.contMDiff _).mdifferentiableAt hn) ((hsm t).mdifferentiableAt hn)
  refine himm t (ContinuousLinearMap.ext fun w => ?_)
  have h2 : mfderiv I I' Φ (γ (Circle.exp t))
      (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t w) = 0 :=
    congrArg (fun T : ℝ →L[ℝ] TangentSpace I' (Φ (γ (Circle.exp t))) => T w)
      (h1.symm.trans h0)
  exact ((Φ.isLocalDiffeomorph (γ (Circle.exp t))).mfderivToContinuousLinearEquiv hn).injective
    (h2.trans (map_zero _).symm)

variable [IsManifold I ∞ F] [IsManifold I' ∞ F'] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ E'] {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **Naturality of the class of a curve.**  The isomorphism of skein algebras induced by an
orientation-preserving diffeomorphism `Φ` of oriented surfaces carries the class of a simple
closed curve `γ` in the interior to the class of the curve `Φ ∘ γ`. -/
theorem mapAlgEquiv_curveClass_range [T2Space F'] [T2Space F] (Φ : F ≃ₘ^∞⟮I, I'⟯ F')
    (hΦ : o.Preserves o' Φ)
    (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ (curveClass o R A (range γ)) =
      curveClass o' R A (range fun z => Φ (γ z)) := by
  obtain ⟨L, hL⟩ := exists_framedLink_range γ hinj hsm himm hint
  have hr : (range fun z => Φ (γ z)) = Φ '' range γ := range_comp Φ γ
  rw [hr]
  exact SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL

end Skein.KCF
