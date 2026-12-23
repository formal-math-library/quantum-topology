/-
Naturality of the class of a subset and of the even skeins under diffeomorphisms.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Surface.TorusEvenPairs
import Canon.Skein.Even

/-!
# Even skeins and diffeomorphisms

An orientation-preserving diffeomorphism `Φ` of oriented surfaces induces an isomorphism of their
skein algebras.  On surfaces without boundary points this isomorphism sends the class of every
subset `C` to the class of `Φ '' C`, whether or not the band over `C` is a framed link, and hence
maps the even skeins of the first surface onto the even skeins of the second.

## Main results

* `Skein.SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint`: the class of a subset
  goes to the class of its image.
* `Skein.SkeinAlgebra.map_mapAlgEquiv_evenSubmodule`: the even skeins go onto the even skeins.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  [T2Space F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- **Naturality of the class of a subset.**  On a surface without boundary points, the
isomorphism of skein algebras induced by an orientation-preserving diffeomorphism `Φ` carries the
class of every subset `C` to the class of its image `Φ '' C`: the band over `C` is a framed link
exactly when the band over the image is one, and otherwise both classes are the unit. -/
theorem SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint (Φ : F ≃ₘ^∞⟮I, I'⟯ F')
    (hΦ : o.Preserves o' Φ) (hF : ∀ x : F, I.IsInteriorPoint x) (C : Set F) :
    SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ (curveClass o R A C) =
      curveClass o' R A (Φ '' C) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF' : ∀ x : F', I'.IsInteriorPoint x := fun x => by
    have h := ((Φ.isLocalDiffeomorph (Φ.symm x)).isInteriorPoint_iff hn).1 (hF _)
    rwa [Φ.apply_symm_apply] at h
  by_cases h : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ),
      IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b ∧ C ×ˢ Icc (-1 : ℝ) 1 = bandSet b
  · exact SkeinAlgebra.mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ (FramedLink.coe_ofSet h)
  · have h' : ¬ ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → F' × ℝ),
        IsBandFamily (I'.prod 𝓘(ℝ, ℝ)) b ∧ (Φ '' C) ×ˢ Icc (-1 : ℝ) 1 = bandSet b := by
      intro h'
      apply h
      have hL' := FramedLink.coe_ofSet h'
      have hmap := FramedLink.coe_map_prodMap_id Φ.symm.contMDiff Φ.symm.injective
        hΦ.diffeomorph_symm
        (FramedLink.ofSet (I'.prod 𝓘(ℝ, ℝ)) ((Φ '' C) ×ˢ Icc (-1 : ℝ) 1))
      obtain ⟨n, b, hb, hset⟩ := ((FramedLink.ofSet (I'.prod 𝓘(ℝ, ℝ))
        ((Φ '' C) ×ˢ Icc (-1 : ℝ) 1)).map (Prod.map Φ.symm id) :
          FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).exists_bands
      refine ⟨n, b, hb, ?_⟩
      have hset' : Prod.map Φ.symm id '' ((Φ '' C) ×ˢ Icc (-1 : ℝ) 1) = bandSet b := by
        rw [← hL', ← hmap]
        exact hset
      rw [← hset', prodMap_image_prod, image_id, image_image]
      simp
    rw [curveClass_of_forall_isInteriorPoint o R A fun x _ => hF x,
      curveClass_of_forall_isInteriorPoint o' R A fun x _ => hF' x]
    unfold FramedLink.ofSet
    rw [dif_neg h, dif_neg h']
    exact map_one (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ)

/-- On a surface without boundary points, the isomorphism of skein algebras induced by an
orientation-preserving diffeomorphism carries the even skeins onto the even skeins of the
target surface. -/
theorem SkeinAlgebra.map_mapAlgEquiv_evenSubmodule (Φ : F ≃ₘ^∞⟮I, I'⟯ F')
    (hΦ : o.Preserves o' Φ) (hF : ∀ x : F, I.IsInteriorPoint x) :
    (evenSubmodule o R A).map (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).toLinearMap =
      evenSubmodule o' R A := by
  unfold evenSubmodule
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨Φ '' α, hα.image_homeomorph Φ.toHomeomorph,
      (SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ hF α).symm⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨_, ⟨Φ.symm '' β, hβ.image_homeomorph Φ.symm.toHomeomorph, rfl⟩, ?_⟩
    have h := SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint (R := R) (A := A)
      Φ hΦ hF (Φ.symm '' β)
    rw [image_image] at h
    simpa using h

end Skein
