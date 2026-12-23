/-
The torus with one hole in Euclidean space.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Published5.HoledTorusEdge
import Canon.Lemmas.Skein.ThickTorusEmbedding

/-!
# The torus with one hole in Euclidean space

The product of the torus and a line is embedded in Euclidean space by tori of revolution.  On each
of them the boundary of the torus with one hole is a knot.

## Main results

* `Published5.HoledTorus.isLocalDiffeomorphAt_thickTorusEmbedding`: the embedding is a local
  diffeomorphism.
* `Published5.HoledTorus.exists_knot_level`: the knots.
-/

open Set
open scoped Manifold ContDiff

namespace Published5.HoledTorus

open Skein.TorusChart

/-- A smooth map that preserves orientation is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_preserves {e : (Circle × Circle) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (he : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e)
    (ho : (Surface.torusOrientation.prod Manifold3.realLine).Preserves
      (Manifold.Orientation.euclidean 3) e) (p : (Circle × Circle) × ℝ) :
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p := by
  obtain ⟨A, hA, -⟩ := ho p
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall he) ?_
  rw [← show ⇑A = _ from funext hA]
  exact A.bijective

/-- The embedding of the product of the torus and a line in Euclidean space is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_thickTorusEmbedding (p : (Circle × Circle) × ℝ) :
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ thickTorusEmbedding p :=
  isLocalDiffeomorphAt_of_preserves contMDiff_thickTorusEmbedding preserves_thickTorusEmbedding p

/-- On the torus of revolution of each level the boundary of the torus with one hole is a knot. -/
theorem exists_knot_level (t : ℝ) : ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    K.carrier = thickTorusEmbedding '' ({p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} ×ˢ {t}) := by
  let d : ((Circle × Circle) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ),
      ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)⟯ ((Circle × Circle) × ℝ) :=
    { toEquiv := (Equiv.refl _).prodCongr (Equiv.addRight t)
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
  obtain ⟨K, hK⟩ := exists_knot (e := thickTorusEmbedding ∘ d)
    (injective_thickTorusEmbedding.comp d.injective).injOn fun q _ =>
      (d.isLocalDiffeomorph q).comp _ _ (isLocalDiffeomorphAt_thickTorusEmbedding _)
  refine ⟨K, hK.trans ?_⟩
  rw [image_comp]
  congr 1
  ext ⟨p, s⟩
  constructor
  · rintro ⟨⟨q, s'⟩, ⟨hq, hs⟩, h⟩
    obtain rfl : s' = 0 := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hq, by simp⟩
  · rintro ⟨hp, hs⟩
    obtain rfl : s = t := hs
    exact ⟨(p, 0), ⟨hp, rfl⟩, Prod.ext rfl (zero_add _)⟩

end Published5.HoledTorus
