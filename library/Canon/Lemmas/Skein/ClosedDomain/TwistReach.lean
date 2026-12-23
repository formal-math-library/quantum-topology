/-
The automorphism of the skein algebra of a surface induced by an orientation-preserving
diffeomorphism, on the classes of multicurves.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Surface.MappingClassGroup

/-!
# Diffeomorphisms of a surface and the classes of multicurves

An orientation-preserving diffeomorphism `f` of an oriented surface `S` induces an automorphism
of the skein algebra of `S`.  It sends the class of a multicurve to the class of its image under
`f`, which is again a multicurve.  In this way the Dehn twists of a closed surface move the
classes of finitely many multicurves into the cone of a pants pattern
(`Skein.SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors`).

## Main results

* `Skein.SkeinAlgebra.exists_algEquiv_curveClass_image`: an orientation-preserving
  diffeomorphism `f` of `S` induces an automorphism of the skein algebra which sends the class
  of a finite disjoint union of smooth simple closed curves to the class of its image under `f`.
* `Skein.SkeinAlgebra.isSmoothMulticurve_image_of_mem_diffeoGroup`: the image of a smooth
  multicurve under such a diffeomorphism is a smooth multicurve.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

universe u

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*}
  [CommRing R] {A : Rˣ}

/-- An orientation-preserving diffeomorphism `f` of an oriented surface induces an automorphism
of its skein algebra which sends the class of every finite disjoint union of smooth simple
closed curves to the class of its image under `f`. -/
theorem exists_algEquiv_curveClass_image {P : Set S} {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) :
    ∃ e : SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R A,
      ∀ (n : ℕ) (c : Fin n → Set S), (∀ i, IsSmoothSimpleClosedCurve (c i)) →
        Pairwise (Function.onFun Disjoint c) →
        e (curveClass o R A (⋃ i, c i)) = curveClass o R A (f '' ⋃ i, c i) := by
  let Φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S := ⟨f.toEquiv, hf.1.1.1, hf.1.1.2.1⟩
  have hΦ : o.Preserves o Φ := hf.1.1.2.2
  refine ⟨mapAlgEquiv Φ hΦ, fun n c hc hd => ?_⟩
  obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc hc hd
  exact mapAlgHom_curveClass Φ.contMDiff Φ.injective hΦ hL

/-- The image of a smooth multicurve under an orientation-preserving diffeomorphism of the
surface is a smooth multicurve. -/
theorem isSmoothMulticurve_image_of_mem_diffeoGroup {P : Set S} {f : S ≃ₜ S}
    (hf : f ∈ diffeoGroup o P) {C : Set S} (hC : IsSmoothMulticurve C) :
    IsSmoothMulticurve (f '' C) :=
  hC.image (⟨f.toEquiv, hf.1.1.1, hf.1.1.2.1⟩ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S)

end SkeinAlgebra

end Skein
