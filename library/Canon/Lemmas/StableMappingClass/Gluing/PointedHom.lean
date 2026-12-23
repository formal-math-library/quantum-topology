/-
The homomorphism of capping that keeps a point outside.
-/
import Canon.Lemmas.StableMappingClass.Gluing.FixingHom
import Canon.StableMappingClass.SurfaceBundle

/-!
# Extension by the identity with a point outside marked

Along an orientation-preserving closed embedding `e : S → X` of compact surfaces whose image
misses the boundary of `X`, and for a point `x` of `X` outside the image, extension by the identity
induces exactly one homomorphism `Mod(S) → Mod(X, x)`: the isotopies of extensions that are used
without the point are the identity outside the image, so they fix it.

## Main results

* `StableMappingClass.existsUnique_isPointedExtensionHom`: the homomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X} {e : S → X} {x : X}

/-- **Extension by the identity induces one homomorphism to the mapping classes that keep a point
outside.** -/
theorem existsUnique_isPointedExtensionHom [CompactSpace X] [Nonempty S]
    (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) (I'.boundary X)) (hx : x ∉ range e) :
    ∃! cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set X),
      IsPointedExtensionHom o o' x cap e :=
  existsUnique_hom_fixing hcl hes heo hd hx

/-- Gluing along the boundary, with a point in the glued part, induces one homomorphism to the
mapping classes that keep the point. -/
theorem IsGluingOn.existsUnique_isPointedExtensionHom [CompactSpace X] [Nonempty S] {g n : ℕ}
    (h : IsGluingOn o o' e g n) (hd : Disjoint (range e) (I'.boundary X)) (hx : x ∉ range e) :
    ∃! cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set X),
      IsPointedExtensionHom o o' x cap e :=
  StableMappingClass.existsUnique_isPointedExtensionHom h.isClosedEmbedding h.contMDiff h.preserves
    hd hx

end StableMappingClass
