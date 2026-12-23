/-
Diffeomorphisms as a source of marked inclusions.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Skein.Embedding
import Canon.Skein.MullerFunctoriality

/-!
# Marked inclusions from diffeomorphisms

An orientation-preserving diffeomorphism of surfaces becomes an inclusion of marked surfaces as
soon as the marking of its target is the image of the marking of its source.

## Main statements

* `Skein.IsMarkedInclusion.of_diffeomorph`: the statement above, for an arbitrary marking of the
  source.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

-- the source surface
variable
  {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B} {M : Type*}
  [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold J ∞ M]

-- the target surface
variable
  {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {C : Type*}
  [TopologicalSpace C] {K : ModelWithCorners ℝ W C} {N : Type*}
  [TopologicalSpace N] [ChartedSpace C N]
  [IsManifold K ∞ N]

-- their orientations
variable {o : Manifold.Orientation J M}
  {o' : Manifold.Orientation K N}

/-- An orientation-preserving diffeomorphism `f` includes the surface marked by `A` into the
surface marked by `f '' A`. -/
theorem IsMarkedInclusion.of_diffeomorph
    (f : M ≃ₘ^∞⟮J, K⟯ N)
    (hf : o.Preserves o' f) (A : Set M) :
    IsMarkedInclusion o o' A (f '' A) f := by
  refine ⟨f.contMDiff, f.injective, hf, fun _ hx => mem_image_of_mem f hx, ?bdry, ?comps⟩
  case bdry =>
    -- an interior point of the target is pulled back to an interior point of the source
    intro x _ hx
    rw [← ModelWithCorners.compl_interior] at hx ⊢
    refine fun (inner : K.IsInteriorPoint (f x)) => hx (?_ : J.IsInteriorPoint x)
    have back : J.IsInteriorPoint (f.symm (f x)) :=
      isInteriorPoint_of_preserves f.symm.contMDiff hf.diffeomorph_symm inner
    rwa [f.symm_apply_apply] at back
  case comps =>
    -- compare the images of the two components, which are components of the image
    intro a ha b hb same
    refine f.toHomeomorph.injective.image_injective ?_
    exact (f.toHomeomorph.image_connectedComponentIn ha).trans
      (same.trans (f.toHomeomorph.image_connectedComponentIn hb).symm)

end Skein
