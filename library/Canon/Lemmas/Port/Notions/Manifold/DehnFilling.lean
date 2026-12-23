import Canon.Lemmas.Port.Notions.Manifold.Slope
import Canon.Lemmas.Port.Notions.Manifold.Tube

/-!
# Dehn filling and Dehn surgery

Dehn filling attaches solid tori to boundary tori of a manifold so that the meridians go to given
slopes. Surgery along a link fills the exterior of a family of tubes. Both are relations between
the data and a space, so that no gluing map has to be chosen.
-/

noncomputable section

namespace Port

open Topology

variable {ι M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The maps `j` of `M` and `h i` of solid tori exhibit their common target as the Dehn filling
of `M` along the slopes `s i` on the tori parametrised by `e i`: the target is covered by the
copy of `M` and the solid tori, and the boundary of the `i`-th solid torus is glued to the `i`-th
torus so that its meridian becomes a curve of slope `s i`.

-/
structure IsDehnFillingBy [Finite ι] {N : Type*} [TopologicalSpace N] (e : ι → Torus → M)
    (s : ι → Slope) (j : M → N) (h : ι → SolidTorus → N) : Prop where
  isEmbedding : ∀ i, IsEmbedding (e i)
  isClosedEmbedding : IsClosedEmbedding j
  isClosedEmbedding_solidTorus : ∀ i, IsClosedEmbedding (h i)
  disjoint : Pairwise fun i k => Disjoint (Set.range (h i)) (Set.range (h k))
  union_eq_univ : (Set.range j ∪ ⋃ i, Set.range (h i)) = Set.univ
  inter_eq : ∀ i, Set.range j ∩ Set.range (h i) = h i '' SolidTorus.boundary
  image_torus : ∀ i, j '' Set.range (e i) = h i '' SolidTorus.boundary
  meridian_slope : ∀ i, (s i).IsRepresentedBy
    ((j ∘ e i) ⁻¹' ((h i ∘ SolidTorus.boundaryMap) '' SolidTorus.meridian))

/-- The space `N` is a Dehn filling of `M` along the slopes `s i` on the tori parametrised by
`e i`: some copy of `M` and some solid tori in `N` exhibit it as one.

-/
def IsDehnFilling [Finite ι] (e : ι → Torus → M) (s : ι → Slope) (N : Type*)
    [TopologicalSpace N] : Prop :=
  ∃ (j : M → N) (h : ι → SolidTorus → N), IsDehnFillingBy e s j h

/-- The space `N` is the result of Dehn surgery on the link of the tube cores, with slope `s i`
on the boundary of the `i`-th tube: it is a Dehn filling of the exterior of the tubes.

-/
def IsLinkSurgery [Finite ι] (τ : ι → SolidTorus → X) (s : ι → Slope) (N : Type*)
    [TopologicalSpace N] : Prop :=
  ∃ h : IsTubeFamily τ, IsDehnFilling h.boundaryTorus s N

/-- The space `N` is the result of Dehn surgery on the knot at the core of the tube `τ`, with
slope `s` on the boundary torus of the tube.

-/
def IsDehnSurgery (τ : SolidTorus → X) (s : Slope) (N : Type*) [TopologicalSpace N] : Prop :=
  IsLinkSurgery (fun _ : Unit => τ) (fun _ => s) N

end Port
