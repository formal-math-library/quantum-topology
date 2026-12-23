/-
The boundary of a bordism of dimension 1|1 and the pieces from which a composite is glued.
-/
import Canon.Lemmas.Supergeometry.Line.CoreBoundary
import Canon.Lemmas.Topology.OpenPieces

/-!
# The pieces from which a composite of bordisms is glued

The composite of two bordisms is glued from two subsets of their families: the first family without
the negative side and the core of its target, and the second one without that part of the positive
side of its source which lies outside a neighbourhood of the core.  Both have to be open, for a
supermanifold without boundary to come out.  This is the case if and only if the core of a bordism
has no boundary besides the cores of its ends, as `Supermanifold.LineBordism` asks.

## Main result

* `Supermanifold.LineBordism.isThickening_iff_isOpen`
-/

open TopologicalSpace Set

universe u

namespace Supermanifold.LineBordism

variable {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {Z : LineFamily S}
  {i₀ : LocalHom Y₀.total Z.total} {i₁ : LocalHom Y₁.total Z.total}

/-- **The law on the boundary of a bordism is what composition needs.**  Let `i₀` and `i₁` map the
two ends to a family `Z` as for a bordism.  The core has no boundary besides the cores of the ends
if and only if the pieces of which composites are made are open: the family without the negative
side and the core of the target, and, for each neighbourhood `V` of the core of the source, the
family without the part of the positive side outside `V`. -/
theorem isThickening_iff_isOpen (h₀ : LineFamily.IsIsometry (.id S) Y₀.toLineFamily Z i₀)
    (h₁ : LineFamily.IsIsometry (.id S) Y₁.toLineFamily Z i₁) (hd : range Y₁.incl ⊆ i₁.domain)
    (hi : InjOn i₀.map (Subtype.val ⁻¹' (Y₀.plus : Set Y₀.total.space)))
    (h₀₁ : Disjoint (i₀.image Y₀.plus) (i₁.image (Y₁.minus ∪ range Y₁.incl)))
    (h₁₁ : Disjoint (i₁.image Y₁.plus) (i₁.image (Y₁.minus ∪ range Y₁.incl))) :
    (∀ (V₀ : Opens Y₀.total.space) (V₁ : Opens Y₁.total.space), range Y₀.incl ⊆ V₀ →
      range Y₁.incl ⊆ V₁ → remainder i₀ i₁ ⊆ interior
        (remainder i₀ i₁ ∪ i₀.image (V₀ ∩ Y₀.plus) ∪ i₁.image (V₁ ∩ Y₁.minus))) ↔
      IsOpen (i₁.image (Y₁.minus ∪ range Y₁.incl))ᶜ ∧
        ∀ V : Opens Y₀.total.space, range Y₀.incl ⊆ V → IsOpen (i₀.image (Y₀.plus \ V))ᶜ := by
  have hm := h₁₁.mono_right (i₁.image_mono subset_union_left)
  refine forall_compl_subset_interior_iff_isOpen (K := range Y₀.incl) h₀.isOpenMap h₁.isOpenMap
    i₁.map.toContinuousMap.continuous hd (Y₁.isClosed_image_core h₁ hd) Y₁.compl_core.subset
      hi h₀₁ ?_
  rw [preimage_union, image_union]
  exact hm.union_left (Y₁.disjoint_image_core i₁
    (h₁.isOpenMap _ (Y₁.minus.2.preimage continuous_subtype_val)) hm)

end Supermanifold.LineBordism
