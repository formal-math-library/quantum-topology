import Canon.Other.Proofs.Knot.Cobordism.Composition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CollarIsotopy

/-!
# The cylinder is the product

A cobordism whose points are those of the cylinder on a link carries the orientation of the
product at every point, since it does so at one end.

## Main results

* `LinkCobordism.IsCylinder.eq_product`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

variable {L : Link} {S : LinkCobordism L L}

/-- A cylinder is the product cobordism. -/
theorem IsCylinder.eq_product (hS : S.IsCylinder) : S = product L := by
  have hc : S.carrier = (product L).carrier := hS
  have hprod : ∀ t ∈ Icc (0 : ℝ) 1, S.IsProductAt L t := fun t ht =>
    S.isProductAt_of_open isOpen_univ isPreconnected_Icc (by simp)
      (fun x s hs => by
        rw [hc]
        exact ⟨fun h => h.1, fun h => ⟨h, hs.2⟩⟩)
      (left_mem_Icc.2 zero_le_one) S.slice_zero ht
  refine LinkCobordism.ext hc (funext fun p => funext fun u => funext fun v => propext ?_)
  by_cases hp : p.2 ∈ Icc (0 : ℝ) 1
  · obtain ⟨x, t⟩ := p
    rw [(hprod t hp).pos_iff, (isProductAt_product L hp).pos_iff, hc]
  · exact iff_of_false (fun h => hp (S.mem_slab p (S.mem_carrier_of_isPositiveFrame h)))
      fun h => hp ((product L).mem_slab p ((product L).mem_carrier_of_isPositiveFrame h))

end Canon.LinkCobordism

end
