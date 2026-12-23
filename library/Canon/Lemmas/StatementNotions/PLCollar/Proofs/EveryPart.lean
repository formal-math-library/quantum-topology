import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Newman
import Canon.StatementNotions.PLCollar

/-!
# Embedded manifolds are parts of the boundary

By Newman's theorem, the closure of the complement of a manifold `Y`, embedded in the boundary of
`M` in codimension zero, is a manifold.

## Main results

* `PLBlob.BoundaryPart.existsUnique_incl_eq`: each embedding of `Y` in the boundary of `M` is a part
  of the boundary in exactly one way.
-/

open Set Topology PLTopology

namespace PLBlob

/-- Each embedding of `Y` in the boundary of `M` is a part of the boundary in exactly one way: the
closure of the rest of the boundary always is a manifold. -/
theorem BoundaryPart.existsUnique_incl_eq {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k}
    {i : Y → M.boundary} (hi : IsPL i) (hinj : Function.Injective i) :
    ∃! p : BoundaryPart M Y, p.incl = i := by
  have hcl := M.boundary.isCompact.isClosed.isClosedEmbedding_subtypeVal
  have hR := isLocallyCube_closure_diff (E := Fin M.boundary.ambientDim → ℝ) M.boundary.isCompact
    (fun x hx ↦ exists_sameGerm_boundarySet (M.isLocallyCube x (M.boundary_subset hx)) hx)
    (Subtype.coe_image_subset _ (range i)) ((isCompact_range hi.continuous).image hcl.continuous)
    fun _ ↦ isLocallyCube_image hi hinj
  have he : closure (M.boundary.carrier \ Subtype.val '' range i) =
      Subtype.val '' closure (range i)ᶜ := by
    rw [← hcl.closure_image_eq, image_compl_eq_range_sdiff_image Subtype.val_injective,
      Subtype.range_coe]
  rw [he] at hR
  let R : Manifold k := ⟨_, _, isClosed_closure.isCompact.image hcl.continuous, hR⟩
  have hsub := Subtype.coe_image_subset M.boundary.carrier (closure (range i)ᶜ)
  refine ⟨⟨i, hi, hinj, R, inclusion hsub, isPL_inclusion hsub, inclusion_injective hsub,
    (range_inclusion hsub).trans (Set.ext fun _ ↦ Subtype.val_injective.mem_set_image)⟩, rfl, ?_⟩
  rintro ⟨⟩ rfl
  rfl

end PLBlob
