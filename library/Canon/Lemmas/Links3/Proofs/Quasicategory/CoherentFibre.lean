import Canon.Bridge.Proofs.InfinityCat.MappingSpaces.Comparison
import Canon.InfinityFoundations.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.RightHom

/-!
# The right mapping spaces of a coherent nerve

The proofs on coherent nerves use the subcomplex `Canon.coherentNerve.fibre v w` of the slice over a
vertex `v`. It consists of the simplices that forget to a constant simplex at the vertex `w`. It is
the official right mapping space `InfinityFoundations.rightMappingSpace w v`.

## Main results

* `Published3.Links.CoherentFibre.isPullback_fibre`: the subcomplex is the fibre of the slice.
* `Published3.Links.CoherentFibre.exists_iso`: the comparison with the official mapping space.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

namespace Published3.Links.CoherentFibre

variable {C : Type u} [EnrichedCategory SSet.{0} C]
  (v w : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌))

/-- The subcomplex of the slice over `v` is the fibre of the slice over `w`. -/
theorem isPullback_fibre : IsPullback (Canon.coherentNerve.fibre v w).ι
    (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.overVertex.forget v) (SSet.const w) :=
  .of_forall_isPullback_app fun _ ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun s ↦ s.2, fun _ _ h ↦ Subtype.ext h.1, fun s _ h ↦
      ⟨⟨s, h⟩, rfl, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩⟩

/-- **Right mapping spaces.** The subcomplex of the slice over `v` that the proofs use is the
official right mapping space from `w` to `v`, by an isomorphism over the slice. -/
theorem exists_iso :
    ∃ e : (Canon.coherentNerve.fibre v w : SSet.{u}) ≅ InfinityFoundations.rightMappingSpace w v,
      e.hom ≫ pullback.fst (Export.sliceOverVertexForget v) (SSet.const w : Δ[0] ⟶ _) ≫
        (Export.SliceOverVertexBridge.iso v).hom = (Canon.coherentNerve.fibre v w).ι :=
  ⟨(isPullback_fibre v w).isoIsPullback _ _
      (InfinityCat.isPullback_overVertex (IsPullback.of_hasPullback _ _)),
    IsPullback.isoIsPullback_hom_fst _ _ _ _⟩

end Published3.Links.CoherentFibre
