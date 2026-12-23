import Canon.Bridge.Proofs.FactorizationHomology.Pattern.PlanesUnion
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameSystem
import Canon.Published5.DiskPresheaf

/-!
# Embedded disks of a surface and families of embedded planes

The families of `r` embedded planes of an oriented surface `M` are the values of the presheaf of
embedded disks at the disjoint union of `r` planes, and the configurations of smaller round discs
act on both in the same way.  The presheaf has more: a value at every disjoint union of planes,
which is isomorphic to one of these (`exists_iso_planesUnion`), and an action of all embeddings of
disjoint unions of planes in each other.  The topologies differ: the families of planes converge
with their first derivatives, the embeddings in the presheaf in the compact-open topology.

## Main results

* `Published5.exists_equiv_smooth`
-/

universe u

open CategoryTheory FactorizationHomology FactorizationHomology.Bridge Opposite Topology

namespace Published5

/-- The families of `r` embedded planes of a surface are the points of its presheaf at the disjoint
union of `r` planes.  The configurations of round discs act in the same way, and the topology on the
families is that of the embeddings and their tangent maps. -/
theorem exists_equiv_smooth (M : Surface.{u} false) :
    ∃ e : ∀ r, (DiscSystem.smooth M).Y r ≃
        ((diskPresheaf false).obj M).obj (op ⟨planesUnion r, isDiskUnion_planesUnion r⟩),
      (∀ r, IsInducing fun g => (e r g, fun i => planeTangent (unionIncl r i ≫ e r g))) ∧
      ∀ {s r : ℕ} (c : Canon.DiscConfiguration s r) (g : (DiscSystem.smooth M).Y r),
        e s ((DiscSystem.smooth M).pre c g) =
          ((diskPresheaf false).obj M).map (ObjectProperty.homMk (unionHom (spreadConfig c))).op
            (e r g) := by
  let e (r : ℕ) : (DiscSystem.smooth M).Y r ≃ (planesUnion.{u} r ⟶ M) :=
    ⟨fun g => unionGlue g.planes, fun f => ⟨unionPlanes f⟩,
      fun g => TamePlanes.ext (unionPlanes_glue g.planes),
      fun f => unionPlanesHomeomorph.symm_apply_apply f⟩
  refine ⟨e, fun r => ?_, fun c g => unionPlanesHomeomorph.injective ?_⟩
  · refine (Homeomorph.isInducing ((unionPlanesHomeomorph (M := M) (r := r)).prodCongr
      (Homeomorph.refl (Fin r → C(ℂ × ℂ, TangentBundle M.corners M))))).of_comp_iff.1 ?_
    refine ⟨congrArg (fun f => TopologicalSpace.induced f _) (funext fun g => Prod.ext ?_ ?_)⟩
    · exact (unionPlanes_glue g.planes).symm
    · exact funext fun i => congrArg planeTangent (unionIncl_comp_unionGlue g.planes i).symm
  · exact (unionPlanes_glue _).trans ((congrArg (fun p => p.precomp (spreadConfig c))
      (unionPlanes_glue g.planes).symm).trans (unionPlanes_unionHom_comp _ _).symm)

end Published5
