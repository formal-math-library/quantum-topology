import Canon.Bridge.Proofs.Manifold.Peripheral

/-!
# Peripheral structures of 3-manifold groups

The proofs read a boundary point of a 3-manifold as the set of its peripheral subgroups, one for
each path to the base point. The official definition takes one path and all conjugates. The sets
of subgroups are the same, and so are the peripheral structures they make up.

## Main results

* `Published3.Links.peripheralStructure_eq_peripheralStructureB`
* `Published3.Links.peripheralClass_eq_setOf_conj`
* `Published3.Links.mem_peripheralStructureB_iff_peripheralClass`
-/

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M]

/-- The peripheral structure of a 3-manifold is the official one. -/
theorem peripheralStructure_eq_peripheralStructureB
    (hM : TopManifold.IsTopologicalManifold 3 M) (x : M) :
    Canon.peripheralStructure x = FundamentalGroup.peripheralStructureB 3 M x :=
  Canon.peripheralStructure_eq_peripheralStructureB hM x

/-- The peripheral subgroups of a boundary point are the conjugates of one of them. -/
theorem peripheralClass_eq_setOf_conj {x : M} (b : Canon.manifoldBoundary 3 M)
    (γ : Path (b : M) x) :
    Canon.peripheralClass x b = {K | ∃ g : FundamentalGroup M x,
      K = (FundamentalGroup.peripheralSubgroupB (Canon.manifoldBoundary 3 M) b γ).map
        (MulAut.conj g).toMonoidHom} :=
  (Set.ext fun _ => exists_congr fun _ => eq_comm).trans
    (FundamentalGroup.setOf_conj_peripheralSubgroup _ b γ).symm

/-- The official peripheral structure of a 3-manifold consists of the classes of the boundary
points that can be joined to the base point. -/
theorem mem_peripheralStructureB_iff_peripheralClass
    (hM : TopManifold.IsTopologicalManifold 3 M) {x : M}
    {C : Set (Subgroup (FundamentalGroup M x))} :
    C ∈ FundamentalGroup.peripheralStructureB 3 M x ↔
      ∃ b : Canon.manifoldBoundary 3 M, Joined (b : M) x ∧ C = Canon.peripheralClass x b := by
  rw [← peripheralStructure_eq_peripheralStructureB hM]
  exact Iff.rfl

end Published3.Links
