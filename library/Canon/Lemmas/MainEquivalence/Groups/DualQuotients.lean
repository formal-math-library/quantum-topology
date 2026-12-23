import Canon.MainEquivalence.Isogeny

/-!
# The identity as an isogeny, and quotients of dual lattices

The central torus of a covering of a product with a torus has a quotient of a dual lattice as its
characters.  It is a lattice, as the map of lattices is surjective.  For the product itself the
covering is the identity.

## Main results

* `MainEquivalence.IsIsogeny.refl`
* `MainEquivalence.free_quotient_range_dualMap`
-/

universe u

open HopfAlgebra

namespace MainEquivalence

/-- The identity is an isogeny. -/
theorem IsIsogeny.refl {k : Type u} [Field k] [IsAlgClosed k] {H X : Type u} [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X) :
    IsIsogeny P P (BialgHom.id k H) (AddMonoidHom.id X) where
  injective := Function.injective_id
  finite_quotient := by
    rw [AddMonoidHom.range_eq_top.2 Function.surjective_id]
    infer_instance
  simpleRoots_subset x _ := ⟨x, rfl⟩
  torus_apply a := by simp
  mem_borel _ := Iff.rfl
  rootVector_apply _ _ := rfl

/-- The cokernel of the dual of a surjective map is a lattice. -/
theorem free_quotient_range_dualMap {M N : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [AddCommGroup N] {f : M →ₗ[ℤ] N} (hf : Function.Surjective f)
    {g : Module.Dual ℤ N →+ Module.Dual ℤ M} (hg : ∀ l, g l = f.dualMap l) :
    Module.Finite ℤ (Module.Dual ℤ M ⧸ g.range) ∧ Module.Free ℤ (Module.Dual ℤ M ⧸ g.range) := by
  let r : Module.Dual ℤ M →+ Module.Dual ℤ f.ker := f.ker.subtype.dualMap.toAddMonoidHom
  have hr : g.range = r.ker := by
    ext l
    have h := SetLike.ext_iff.1 (f.range_dualMap_eq_dualAnnihilator_ker_of_surjective hf) l
    refine Iff.trans (exists_congr fun m => ?_) (h.trans ?_)
    · rw [hg]
    · exact ⟨fun h => LinearMap.ext fun x => (Submodule.mem_dualAnnihilator _).1 h x x.2,
        fun h => (Submodule.mem_dualAnnihilator _).2 fun x hx => LinearMap.congr_fun h ⟨x, hx⟩⟩
  have : Module.Finite ℤ (Module.Dual ℤ M ⧸ g.range) :=
    .of_surjective (QuotientAddGroup.mk' g.range).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  have : Module.IsTorsionFree ℤ (Module.Dual ℤ M ⧸ g.range) := by
    rw [hr]
    exact (QuotientAddGroup.kerLift_injective r).moduleIsTorsionFree _ fun n x => map_zsmul _ n x
  exact ⟨inferInstance, inferInstance⟩

end MainEquivalence
