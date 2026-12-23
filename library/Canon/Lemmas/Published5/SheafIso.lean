/-
Isomorphisms of quasi-coherent sheaves and of equivariant modules.
-/
import Canon.CharacterStack.QCoh
import Canon.Published5.EquivariantModule

/-!
# Isomorphisms

## Main results

* `Published5.isIso_of_bijective_app`: a map of quasi-coherent sheaves that is bijective at every
  point is an isomorphism.
* `Published5.EquivariantModule.isIso_of_bijective`: a bijective map of equivariant modules is an
  isomorphism.
-/

open CategoryTheory TensorProduct

universe u v w

namespace Published5

/-- A map of quasi-coherent sheaves that is bijective at every point is an isomorphism. -/
theorem isIso_of_bijective_app {k : Type u} [CommRing k]
    {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)} {F G : 𝒳.QCoh} (α : F ⟶ G)
    (h : ∀ x, Function.Bijective (α.1 x)) : IsIso α := by
  let e (x : 𝒳.obj) : F.module x ≃ₗ[𝒳.p.obj x] G.module x := .ofBijective (α.1 x) (h x)
  have he : ∀ {x} m, α.1 x ((e x).symm m) = m := fun {x} m => (e x).apply_symm_apply m
  refine ⟨⟨fun x => (e x).symm, fun {x y} φ m => (h y).1 ?_⟩, ?_, ?_⟩
  · exact (he _).trans ((congrArg (G.map φ) (he m)).symm.trans (α.2 φ _).symm)
  · exact Subtype.ext (funext fun x => LinearMap.ext fun m => (e x).symm_apply_apply m)
  · exact Subtype.ext (funext fun x => LinearMap.ext fun m => he m)

/-- A bijective map of equivariant modules is an isomorphism. -/
theorem EquivariantModule.isIso_of_bijective {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {Γ : Type u} [Group Γ] {M N : EquivariantModule k H Γ} (α : M ⟶ N)
    (h : Function.Bijective α.1) : IsIso α := by
  let e : M.rep.carrier ≃ₗ[HomCoordinateRing k H Γ] N.rep.carrier := .ofBijective α.1 h
  have he : ∀ m, α.1 (e.symm m) = m := e.apply_symm_apply
  refine ⟨⟨e.symm, fun m => ?_⟩, ?_, ?_⟩
  · have he' : e.symm.toLinearMap.restrictScalars k ∘ₗ α.1.restrictScalars k = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    obtain ⟨m, rfl⟩ := h.2 m
    rw [α.2, ← LinearMap.rTensor_comp_apply, he', LinearMap.rTensor_id_apply]
    exact congrArg M.rep.coact (e.symm_apply_apply m)
  · exact Subtype.ext (LinearMap.ext e.symm_apply_apply)
  · exact Subtype.ext (LinearMap.ext he)

end Published5
