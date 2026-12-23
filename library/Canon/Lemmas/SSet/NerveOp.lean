import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.Order.Hom.Basic

/-!
# The opposite of the nerve of a preorder

A simplex of the nerve of a preorder `P` is a chain `x₀ ≤ ⋯ ≤ xₙ`.  Read backwards, it is a chain
of the dual preorder `Pᵒᵈ`; this identifies the opposite of the nerve of `P` with the nerve of
`Pᵒᵈ`, compatibly with the maps of nerves induced by monotone maps.

## Main results

* `SSet.nerveOpIso`: the isomorphism `(nerve P).op ≅ nerve Pᵒᵈ`.
* `SSet.nerveEquiv_nerveOpIso_hom_app`: on vertices it is the identity of `P`.
* `SSet.opFunctor_map_nerveMap_comp_nerveOpIso_hom`: it is natural in monotone maps.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable (P : Type u) [Preorder P]

/-- The map from the opposite of the nerve of a preorder to the nerve of the dual preorder that
reads a chain backwards. -/
def nerveOpHom : (nerve P).op ⟶ nerve Pᵒᵈ where
  app n := ↾fun σ ↦ Monotone.functor
    (f := fun i : Fin (n.unop.len + 1) ↦ OrderDual.toDual ((opObjEquiv σ).obj i.rev))
    fun _ _ h ↦ leOfHom ((opObjEquiv σ).map (homOfLE (Fin.rev_le_rev.2 h)))
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro σ
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    change OrderDual.toDual ((opObjEquiv σ).obj
        ((SimplexCategory.rev.map f.unop).toOrderHom i.rev)) =
      OrderDual.toDual ((opObjEquiv σ).obj (f.unop.toOrderHom i).rev)
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

/-- The value at a vertex of a chain read backwards. -/
theorem nerveOpHom_app_obj {n : SimplexCategoryᵒᵖ} (σ : (nerve P).op.obj n)
    (i : Fin (n.unop.len + 1)) :
    ((nerveOpHom P).app n σ).obj i = OrderDual.toDual ((opObjEquiv σ).obj i.rev) :=
  rfl

instance isIso_nerveOpHom : IsIso (nerveOpHom P) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((nerveOpHom P).app n) := by
    rw [isIso_iff_bijective]
    constructor
    · intro σ τ h
      refine opObjEquiv.injective (CategoryTheory.Functor.ext (fun i ↦ ?_)
        fun _ _ _ ↦ Subsingleton.elim _ _)
      have e := congrArg
        (fun ρ : ComposableArrows Pᵒᵈ n.unop.len ↦ OrderDual.ofDual (ρ.obj i.rev)) h
      simpa only [nerveOpHom_app_obj, Fin.rev_rev, OrderDual.ofDual_toDual] using e
    · intro τ
      refine ⟨opObjEquiv.symm (Monotone.functor
        (f := fun i : Fin (n.unop.len + 1) ↦ OrderDual.ofDual (τ.obj i.rev))
        fun _ _ h ↦ leOfHom (τ.map (homOfLE (Fin.rev_le_rev.2 h)))), ?_⟩
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
      change OrderDual.toDual (OrderDual.ofDual (τ.obj i.rev.rev)) = τ.obj i
      rw [Fin.rev_rev, OrderDual.toDual_ofDual]
  exact NatIso.isIso_of_isIso_app _

/-- The opposite of the nerve of a preorder is the nerve of the dual preorder: a chain read
backwards is a chain of the dual. -/
noncomputable def nerveOpIso : (nerve P).op ≅ nerve Pᵒᵈ := asIso (nerveOpHom P)

variable {P}

/-- On vertices, the identification of the opposite of the nerve of `P` with the nerve of the
dual is the identity of `P`. -/
theorem nerveEquiv_nerveOpIso_hom_app (x : (nerve P).op _⦋0⦌) :
    nerveEquiv ((nerveOpIso P).hom.app _ x) = OrderDual.toDual (nerveEquiv (opObjEquiv x)) :=
  rfl

/-- The identification of the opposite of a nerve with the nerve of the dual is natural in
monotone maps. -/
theorem opFunctor_map_nerveMap_comp_nerveOpIso_hom {Q : Type u} [Preorder Q] {g : P → Q}
    (hg : Monotone g) :
    opFunctor.map (nerveMap hg.functor) ≫ (nerveOpIso Q).hom =
      (nerveOpIso P).hom ≫ nerveMap hg.dual.functor := by
  ext n σ
  rfl

end SSet
