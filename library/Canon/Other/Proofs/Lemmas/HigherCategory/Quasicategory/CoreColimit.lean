import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ContractibleIndex

/-!
# Invertible cocones over weakly contractible indices

Over a weakly contractible index a cocone all of whose edges are equivalences is a colimit, as it
contracts, by the maximum on the interval, to the constant one.

See more: Lurie, *Higher topos theory*, Corollary 4.4.4.10.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

/-- A cylinder into the core ending at a constant map is a colimit cylinder when its index is
weakly contractible. -/
theorem isColimitCylinder_of_range_le_core {X : SSet.{u}} [Quasicategory X] {A : SSet.{0}}
    (hA : Canon.IsWeakEquivalence (terminal.from A))
    {k : uliftFunctor.{u, 0}.obj A ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z)
    (hc : Subcomplex.range k ≤ core X) : IsColimitCylinder k z := by
  let K := uliftFunctor.{u, 0}.obj A
  let M : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ K ⊗ Δ[1] := (α_ _ _ _).hom ≫ K ◁ Canon.intervalMax
  let L : Homotopy k (const z) := Homotopy.ofCylinder (M ≫ k)
    (by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      change k.app m (M.app m (ι₀.app m p)) = k.app m p
      refine congrArg _ (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
      ext i
      exact congrArg Fin.val (sup_eq_left.2 (Fin.zero_le _) :
        stdSimplex.asOrderHom p.2 i ⊔ (0 : Fin 2) = stdSimplex.asOrderHom p.2 i))
    (by
      refine Eq.trans ?_ ((congrArg (fst _ _ ≫ ·) hk).trans (comp_const _ _))
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      change k.app m (M.app m (ι₁.app m p)) = k.app m (ι₁.app m p.1)
      refine congrArg _ (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
      ext i
      exact congrArg Fin.val (sup_eq_right.2 (Fin.le_last _) :
        stdSimplex.asOrderHom p.2 i ⊔ (1 : Fin 2) = 1))
  have hL : L.IsInvertible := fun x ↦ by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (X.map (𝟙 ⦋1⦌).op (L.track x).edge)) ?_
      (hc _ ⟨_, rfl⟩ (𝟙 _))
    rw [op_id]
    exact X.map_id_apply _ _
  refine (IsColimitCylinder.iff_of_homotopy L hL (Edge.id z)
    (isEquivalenceEdge_of_edge_eq rfl ⟨{
      inv := Edge.id z
      homInvId := Edge.CompStruct.idComp _
      invHomId := Edge.CompStruct.idComp _ }⟩) ?_).2
      (isColimitCylinder_const_of_isWeakEquivalence hA z)
  refine Eq.trans ?_ (show const z = snd K Δ[1] ≫ yonedaEquiv.symm (Edge.id z).edge from ?_)
  · refine Eq.trans ?_ ((congrArg (fst K Δ[1] ≫ ·) hk).trans (comp_const _ _))
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    change k.app m (M.app m ((ι₁ ▷ Δ[1]).app m p)) = k.app m (ι₁.app m p.1)
    refine congrArg _ (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext i
    exact congrArg Fin.val (sup_eq_left.2 (Fin.le_last _) :
      (1 : Fin 2) ⊔ stdSimplex.asOrderHom p.2 i = 1)
  · exact ((congrArg (snd K Δ[1] ≫ ·) (yonedaEquiv.symm_apply_eq.2
      (congrArg (fun a ↦ X.map (Quiver.Hom.op a) z) (Subsingleton.elim _ _)))).trans
      (comp_const _ _)).symm

end SSet
