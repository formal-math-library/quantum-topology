import Canon.Lemmas.InvariantTheory.Comodule.Algebra

/-!
# Residual coactions

Commuting coactions pass to tensor products and quotients, and a coaction restricts to a stable
subalgebra, so a coaction that commutes with a second one acts on the invariants of the second.
The image of an equivariant map is stable.

## Main results

* `RightComodule.IsAlgebraCoaction.restrict`: restriction to a stable subalgebra.
-/

noncomputable section

open Coalgebra TensorProduct

namespace SatakePackage.RightComodule

open _root_.RightComodule

open SatakePackage

variable {k H H' A B : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing H']
  [Bialgebra k H'] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

namespace IsAlgebraCoaction

variable {P : RightComodule k H A}

/-- The coaction on a stable subalgebra. -/
def restrict (hP : P.IsAlgebraCoaction) (S : Subalgebra k A)
    (hS : P.IsStable (Subalgebra.toSubmodule S)) : RightComodule k H S :=
  let j : S ⊗[k] H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.map S.val (AlgHom.id k H)
  have hj : Function.Injective j :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  let ρ : S →ₐ[k] S ⊗[k] H :=
    ((AlgEquiv.ofInjective j hj).symm : j.range →ₐ[k] S ⊗[k] H).comp
      ((hP.algHom.comp S.val).codRestrict j.range fun s ↦ hS s s.2)
  have hρ : ∀ s, j (ρ s) = P.coact s := fun s ↦
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _)
  have hj3 : Function.Injective (S.val.toLinearMap.rTensor (H ⊗[k] H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  ofAlgHom ρ
    (LinearMap.ext fun s ↦ hj3 <| by
      have h := P.assoc_rTensor_coact (s : A)
      rw [← hρ s] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have key : ∀ z : (S ⊗[k] H) ⊗[k] H,
          S.val.toLinearMap.rTensor (H ⊗[k] H) (TensorProduct.assoc k S H H z) =
            TensorProduct.assoc k A H H ((S.val.toLinearMap.rTensor H).rTensor H z) := fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul x c =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
          | tmul u v => simp
      refine (key _).trans (Eq.trans ?_ (h.trans ?_))
      · show _ = TensorProduct.assoc k A H H (P.coact.rTensor H (S.val.toLinearMap.rTensor H (ρ s)))
        rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
          show P.coact ∘ₗ S.val.toLinearMap = j.toLinearMap ∘ₗ ρ.toLinearMap from
            LinearMap.ext fun t ↦ (hρ t).symm]
        rfl
      · show LinearMap.lTensor A _ (S.val.toLinearMap.rTensor H (ρ s)) = _
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
        rfl)
    (LinearMap.ext fun s ↦ Subtype.ext <| by
      have h := P.rid_lTensor_counit_coact (s : A)
      rw [← hρ s] at h
      refine Eq.trans ?_ h
      show S.val.toLinearMap (TensorProduct.rid k S _) = TensorProduct.rid k A
        (LinearMap.lTensor A counit (S.val.toLinearMap.rTensor H (ρ s)))
      rw [rid_lTensor_rTensor]
      rfl)

/-- The restricted coaction is an algebra map. -/
theorem isAlgebraCoaction_restrict (hP : P.IsAlgebraCoaction) (S : Subalgebra k A)
    (hS : P.IsStable (Subalgebra.toSubmodule S)) : (hP.restrict S hS).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The inclusion of a stable subalgebra is equivariant. -/
theorem isEquivariant_val (hP : P.IsAlgebraCoaction) (S : Subalgebra k A)
    (hS : P.IsStable (Subalgebra.toSubmodule S)) :
    (hP.restrict S hS).IsEquivariant P S.val.toLinearMap :=
  LinearMap.ext fun _ ↦ congrArg Subtype.val
    ((AlgEquiv.ofInjective (Algebra.TensorProduct.map S.val (AlgHom.id k H))
      (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)).apply_symm_apply
      _)

end IsAlgebraCoaction

end SatakePackage.RightComodule
