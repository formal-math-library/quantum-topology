/-
The tensor product of a Weyl module with the Chevalley twist of a Weyl module has a Weyl
filtration.
-/
import Canon.Lemmas.Tilting.Ribbon.Monoidal
import Canon.Lemmas.QuantumGroup.RestrictedChevalley

/-!
# Tensor products of Weyl modules with twisted Weyl modules

Let `U` be the restricted quantum group of a Cartan datum of finite type at a unit `ζ` of a
field `k` of characteristic zero, `Δ(x)` the Weyl module of highest weight `x`, and `Δ(a)^ω` its
twist by the Chevalley involution.

* `Tilting.hasWeylFiltration_tensorRep_weylModule_comp_chevalley_of`: if `Δ(a)^ω` is isomorphic
  to a Weyl module `Δ(y)` of dominant highest weight, then `Δ(b) ⊗ Δ(a)^ω` has a Weyl
  filtration, for every dominant `b`.
-/

universe u

namespace Tilting

open QuantumGroup
open scoped TensorProduct

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- If the twist of the Weyl module `Δ(a)` by the Chevalley involution is isomorphic to the Weyl
module `Δ(y)` of a dominant highest weight `y`, then for every dominant `b` the tensor product
of `Δ(b)` with the twist of `Δ(a)` has a Weyl filtration: it is isomorphic to `Δ(b) ⊗ Δ(y)`. -/
theorem hasWeylFiltration_tensorRep_weylModule_comp_chevalley_of (hC : C.IsFiniteType)
    {b a y : I → ℤ} (hb : C.IsDominant b) (hy : C.IsDominant y)
    (e : WeylModule C k ζ y ≃ₗ[k] WeylModule C k ζ a)
    (he : Hopf.IsRepHom (WeylModule.action C k ζ y)
      ((WeylModule.action C k ζ a).comp
        (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ)) e.toLinearMap) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
        (WeylModule C k ζ b ⊗[k] WeylModule C k ζ a) :=
      Module.compHom _ (Hopf.tensorRep (WeylModule.action C k ζ b)
        ((WeylModule.action C k ζ a).comp
          (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))).toRingHom
    HasWeylFiltration C k ζ (WeylModule C k ζ b ⊗[k] WeylModule C k ζ a) := by
  refine hasWeylFiltration_tensorRep_of_isFiniteType C ζ hC (WeylModule.action C k ζ b)
    ((WeylModule.action C k ζ a).comp (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ))
    ?_ ?_
  · exact hasFiltration_apply
      (fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) ⟨b, hb⟩
  · let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ a) :=
      Module.compHom (WeylModule C k ζ a) ((WeylModule.action C k ζ a).comp
        (RestrictedUq.chevalley (RootDatum.rootLattice C) k ζ)).toRingHom
    let e' : WeylModule.Carrier C k ζ y ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        WeylModule C k ζ a :=
      { toFun := e
        map_add' := e.map_add
        map_smul' := fun u w => LinearMap.congr_fun (he u) w
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv }
    exact (hasFiltration_apply
      (fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) ⟨y, hy⟩).of_linearEquiv e'

end Tilting
