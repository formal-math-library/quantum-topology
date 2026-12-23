/-
Tilting modules of the restricted quantum group of finite type are closed under tensor products.
-/
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.DualWeylIso
import Canon.Lemmas.Tilting.Ribbon.WeylTensorFiltration
import Canon.Tilting.Category

/-!
# Tensor products of tilting modules

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `ζ` a unit of
`k`, roots of unity included.  The tensor product of two Weyl modules of the restricted quantum
group at `ζ` has a Weyl filtration
(`Tilting.hasWeylFiltration_tensorModule_weylModule_of_isFiniteType`).  Hence:

* `Tilting.hasWeylFiltration_tensorRep_of_isFiniteType`: modules with Weyl filtrations are
  closed under tensor products;
* `Tilting.hasDualWeylFiltration_tensorObj_of_isFiniteType`: so are the finite-dimensional
  modules with dual Weyl filtrations;
* `Tilting.isTilting_tensorObj_of_isFiniteType`, `Tilting.isMonoidal_isTilting_of_isFiniteType`:
  the tilting modules contain the trivial module and are closed under tensor products.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- The tensor product of two representations with Weyl filtrations has a Weyl filtration. -/
theorem hasWeylFiltration_tensorRep_of_isFiniteType (hC : C.IsFiniteType)
    {V X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasWeylFiltration C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      HasWeylFiltration C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V ⊗[k] X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    HasWeylFiltration C k ζ (V ⊗[k] X) := by
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V := Module.compHom V ρ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
    ⟨fun c a v => by
      change ρ (c • a) v = c • ρ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X := Module.compHom X σ.toRingHom
  have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
    ⟨fun c a v => by
      change σ (c • a) v = c • σ a v
      rw [map_smul, LinearMap.smul_apply]⟩
  exact HasFiltration.tensor k (RestrictedUq (RootDatum.rootLattice C) k ζ) hV hX
    fun i j => hasWeylFiltration_tensorModule_weylModule_of_isFiniteType C ζ hC i.2 j.2

/-- The tensor product of two finite-dimensional representations with dual Weyl filtrations has
a dual Weyl filtration. -/
theorem hasDualWeylFiltration_tensorObj_of_isFiniteType (hC : C.IsFiniteType)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
        Module.compHom M.V M.ρ.toRingHom
      HasDualWeylFiltration C k ζ M.V)
    (hN : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) N.V :=
        Module.compHom N.V N.ρ.toRingHom
      HasDualWeylFiltration C k ζ N.V) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (M ⊗ N).V :=
      Module.compHom (M ⊗ N).V (M ⊗ N).ρ.toRingHom
    HasDualWeylFiltration C k ζ (M ⊗ N).V := by
  have : Fact C.IsFiniteType := ⟨hC⟩
  have hD := hasWeylFiltration_tensorRep_of_isFiniteType C ζ hC (Nᘁ).ρ (Mᘁ).ρ
    (hasWeylFiltration_dualRep C ζ N.ρ hC hN) (hasWeylFiltration_dualRep C ζ M.ρ hC hM)
  have hDD := hasDualWeylFiltration_dualRep C ζ (Nᘁ ⊗ Mᘁ).ρ hD
  let e : (Nᘁ ⊗ Mᘁ)ᘁ ≅ M ⊗ N :=
    rightDualIso HasRightDual.exact (exactPairingCongrLeft (rightDualTensorIso M N).symm) ≪≫
      (PivotalCategoryB.pivotalIso (M ⊗ N)).symm
  exact hasDualWeylFiltration_of_iso C ζ e hDD

/-- The tensor product of two tilting modules is a tilting module. -/
theorem isTilting_tensorObj_of_isFiniteType (hC : C.IsFiniteType)
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (hN : isTilting C ζ N) : isTilting C ζ (M ⊗ N) :=
  ⟨RestrictedUq.isTypeOne_tensorRep hM.1 hN.1,
    hasWeylFiltration_tensorRep_of_isFiniteType C ζ hC M.ρ N.ρ hM.2.1 hN.2.1,
    hasDualWeylFiltration_tensorObj_of_isFiniteType C ζ hC hM.2.2 hN.2.2⟩

/-- For a Cartan datum of finite type, at every unit `ζ` of a field of characteristic zero, the
tilting modules contain the unit object and are closed under tensor products. -/
theorem isMonoidal_isTilting_of_isFiniteType (hC : C.IsFiniteType) :
    (isTilting C ζ).IsMonoidal where
  prop_unit := ⟨isTypeOne_trivialRep C k ζ, isTilting_trivialRep C k ζ⟩
  prop_tensor _ _ hM hN := isTilting_tensorObj_of_isFiniteType C ζ hC hM hN

end Tilting
