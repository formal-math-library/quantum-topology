/-
Tilting modules in rank one are closed under tensor products and duals.
-/
import Canon.Tilting.Category
import Canon.Lemmas.Tilting.RankOneTensor
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.DualWeylIso
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The tilting modules in rank one form a monoidal subcategory

For a Cartan datum of rank one, at every unit `ζ` of a field of characteristic zero, roots of
unity included, the tilting modules among the finite-dimensional representations of the
restricted quantum group are closed under tensor products and duals.

* `Tilting.hasDualWeylFiltration_tensorRep`, `Tilting.isTilting_tensorRep`: dual Weyl
  filtrations and tilting modules are preserved by tensor products.  The dual Weyl filtration
  comes from the Weyl filtration of the tensor product of the duals.
* `Tilting.isTilting_tensorObj`: the tensor product of two tilting modules is a tilting module.
* `Tilting.isMonoidal_isTilting`, `Tilting.fact_isTilting_rightDual_of_unique`: the two closure
  properties, as the instances that the monoidal and pivotal structures of the category of
  tilting modules ask for.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- A Cartan datum of rank one is of finite type. -/
theorem isFiniteType_of_unique : C.IsFiniteType :=
  (CartanDatum.isLongestWord_singleton C default).isFiniteType

/-- In rank one the dual of a tilting module is a tilting module. -/
theorem isTilting_rightDual_of_unique
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (h : isTilting C ζ M) :
    isTilting C ζ Mᘁ :=
  ⟨RestrictedUq.IsTypeOne.dualRep h.1, isTilting_dualRep C ζ M.ρ (isFiniteType_of_unique C) h.2⟩

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
finite-dimensional representations with dual Weyl filtrations has a dual Weyl filtration: the
tensor product of the duals, in the opposite order, has a Weyl filtration, and its dual is
isomorphic to the tensor product. -/
theorem hasDualWeylFiltration_tensorObj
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
  have hC := isFiniteType_of_unique C
  have : Fact C.IsFiniteType := ⟨hC⟩
  have hD := hasWeylFiltration_tensorRep C ζ (Nᘁ).ρ (Mᘁ).ρ
    (hasWeylFiltration_dualRep C ζ N.ρ hC hN) (hasWeylFiltration_dualRep C ζ M.ρ hC hM)
  have hDD := hasDualWeylFiltration_dualRep C ζ (Nᘁ ⊗ Mᘁ).ρ hD
  let e : (Nᘁ ⊗ Mᘁ)ᘁ ≅ M ⊗ N :=
    rightDualIso HasRightDual.exact (exactPairingCongrLeft (rightDualTensorIso M N).symm) ≪≫
      (PivotalCategoryB.pivotalIso (M ⊗ N)).symm
  exact hasDualWeylFiltration_of_iso C ζ e hDD

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
finite-dimensional representations with dual Weyl filtrations, on which the restricted quantum
group acts through its coproduct, has a dual Weyl filtration. -/
theorem hasDualWeylFiltration_tensorRep {V X : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup X] [Module k X] [Module.Finite k X]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      HasDualWeylFiltration C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      HasDualWeylFiltration C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (TensorProduct k V X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    HasDualWeylFiltration C k ζ (TensorProduct k V X) :=
  hasDualWeylFiltration_tensorObj C ζ (M := { V := V, ρ := ρ }) (N := { V := X, ρ := σ }) hV hX

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
finite-dimensional tilting modules, on which the restricted quantum group acts through its
coproduct, is a tilting module. -/
theorem isTilting_tensorRep {V X : Type u} [AddCommGroup V] [Module k V]
    [Module.Finite k V] [AddCommGroup X] [Module k X] [Module.Finite k X]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k X)
    (hV : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom
      IsTilting C k ζ V)
    (hX : letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) X :=
        Module.compHom X σ.toRingHom
      IsTilting C k ζ X) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (TensorProduct k V X) :=
      Module.compHom _ (Hopf.tensorRep ρ σ).toRingHom
    IsTilting C k ζ (TensorProduct k V X) :=
  ⟨hasWeylFiltration_tensorRep C ζ ρ σ hV.1 hX.1,
    hasDualWeylFiltration_tensorRep C ζ ρ σ hV.2 hX.2⟩

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tensor product of two
tilting modules is a tilting module. -/
theorem isTilting_tensorObj {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hM : isTilting C ζ M) (hN : isTilting C ζ N) : isTilting C ζ (M ⊗ N) :=
  ⟨RestrictedUq.isTypeOne_tensorRep hM.1 hN.1, isTilting_tensorRep C ζ M.ρ N.ρ hM.2 hN.2⟩

/-- In rank one, at every unit `ζ` of a field of characteristic zero, the tilting modules
contain the unit object and are closed under tensor products. -/
instance isMonoidal_isTilting : (isTilting C ζ).IsMonoidal where
  prop_unit := ⟨isTypeOne_trivialRep C k ζ, isTilting_trivialRep C k ζ⟩
  prop_tensor _ _ hM hN := isTilting_tensorObj C ζ hM hN

/-- In rank one the tilting modules are closed under duals. -/
instance fact_isTilting_rightDual_of_unique :
    Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ) :=
  ⟨fun _ h => isTilting_rightDual_of_unique C ζ h⟩

end Tilting
