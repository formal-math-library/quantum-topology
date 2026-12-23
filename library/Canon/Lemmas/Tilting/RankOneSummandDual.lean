/-
Direct summands of tilting modules over the restricted quantum group of rank one.
-/
import Canon.Lemmas.Tilting.DualProd
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.RankOneSummand

/-!
# Direct summands of tilting modules, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field
of characteristic zero.  For finite-dimensional representations of type 1:

* `Tilting.hasDualWeylFiltration_prodRep_iff`: a direct sum has a dual Weyl filtration if and
  only if both summands have one;
* `Tilting.isTilting_prodRep_iff`: a direct sum is a tilting module if and only if both summands
  are tilting modules;
* `Tilting.isTilting_prod_iff`: the same for the tilting modules among the finite-dimensional
  representations.
-/

namespace Tilting

open QuantumGroup

section Rep

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')

/-- In rank one, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations of type 1 has a dual Weyl filtration if
and only if both summands have dual Weyl filtrations. -/
theorem hasDualWeylFiltration_prodRep_iff (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V × V') :=
        Module.compHom _ (Hopf.prodRep ρ σ).toRingHom;
      HasDualWeylFiltration C k ζ (V × V')) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      HasDualWeylFiltration C k ζ V) ∧
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
        Module.compHom V' σ.toRingHom;
      HasDualWeylFiltration C k ζ V') := by
  have hC := isFiniteType_of_unique C
  refine (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ (Hopf.prodRep ρ σ) hC).trans ?_
  refine Iff.trans ?_ (and_congr
    (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ ρ hC).symm
    (hasDualWeylFiltration_iff_hasWeylFiltration_dualRep C ζ σ hC).symm)
  refine Iff.trans ?_ (hasWeylFiltration_prodRep_iff C ζ (Hopf.dualRep ρ) (Hopf.dualRep σ)
    (RestrictedUq.IsTypeOne.dualRep hρ) (RestrictedUq.IsTypeOne.dualRep hσ))
  have he := isRepHom_dualProdDualEquivDual ρ σ
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k (V × V')) :=
    Module.compHom _ (Hopf.dualRep (Hopf.prodRep ρ σ)).toRingHom
  let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ)
      (Module.Dual k V × Module.Dual k V') :=
    Module.compHom _ (Hopf.prodRep (Hopf.dualRep ρ) (Hopf.dualRep σ)).toRingHom
  exact ⟨fun h => HasFiltration.of_linearEquiv
      (Hopf.IsRepHom.toLinearEquiv (Module.dualProdDualEquivDual k V V').symm he.symm) h,
    fun h => HasFiltration.of_linearEquiv
      (Hopf.IsRepHom.toLinearEquiv (Module.dualProdDualEquivDual k V V') he) h⟩

/-- In rank one, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations of type 1 is a tilting module if and only
if both summands are tilting modules. -/
theorem isTilting_prodRep_iff (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (V × V') :=
        Module.compHom _ (Hopf.prodRep ρ σ).toRingHom;
      IsTilting C k ζ (V × V')) ↔
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V :=
        Module.compHom V ρ.toRingHom;
      IsTilting C k ζ V) ∧
    (letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V' :=
        Module.compHom V' σ.toRingHom;
      IsTilting C k ζ V') := by
  have h1 := hasWeylFiltration_prodRep_iff C ζ ρ σ hρ hσ
  have h2 := hasDualWeylFiltration_prodRep_iff C ζ ρ σ hρ hσ
  constructor
  · rintro ⟨hW, hD⟩
    exact ⟨⟨(h1.1 hW).1, (h2.1 hD).1⟩, (h1.1 hW).2, (h2.1 hD).2⟩
  · rintro ⟨⟨hW, hD⟩, hW', hD'⟩
    exact ⟨h1.2 ⟨hW, hW'⟩, h2.2 ⟨hD, hD'⟩⟩

end Rep

section Module

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k]
  (ζ : kˣ)
variable {V V' : Type u} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) V']
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) V'] [Module.Finite k V']

/-- In rank one, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional modules of type 1 has a dual Weyl filtration if and only
if both summands have dual Weyl filtrations. -/
theorem hasDualWeylFiltration_prod_iff
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    HasDualWeylFiltration C k ζ (V × V') ↔
      HasDualWeylFiltration C k ζ V ∧ HasDualWeylFiltration C k ζ V' :=
  hasDualWeylFiltration_prodRep_iff C ζ (Algebra.lsmul k k V) (Algebra.lsmul k k V') hV hV'

/-- In rank one, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional modules of type 1 is a tilting module if and only if both
summands are tilting modules. -/
theorem isTilting_prod_iff_of_isTypeOne
    (hV : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V))
    (hV' : RestrictedUq.IsTypeOne
      (Algebra.lsmul k k V' : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V')) :
    IsTilting C k ζ (V × V') ↔ IsTilting C k ζ V ∧ IsTilting C k ζ V' :=
  isTilting_prodRep_iff C ζ (Algebra.lsmul k k V) (Algebra.lsmul k k V') hV hV'

end Module

section FDRep

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- In rank one, over a field of characteristic zero, at every value of the parameter: the
direct sum of two finite-dimensional representations is a tilting module if and only if both
summands are tilting modules. -/
theorem isTilting_prod_iff (M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    isTilting C ζ (Hopf.FDRep.prod M N) ↔ isTilting C ζ M ∧ isTilting C ζ N := by
  constructor
  · rintro ⟨hT, h⟩
    have hM : RestrictedUq.IsTypeOne M.ρ :=
      RestrictedUq.IsTypeOne.of_injective (Hopf.isRepHom_inl M.ρ N.ρ) LinearMap.inl_injective hT
    have hN : RestrictedUq.IsTypeOne N.ρ :=
      RestrictedUq.IsTypeOne.of_injective (Hopf.isRepHom_inr M.ρ N.ρ) LinearMap.inr_injective hT
    have h' := (isTilting_prodRep_iff C ζ M.ρ N.ρ hM hN).1 h
    exact ⟨⟨hM, h'.1⟩, hN, h'.2⟩
  · rintro ⟨⟨hM, h⟩, hN, h'⟩
    exact ⟨RestrictedUq.IsTypeOne.prod hM hN, (isTilting_prodRep_iff C ζ M.ρ N.ρ hM hN).2 ⟨h, h'⟩⟩

end FDRep

end Tilting
