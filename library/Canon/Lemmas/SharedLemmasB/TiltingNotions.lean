/-
The notions of tilting module agree.
-/
import Canon.Export.QuantumGroup.RestrictedTilting
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.Tilting.ChainFiltration
import Canon.Tilting.Category

/-!
# The notions of tilting module

The library has tilting modules of the restricted quantum group over any commutative ring, with the
dual of a Weyl module taken through the antipode of the integral form
(`Tilting.IsTiltingModule`) or, for a Cartan datum of finite type, through that of the Hopf algebra
(`Export.IsTiltingOfIsFiniteType`), and the class of tilting modules among the finite-dimensional
representations over a field of characteristic zero (`Tilting.isTilting`).  They are one notion.

## Main results

* `SharedLemmasB.TiltingNotions.isTiltingOfIsFiniteType_iff`
* `SharedLemmasB.TiltingNotions.isTilting_iff`,
  `SharedLemmasB.TiltingNotions.isTilting_iff_isFiniteType`
-/

open QuantumGroup
open scoped TensorProduct

namespace SharedLemmasB.TiltingNotions

section Antipode

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ) (hC : C.IsFiniteType) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- For a Cartan datum of finite type the antipode of the restricted quantum group over any
commutative ring is the base change of the antipode of the integral form. -/
theorem antipodeHom_eq (x : RestrictedUq R B ζ) :
    letI := Export.restrictedHopfAlgebra R B ζ hC
    RestrictedUq.antipodeHom R B ζ x = MulOpposite.op (HopfAlgebra.antipode B x) := by
  let _ := specializationAlgebra B ζ
  let _ := Export.restrictedHopfAlgebra R B ζ hC
  have hq := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hq' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hadd : ∀ y z : RestrictedUq R B ζ,
      RestrictedUq.antipodeHom R B ζ y = MulOpposite.op (HopfAlgebra.antipode B y) →
      RestrictedUq.antipodeHom R B ζ z = MulOpposite.op (HopfAlgebra.antipode B z) →
      RestrictedUq.antipodeHom R B ζ (y + z) = MulOpposite.op (HopfAlgebra.antipode B (y + z)) :=
    fun y z hy hz => by rw [map_add, map_add, hy, hz, MulOpposite.op_add]
  refine TensorProduct.induction_on (motive := fun y : RestrictedUq R B ζ =>
    RestrictedUq.antipodeHom R B ζ y = MulOpposite.op (HopfAlgebra.antipode B y)) x
    ((map_zero _).trans (congrArg MulOpposite.op (map_zero (HopfAlgebra.antipode B))).symm)
    (fun b y => ?_) hadd
  exact (RestrictedUq.antipodeHom_tmul R B ζ b y ⟨_, Uq.antipode_mem_lusztigForm hq hq' y⟩
    rfl).trans (congrArg MulOpposite.op (RestrictedUq.antipode_tmul_ofIsFiniteType R hC B ζ b y
      ⟨_, Uq.antipode_mem_lusztigForm hq hq' y⟩ rfl).symm)

end Antipode

section Module

variable {I : Type*} [Fintype I] (C : CartanDatum I) (hC : C.IsFiniteType) (B : Type*)
  [CommRing B] (ζ : Bˣ) {V : Type*} [AddCommGroup V]
  [Module (RestrictedUq (RootDatum.rootLattice C) B ζ) V]

/-- Over every commutative ring the two notions of tilting module for a Cartan datum of finite type
are one. -/
theorem isTiltingOfIsFiniteType_iff :
    Export.IsTiltingOfIsFiniteType C hC B ζ V ↔ Tilting.IsTiltingModule C B ζ V := by
  have hd : ∀ (x : I → ℤ) u (φ : Module.Dual B (Tilting.WeylModule C B ζ x)),
      (letI := Export.restrictedHopfAlgebra (RootDatum.rootLattice C) B ζ hC;
        Hopf.dualRep (Tilting.WeylModule.action C B ζ x) u φ) =
      RestrictedUq.contragredient (Tilting.WeylModule.action C B ζ x) u φ := fun x u φ =>
    LinearMap.ext fun w => congrArg (fun z => φ (Tilting.WeylModule.action C B ζ x z w))
      (congrArg MulOpposite.unop (antipodeHom_eq (RootDatum.rootLattice C) hC B ζ u)).symm
  refine and_congr (Tilting.hasWeylFiltration_iff_exists_chain C B ζ) (exists_congr fun n =>
    exists_congr fun F => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun j => ⟨?_, ?_⟩))))
  · rintro ⟨x, e, he⟩
    exact ⟨x.1, x.2, ⟨{ e with map_smul' := fun u q => (he u q).trans (hd _ u (e q)) }⟩⟩
  · rintro ⟨x, hx, ⟨e⟩⟩
    exact ⟨⟨x, hx⟩, e.toAddEquiv, fun u q => (e.map_smul u q).trans (hd _ u (e q)).symm⟩

end Module

section Category

universe u

variable {I : Type*} (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)
  (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))

/-- The objects of the category of tilting modules are the tilting modules of type 1. -/
theorem isTilting_iff :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    Tilting.isTilting C ζ M ↔ RestrictedUq.IsTypeOne M.ρ ∧ Tilting.IsTiltingModule C k ζ M.V :=
  letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  and_congr Iff.rfl (Tilting.isTiltingModule_iff_isTilting C k ζ).symm

/-- The objects of the category of tilting modules of a Cartan datum of finite type are the tilting
modules of type 1. -/
theorem isTilting_iff_isFiniteType [Fintype I] (hC : C.IsFiniteType) :
    letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
      Module.compHom M.V M.ρ.toRingHom
    Tilting.isTilting C ζ M ↔
      RestrictedUq.IsTypeOne M.ρ ∧ Export.IsTiltingOfIsFiniteType C hC k ζ M.V :=
  letI : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) M.V :=
    Module.compHom M.V M.ρ.toRingHom
  (isTilting_iff C ζ M).trans (and_congr Iff.rfl (isTiltingOfIsFiniteType_iff C hC k ζ).symm)

end Category

end SharedLemmasB.TiltingNotions
