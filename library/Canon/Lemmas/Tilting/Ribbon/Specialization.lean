/-
Specialisation at a value of the parameter of modules over Lusztig's form of the generic quantum
group.
-/
import Canon.Lemmas.Tilting.BaseChange
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.QuantumGroup.IntegralFormHopf

/-!
# Specialisation of modules over Lusztig's form

Let `U_A'` be Lusztig's form of the generic quantum group of the root lattice datum of a Cartan
datum over `A' = ℚ[q, q⁻¹]`, `B` a commutative `ℚ`-algebra and `ζ` a unit of `B`.  The restricted
quantum group at `ζ` is `B ⊗_A' U_A'` (`QuantumGroup.RestrictedUq.rationalEquiv`), so the base
change `B ⊗_A' N` of a module `N` over `U_A'` along `q ↦ ζ` is a module over it.

* `Tilting.Specialization C B ζ N`: the module `B ⊗_A' N` over the restricted quantum group
  at `ζ`.
* `Tilting.Specialization.mk C B ζ N b x`: its element `b ⊗ x`.
* `Tilting.Specialization.action C B ζ N`: the action, as an algebra map.
-/

namespace Tilting

open QuantumGroup TensorProduct

variable {I : Type*} (C : CartanDatum I)

/-- A module over Lusztig's form `U_A'` is a module over `A' = ℚ[q, q⁻¹]` through the inclusion
of the scalars. -/
@[reducible]
noncomputable def lusztigFormLaurentModule (N : Type*) [AddCommGroup N]
    [Module (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) N] :
    Module (laurentSubalgebra ℚ ℚ) N :=
  Module.compHom N (algebraMap (laurentSubalgebra ℚ ℚ)
    (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)))

variable (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- The specialisation at `ζ` of a module `N` over Lusztig's form `U_A'`, `A' = ℚ[q, q⁻¹]`: the
base change `B ⊗_A' N` along the ring homomorphism `A' → B` with `q ↦ ζ`. -/
def Specialization (N : Type*) [AddCommGroup N]
    [Module (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) N] : Type _ :=
  letI := fieldSpecializationAlgebra ℚ B ζ
  letI := lusztigFormLaurentModule C N
  B ⊗[laurentSubalgebra ℚ ℚ] N

namespace Specialization

variable (N : Type*) [AddCommGroup N] [Module (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) N]

noncomputable instance instAddCommGroup : AddCommGroup (Specialization C B ζ N) := by
  delta Specialization; infer_instance

noncomputable instance instModuleBase : Module B (Specialization C B ζ N) := by
  delta Specialization; infer_instance

/-- The element `b ⊗ x` of the specialisation. -/
noncomputable def mk (b : B) (x : N) : Specialization C B ζ N :=
  letI := fieldSpecializationAlgebra ℚ B ζ
  letI := lusztigFormLaurentModule C N
  (b ⊗ₜ[laurentSubalgebra ℚ ℚ] x : B ⊗[laurentSubalgebra ℚ ℚ] N)

/-- The action of the restricted quantum group at `ζ` on the specialisation of a module over
Lusztig's form: through the identification of the restricted quantum group with `B ⊗_A' U_A'`,
the element `b ⊗ u` sends `c ⊗ x` to `b c ⊗ u x`. -/
noncomputable def action : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B]
    Module.End B (Specialization C B ζ N) :=
  letI := fieldSpecializationAlgebra ℚ B ζ
  letI := lusztigFormLaurentModule C N
  haveI : IsScalarTower (laurentSubalgebra ℚ ℚ) (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
      N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  (baseChangeAction (laurentSubalgebra ℚ ℚ) B (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
    N).comp (RestrictedUq.rationalEquiv (RootDatum.rootLattice C) B ζ).toAlgHom

noncomputable instance instModule :
    Module (RestrictedUq (RootDatum.rootLattice C) B ζ) (Specialization C B ζ N) :=
  Module.compHom _ (action C B ζ N).toRingHom

instance instIsScalarTower :
    IsScalarTower B (RestrictedUq (RootDatum.rootLattice C) B ζ) (Specialization C B ζ N) :=
  ⟨fun b u w => by
    change (action C B ζ N (b • u)) w = b • (action C B ζ N u) w
    rw [map_smul, LinearMap.smul_apply]⟩

end Specialization

end Tilting
