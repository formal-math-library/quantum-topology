/-
The lattice of the tensor product of two integrable highest weight modules has a filtration by
lattices of integrable highest weight modules.
-/
import Canon.Lemmas.Tilting.Ribbon.GlobalDatumFiltration
import Canon.Lemmas.Tilting.Ribbon.TensorGlobalDatum
import Canon.Lemmas.Tilting.Ribbon.TensorTransportFiltration

/-!
# The filtration of the lattice `V_A'(n) ⊗ V_A'(m)`

Let `V(n)`, `V(m)` be integrable highest weight modules of the generic quantum group of a Cartan
datum of finite type, `U_A'` Lusztig's form over `A' = ℚ[q, q⁻¹]` and `V_A'(z) = U_A' v_z`.

* `Tilting.exists_hasFiltration_tensorMinus`: for Kashiwara's coproduct, the lattice
  `V_A'(n) ⊗ V_A'(m)` is the lattice of a global datum and has a filtration by submodules over
  `U_A'` with subquotients `V_A'(z)`.
* `Tilting.hasFiltration_tensorModuleRationalForm`: the same for the tensor product module of
  the Hopf algebra structure.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product with Kashiwara's coproduct is the
lattice of a global datum, and has a filtration by submodules over Lusztig's form whose
subquotients are lattices `V_A'(z)`. -/
theorem exists_hasFiltration_tensorMinus [Fintype I] (hC : C.IsFiniteType) (n m : I → ℕ) :
    ∃ D : GlobalDatum C (TensorMinus C n m),
      (∀ t, t ∈ D.lattice ↔ t ∈ tensorRationalForm C n m) ∧
      HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C)
        D.lattice := by
  obtain ⟨D, hD⟩ := exists_globalDatum_tensorMinus hC n m
  have := TensorMinus.finiteDimensional C n m hC
  exact ⟨D, hD, D.hasFiltration hC⟩

/-- **The lattice `V_A'(n) ⊗ V_A'(m)` of the tensor product module of `V(n)` and `V(m)` has a
filtration by submodules over Lusztig's form whose subquotients are lattices `V_A'(z)`.** -/
theorem hasFiltration_tensorModuleRationalForm [Fintype I] (hC : C.IsFiniteType)
    (n m : I → ℕ) :
    HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (RationalWeyl C)
      (tensorModuleRationalForm C n m) := by
  obtain ⟨D, hD, h⟩ := exists_hasFiltration_tensorMinus C hC n m
  exact hasFiltration_tensorModuleRationalForm_of C n m D.lattice hD h

end Tilting
