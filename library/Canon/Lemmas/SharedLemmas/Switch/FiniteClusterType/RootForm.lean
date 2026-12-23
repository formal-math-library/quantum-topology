import Canon.Lemmas.RootSystem.RootSum
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Mathlib.LinearAlgebra.StdBasis

/-!
# The symmetrized form on the root lattice of a Cartan datum

A Cartan datum has a root datum whose weights are the root lattice, with the unit vectors as simple
roots. Its invariant form is a symmetrized form of this root datum.
-/

open QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι)

/-- The root datum of a Cartan datum whose weights are the root lattice and whose coweights are
the dual lattice. -/
noncomputable def rootLatticeDatum :
    C.cartan.RootDatum (ι → ℤ) (Module.Dual ℤ (ι → ℤ)) where
  isGeneralizedCartan := ⟨C.cartan_diag, C.cartan_nonpos, C.cartan_eq_zero_iff⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot i := Pi.single i 1
  simpleCoroot i :=
    { toFun := fun x => C.toWeight x i
      map_add' := fun x y => congrFun (C.toWeight_add x y) i
      map_smul' := fun c x => congrFun (C.toWeight_smul c x) i }
  injective_simpleRoot i j h := by simpa [Pi.single_apply] using congrFun h i
  injective_simpleCoroot i j h := by
    by_contra hij
    have h1 := LinearMap.congr_fun h (Pi.single i 1)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, C.toWeight_single, CartanDatum.simpleRoot,
      C.cartan_diag] at h1
    have := C.cartan_nonpos j i (Ne.symm hij)
    omega
  pairing_simpleCoroot_simpleRoot i j := by
    simp [C.toWeight_single, CartanDatum.simpleRoot]

/-- The invariant form of a Cartan datum is a symmetrized form on its root lattice. -/
noncomputable def rootForm : (rootLatticeDatum C).SymmetrizedForm where
  form := LinearMap.mk₂ ℤ (fun x y => (C.form x (C.toWeight y) : ℚ))
    (fun _ _ _ => by rw [C.form_add_left]; push_cast; rfl)
    (fun _ _ _ => by rw [C.form_smul_left]; simp)
    (fun _ _ _ => by rw [C.toWeight_add, C.form_add_right]; push_cast; rfl)
    (fun _ _ _ => by rw [C.toWeight_smul, C.form_smul_right]; simp)
  symm μ ν := by simp [C.form_toWeight_comm μ ν]
  form_simpleRoot i μ := by
    simp only [rootLatticeDatum, LinearMap.mk₂_apply, C.form_single_left, C.toWeight_single,
      CartanDatum.simpleRoot, C.cartan_diag, LinearMap.id_coe, id_eq, LinearMap.coe_mk,
      AddHom.coe_mk]
    push_cast
    ring
  exists_form_simpleRoot_self i := ⟨C.d i, C.d_pos i, by
    simp only [rootLatticeDatum, LinearMap.mk₂_apply, C.form_single_left, C.toWeight_single,
      CartanDatum.simpleRoot, C.cartan_diag]
    push_cast
    ring⟩

end SharedLemmas.ClusterType
