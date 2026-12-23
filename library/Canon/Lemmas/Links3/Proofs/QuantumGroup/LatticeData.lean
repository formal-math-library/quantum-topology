/-
The lattice data of a quantum group and root data of the type of its Cartan matrix.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumGroup.RootDatum
import Canon.QuantumGroup.RootLattice
import Canon.StandardForms.CanonicalBasis

/-!
# Lattice data and root data

Lattice data `QuantumGroup.RootDatum C Λ` of a quantum group consist of the elements `root i` of the
lattice `Λ` that indexes the `K_μ`, and of the pairings with the simple roots. A root datum `(Y, X)`
of the type of the Cartan matrix, in Lusztig's sense, gives lattice data on `Y`, with
`root i = d_i α_i^∨`.

## Main results

* `Published3.Links.LatticeData.exists_rootDatum_iff`: lattice data on a lattice come from a root
  datum exactly when every `root i` is divisible by `d_i`.
* `Published3.Links.LatticeData.root_rootDatumLattice`,
  `Published3.Links.LatticeData.pairing_rootDatumLattice`,
  `Published3.Links.LatticeData.rootDatumLattice_eq_mk`: the parts of the lattice data of a root
  datum.
* `Published3.Links.LatticeData.rootLattice_typeB2_ne`: the root lattice of type `B₂` does not come
  from a root datum.
-/

namespace Published3.Links.LatticeData

open QuantumGroup StandardForms.CanonicalBasis

variable {I : Type*} {C : CartanDatum I}

section RootDatum

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] (D : C.cartan.RootDatumOfType X Y)

/-- The element `root i` of the lattice data of a root datum is `d_i α_i^∨`. -/
theorem root_rootDatumLattice (i : I) :
    RootDatum.root (rootDatumLattice D) i = C.d i • D.coroot i :=
  rfl

/-- The pairings of the lattice data of a root datum are the pairings with the simple roots. -/
theorem pairing_rootDatumLattice (j : I) (y : Y) :
    RootDatum.pairing (rootDatumLattice D) j y = D.pairing y (D.root j) :=
  rfl

/-- The lattice data of a root datum are built from the elements `d_i α_i^∨` and the pairings with
the simple roots. -/
theorem rootDatumLattice_eq_mk :
    rootDatumLattice D = RootDatum.mk (fun i => C.d i • D.coroot i)
      (fun j => (D.pairing.flip (D.root j)).toAddMonoidHom)
      fun i j => by simp [D.pairing_coroot_root] :=
  rfl

end RootDatum

/-- Lattice data on a lattice `Y` are those of a root datum `(Y, X)` of the type of the Cartan
matrix, `X` being the dual lattice, exactly when every element `root i` is divisible by `d_i`. -/
theorem exists_rootDatum_iff {Y : Type*} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (R : RootDatum C Y) :
    (∃ D : C.cartan.RootDatumOfType (Module.Dual ℤ Y) Y, rootDatumLattice D = R) ↔
      ∀ i, ∃ y, C.d i • y = R.root i := by
  constructor
  · rintro ⟨D, rfl⟩ i
    exact ⟨D.coroot i, rfl⟩
  · intro h
    choose y hy using h
    have hp (i j : I) : R.pairing j (y i) = C.cartan i j := by
      have h1 := R.pairing_root i j
      rw [← hy, map_nsmul, nsmul_eq_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (C.d_pos i).ne') h1
    have hC {i j : I} (hij : C.cartan i j = 2) : i = j := by
      by_contra hne
      linarith [C.cartan_nonpos i j hne]
    refine ⟨{
      pairing := Module.Dual.eval ℤ Y
      isPerfPair := inferInstance
      root := fun j => (R.pairing j).toIntLinearMap
      coroot := y
      injective_root := fun i j hij => hC (by
        rw [← hp, ← C.cartan_diag i, ← hp]
        exact (DFunLike.congr_fun hij (y i)).symm)
      injective_coroot := fun i j hij => hC (by
        rw [← hp, ← C.cartan_diag j, ← hp]
        exact congrArg _ hij)
      pairing_coroot_root := hp }, Subtype.ext (Prod.ext (funext hy) rfl)⟩

/-- The root lattice of type `B₂` does not come from a root datum: the simple root `α₁`, whose
symmetrizer is `2`, is not divisible by `2`. -/
theorem rootLattice_typeB2_ne {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (D : CartanDatum.typeB2.cartan.RootDatumOfType X (Fin 2 →₀ ℤ)) :
    rootDatumLattice D ≠ RootDatum.rootLattice CartanDatum.typeB2 := by
  intro h
  have h1 : (2 : ℕ) • D.coroot 1 = Finsupp.single 1 1 := congrArg (fun R => RootDatum.root R 1) h
  have h2 := DFunLike.congr_fun h1 1
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul] at h2
  omega

end Published3.Links.LatticeData
