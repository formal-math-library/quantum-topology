/-
Small modules of a quantum group in matrix form, for examples of quantum invariants.
-/
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.Sl2WeylRep
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Small modules in matrix form

Modules of the quantum group `Uq K (s ^ D) (RootDatum.rootLattice C)`, with `D` the determinant
of the Cartan matrix, given by matrices, for use in examples and tests of the quantum invariants.

* `QuantumInvariant.trivialRep C s N`: the sum of `N` copies of the trivial module.
* `QuantumInvariant.weylRep s n hs`: the module of dimension `n + 1` of quantum `sl₂`, in the
  basis `e_0, …, e_n` with `e_0` the highest weight vector.
-/

namespace QuantumInvariant

open QuantumGroup

section Trivial

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) (N : ℕ)

/-- The sum of `N` copies of the trivial module of the quantum group, as matrices: an element
acts by the scalar matrix of its value under the trivial character. -/
noncomputable def trivialRep :
    Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K :=
  (Algebra.ofId K (Matrix (Fin N) (Fin N) K)).comp
    (Uq.trivialHom (s ^ C.index) (RootDatum.rootLattice C))

/-- An element acts on the trivial module by a scalar matrix. -/
theorem trivialRep_apply (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    trivialRep C s N u =
      Uq.trivialHom (s ^ C.index) (RootDatum.rootLattice C) u • (1 : Matrix (Fin N) (Fin N) K) := by
  simp [trivialRep, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- `E_i` acts by zero on the trivial module. -/
@[simp]
theorem trivialRep_E (i : I) :
    trivialRep C s N (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) = 0 := by
  simp [trivialRep_apply]

/-- `F_i` acts by zero on the trivial module. -/
@[simp]
theorem trivialRep_F (i : I) :
    trivialRep C s N (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) = 0 := by
  simp [trivialRep_apply]

/-- `K_μ` acts by the identity on the trivial module. -/
@[simp]
theorem trivialRep_K (μ : I →₀ ℤ) :
    trivialRep C s N (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) μ) = 1 := by
  simp [trivialRep_apply]

end Trivial

section Weyl

open CartanDatum

variable {K : Type*} [Field K] (s : Kˣ)

/-- The determinant of the Cartan matrix of `A₁` is `2`. -/
theorem index_typeA_one : (typeA 1).index = 2 := by
  have hc : (typeA 1).cartan = !![2] := by decide
  simp [index, hc]

/-- The Cartan datum of type `A₁` is that of a simple Lie algebra, `sl₂`. -/
theorem isSimple_typeA_one : (typeA 1).IsSimple := by
  refine ⟨fun β hβ => ?_, by decide, ⟨0, rfl⟩⟩
  have h0 : β 0 ≠ 0 := fun h => hβ (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have hc : (typeA 1).cartan = !![2] := by decide
  have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
  have e : (typeA 1).rootNorm β = 2 * β 0 ^ 2 := by
    simp [rootNorm, form, toWeight, simpleRoot, hc, hd]
    ring
  rw [e]
  positivity

/-- The parameter `v = (s ^ D) ^ d` of quantum `sl₂` is `s ^ 2`. -/
theorem typeA_one_param : (s ^ (typeA 1).index) ^ (typeA 1).d default = s ^ 2 := by
  rw [index_typeA_one]
  have hd : (typeA 1).d default = 1 := rfl
  rw [hd, pow_one]
  rfl

/-- For `s ^ 4 ≠ 1` the parameter `v = s ^ 2` of quantum `sl₂` has `v - v⁻¹ ≠ 0`. -/
theorem typeA_one_param_sub_inv_ne_zero (hs : (s : K) ^ 4 ≠ 1) :
    (((s ^ (typeA 1).index) ^ (typeA 1).d default : Kˣ) : K) -
      ((((s ^ (typeA 1).index) ^ (typeA 1).d default)⁻¹ : Kˣ) : K) ≠ 0 := by
  rw [typeA_one_param]
  intro h
  apply hs
  have h2 : ((s ^ 2 : Kˣ) : K) = (((s ^ 2)⁻¹ : Kˣ) : K) := sub_eq_zero.mp h
  have h3 : ((s ^ 2 : Kˣ) : K) * ((s ^ 2 : Kˣ) : K) = 1 := by
    nth_rewrite 2 [h2]
    exact Units.mul_inv _
  calc (s : K) ^ 4 = ((s ^ 2 : Kˣ) : K) * ((s ^ 2 : Kˣ) : K) := by push_cast; ring
    _ = 1 := h3

/-- The module of dimension `n + 1` of quantum `sl₂`, the quantum group of the Cartan datum
`A₁` with parameter `v = s ^ 2`, as matrices in the basis `e_0, …, e_n`:
`K e_j = v ^ (n - 2 j) e_j`, `E e_j = [n - j + 1] e_(j - 1)`, `F e_j = [j + 1] e_(j + 1)`.  It
needs `s ^ 4 ≠ 1`. -/
noncomputable def weylRep (n : ℕ) (hs : (s : K) ^ 4 ≠ 1) :
    Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
      Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Sl2Weyl.rootLatticeRep (s ^ (typeA 1).index) n (typeA_one_param_sub_inv_ne_zero s hs)

variable (n : ℕ) (hs : (s : K) ^ 4 ≠ 1)

/-- `E` acts on the module `weylRep` by the matrix `Sl2Weyl.E` at `v = s ^ 2`. -/
@[simp]
theorem weylRep_E (i : Fin 1) :
    weylRep s n hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      Sl2Weyl.E (s ^ 2) n := by
  rw [weylRep, Sl2Weyl.rootLatticeRep_E, typeA_one_param]

/-- `F` acts on the module `weylRep` by the matrix `Sl2Weyl.F` at `v = s ^ 2`. -/
@[simp]
theorem weylRep_F (i : Fin 1) :
    weylRep s n hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      Sl2Weyl.F (s ^ 2) n := by
  rw [weylRep, Sl2Weyl.rootLatticeRep_F, typeA_one_param]

/-- `K_μ` acts on the module `weylRep` diagonally: `K_μ e_j = v ^ ((n - 2 j) * μ 0) e_j` with
`v = s ^ 2`. -/
theorem weylRep_K (μ : Fin 1 →₀ ℤ) :
    weylRep s n hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        ((s ^ (2 * (((n : ℤ) - 2 * ((j : ℕ) : ℤ)) * μ 0)) : Kˣ) : K) := by
  rw [weylRep, Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_K, Sl2Weyl.torus]
  congr 1
  funext j
  rw [index_typeA_one, ← zpow_mul]
  congr 2
  have hd : (typeA 1).d 0 = 1 := rfl
  have hc : (typeA 1).cartan 0 0 = 2 := by decide
  have hμ : μ = Finsupp.single 0 (μ 0) :=
    Finsupp.ext fun i => by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  have hp : (RootDatum.rootLattice (typeA 1)).pairing 0 μ = 2 * μ 0 := by
    rw [hμ]
    simp [RootDatum.rootLattice, hd, hc, mul_comm]
  have hw : Sl2Weyl.rootLatticeWeight (typeA 1) n μ = (n : ℤ) * μ 0 := by
    simp [Sl2Weyl.rootLatticeWeight, hd]
  rw [hw, show (default : Fin 1) = 0 from rfl, hp]
  ring

/-- On the module of dimension `2`, `E e_1 = e_0` and `E e_0 = 0`. -/
theorem weylRep_one_E (i : Fin 1) :
    weylRep s 1 hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      !![0, 1; 0, 0] := by
  rw [weylRep_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.E, Sl2Weyl.up_apply, qInt_one]

/-- On the module of dimension `2`, `F e_0 = e_1` and `F e_1 = 0`. -/
theorem weylRep_one_F (i : Fin 1) :
    weylRep s 1 hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      !![0, 0; 1, 0] := by
  rw [weylRep_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.F, Sl2Weyl.down_apply, qInt_one]

/-- On the module of dimension `2`, `K_μ e_0 = v ^ (μ 0) e_0` and `K_μ e_1 = v ^ (-μ 0) e_1`,
with `v = s ^ 2`. -/
theorem weylRep_one_K (μ : Fin 1 →₀ ℤ) :
    weylRep s 1 hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
      !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)] := by
  rw [weylRep_K]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]

/-- The sum of the positive roots of `A₁` is the simple root. -/
theorem twoRho_typeA_one : (typeA 1).twoRho 0 = 1 := by
  rw [twoRho_apply_of_positiveRoots_eq _ positiveRoots_typeA1]
  rfl

end Weyl

end QuantumInvariant
