import Canon.Lemmas.QuantumGroup.B2SpinModule
import Canon.Lemmas.QuantumGroup.Sl2Braiding
import Canon.Lemmas.QuantumGroup.WeightBasis
import Canon.Lemmas.QuantumGroup.WeightModule
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.QuantumGroup.WeightModule
import Canon.QuantumInvariant.WeightForm
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The braiding of the spin module of quantum `so₅` with itself

Let `s` be a unit of a field `k` which is not a root of unity.  The Cartan datum of type `B₂` has
the short simple root `α₀` and the long simple root `α₁`, symmetrizers `1` and `2`, and a Cartan
matrix of determinant `2`: the quantum group has the parameter `q = s ^ 2`, with `q₀ = s ^ 2` and
`q₁ = s ^ 4`.  Its spin module `V` has the basis `e₀`, `e₁`, `e₂`, `e₃` of weights `ϖ₀`,
`ϖ₁ - ϖ₀`, `ϖ₀ - ϖ₁`, `-ϖ₀`.  This file gives the braiding of `V` with itself in the basis
`e_a ⊗ e_b` and proves that it commutes with the action of the quantum group on `V ⊗ V` through
the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, `Δ K_μ = K_μ ⊗ K_μ`,
and that it sends `v ⊗ w` to `s ^ (2 (x, y)) • w ⊗ v` for `v` a highest weight vector of weight
`x` and `w` a vector of weight `y`.  It is the smallest example in which the symmetrizers of the
Cartan datum are not all `1`.

## Main definitions

* `QuantumGroup.B2Braiding.V`, `QuantumGroup.B2Braiding.e`: the spin module and its basis
  vectors; `QuantumGroup.B2Braiding.wt`: the coordinates of their weights.
* `QuantumGroup.B2Braiding.braid`: the braiding of `V` with itself.
-/

namespace QuantumGroup

namespace B2Braiding

open scoped TensorProduct

open CartanDatum (typeB2)

open Sl2Braiding (smul_tmul_left)

variable {k : Type*} [Field k] (s : kˣ) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)

/-- The determinant of the Cartan matrix of type `B₂` is `2`. -/
theorem index_typeB2 : typeB2.index = 2 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  simp [CartanDatum.index, hc, Matrix.det_fin_two]

include hs in
/-- The parameter `q = s ^ D` is not a root of unity. -/
theorem param_pow_ne_one (m : ℕ) (hm : m ≠ 0) : (s ^ typeB2.index) ^ m ≠ 1 := by
  rw [index_typeB2]
  intro h
  refine hs (2 * m) (by omega) ?_
  rw [pow_mul]
  exact_mod_cast h

include hs in
/-- `q ^ 4 ≠ 1`. -/
theorem param_pow_four_ne_one : ((s ^ typeB2.index : kˣ) : k) ^ 4 ≠ 1 := fun h =>
  param_pow_ne_one s hs 4 (by norm_num) (Units.ext (by simpa using h))

/-- The spin module of the quantum group of type `B₂` at `q = s ^ 2`. -/
abbrev V : Type _ :=
  RepModule (columnRep (B2Spin.rep (s ^ typeB2.index) (param_pow_four_ne_one s hs)))

/-- The basis vectors `e₀` (of highest weight), `e₁`, `e₂`, `e₃` of the spin module. -/
noncomputable def e (j : Fin 4) : V s hs :=
  RepModule.of _ (Pi.single j 1)

variable {s hs}

/-- The action of `E₀` and `E₁` in coordinates: `E₀ (a, b, c, d) = (b, 0, d, 0)` and
`E₁ (a, b, c, d) = (0, c, 0, 0)`. -/
theorem E_smul_of (i : Fin 2) (x : Fin 4 → k) :
    Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i •
        RepModule.of (columnRep (B2Spin.rep (s ^ typeB2.index) (param_pow_four_ne_one s hs))) x =
      RepModule.of _ (![![x 1, 0, x 3, 0], ![0, x 2, 0, 0]] i) := by
  rw [RepModule.smul_of, columnRep_apply, B2Spin.rep_E]
  congr 1
  fin_cases i <;> funext a <;> fin_cases a <;>
    simp [B2Spin.E, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The action of `F₀` and `F₁` in coordinates: `F₀ (a, b, c, d) = (0, a, 0, c)` and
`F₁ (a, b, c, d) = (0, 0, b, 0)`. -/
theorem F_smul_of (i : Fin 2) (x : Fin 4 → k) :
    Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i •
        RepModule.of (columnRep (B2Spin.rep (s ^ typeB2.index) (param_pow_four_ne_one s hs))) x =
      RepModule.of _ (![![0, x 0, 0, x 2], ![0, 0, x 1, 0]] i) := by
  rw [RepModule.smul_of, columnRep_apply, B2Spin.rep_F]
  congr 1
  fin_cases i <;> funext a <;> fin_cases a <;>
    simp [B2Spin.F, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The action of `K₀` and `K₁` in coordinates: `K₀ = diag (q, q⁻¹, q, q⁻¹)` and
`K₁ = diag (1, q², q⁻², 1)`, with `q = s ^ 2`. -/
theorem K_smul_of (i : Fin 2) (x : Fin 4 → k) :
    Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (Finsupp.single i 1) •
        RepModule.of (columnRep (B2Spin.rep (s ^ typeB2.index) (param_pow_four_ne_one s hs))) x =
      RepModule.of _ (![![((s ^ typeB2.index : kˣ) : k) * x 0,
          (((s ^ typeB2.index)⁻¹ : kˣ) : k) * x 1, ((s ^ typeB2.index : kˣ) : k) * x 2,
          (((s ^ typeB2.index)⁻¹ : kˣ) : k) * x 3],
        ![x 0, (((s ^ typeB2.index) ^ 2 : kˣ) : k) * x 1,
          ((((s ^ typeB2.index) ^ 2)⁻¹ : kˣ) : k) * x 2, x 3]] i) := by
  rw [RepModule.smul_of, columnRep_apply, B2Spin.rep_K]
  congr 1
  fin_cases i <;> funext a <;> fin_cases a <;>
    simp [B2Spin.K, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The coordinates, in the fundamental weights, of the weights `ϖ₀`, `ϖ₁ - ϖ₀`, `ϖ₀ - ϖ₁`, `-ϖ₀`
of the basis vectors of the spin module. -/
def wt (j : Fin 4) : Fin 2 → ℤ :=
  ![![1, 0], ![-1, 1], ![1, -1], ![-1, 0]] j

/-- The basis vector `e_j` is an eigenvector of `K_i` for the eigenvalue `q_i ^ (x i)`, where `x`
holds the coordinates of its weight. -/
theorem K_single_smul_e (i : Fin 2) (j : Fin 4) :
    Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (Finsupp.single i 1) • e s hs j =
      ((((s ^ typeB2.index) ^ typeB2.d i) ^ wt j i : kˣ) : k) • e s hs j := by
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  rw [e, K_smul_of (hs := hs), ← map_smul]
  congr 1
  fin_cases i <;> fin_cases j <;> funext a <;> fin_cases a <;> simp [wt, d0, d1]

/-- The basis vector `e_j` is a weight vector. -/
theorem e_mem_weightSpace (j : Fin 4) :
    e s hs j ∈ weightSpace (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (V s hs)
      (typeB2.weight (wt j)) := by
  rw [mem_weightSpace_rootLattice_iff]
  intro i
  rw [K_single_smul_e, CartanDatum.weight_single, one_mul, zpow_mul, zpow_natCast]

/-- `K_μ e_j = q ^ (μ, wt j) e_j`. -/
theorem K_smul_e (μ : Fin 2 →₀ ℤ) (j : Fin 4) :
    Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) μ • e s hs j =
      (((s ^ typeB2.index) ^ typeB2.weight (wt j) μ : kˣ) : k) • e s hs j :=
  e_mem_weightSpace j μ

/-- `K₀` and `K₁` on the basis vectors, in powers of `s`: the eigenvalues are
`s², s⁻², s², s⁻²` and `1, s⁴, s⁻⁴, 1`. -/
theorem K_single_smul_e_eq (i : Fin 2) (j : Fin 4) :
    Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (Finsupp.single i 1) • e s hs j =
      (![![(s : k) ^ 2, ((s : k) ^ 2)⁻¹, (s : k) ^ 2, ((s : k) ^ 2)⁻¹],
        ![1, (s : k) ^ 4, ((s : k) ^ 4)⁻¹, 1]] i j) • e s hs j := by
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  rw [K_single_smul_e]
  congr 1
  rw [index_typeB2]
  fin_cases i <;> fin_cases j <;> simp [wt, d0, d1] <;> ring

/-- `K₀⁻¹` and `K₁⁻¹` on the basis vectors, in powers of `s`: the eigenvalues are
`s⁻², s², s⁻², s²` and `1, s⁻⁴, s⁴, 1`. -/
theorem K_neg_single_smul_e_eq (i : Fin 2) (j : Fin 4) :
    Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (-Finsupp.single i 1) • e s hs j =
      (![![((s : k) ^ 2)⁻¹, (s : k) ^ 2, ((s : k) ^ 2)⁻¹, (s : k) ^ 2],
        ![1, ((s : k) ^ 4)⁻¹, (s : k) ^ 4, 1]] i j) • e s hs j := by
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  rw [K_smul_e, ← Finsupp.single_neg, CartanDatum.weight_single]
  congr 1
  rw [index_typeB2]
  fin_cases i <;> fin_cases j <;> simp [wt, d0, d1, zpow_neg] <;> ring

/-- `E₀ e₁ = e₀`, `E₀ e₃ = e₂`, `E₁ e₂ = e₁`, and the other `E_i e_j` are zero. -/
theorem E_smul_e (i : Fin 2) (j : Fin 4) :
    Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i • e s hs j =
      ![![0, e s hs 0, 0, e s hs 2], ![0, 0, e s hs 1, 0]] i j := by
  rw [e, E_smul_of (hs := hs)]
  fin_cases i <;> fin_cases j <;>
    simp only [e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      ← map_zero (RepModule.of (columnRep (B2Spin.rep (s ^ typeB2.index)
        (param_pow_four_ne_one s hs))))] <;>
    congr 1 <;> funext a <;> fin_cases a <;> simp

/-- `F₀ e₀ = e₁`, `F₀ e₂ = e₃`, `F₁ e₁ = e₂`, and the other `F_i e_j` are zero. -/
theorem F_smul_e (i : Fin 2) (j : Fin 4) :
    Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i • e s hs j =
      ![![e s hs 1, 0, e s hs 3, 0], ![0, e s hs 2, 0, 0]] i j := by
  rw [e, F_smul_of (hs := hs)]
  fin_cases i <;> fin_cases j <;>
    simp only [e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      ← map_zero (RepModule.of (columnRep (B2Spin.rep (s ^ typeB2.index)
        (param_pow_four_ne_one s hs))))] <;>
    congr 1 <;> funext a <;> fin_cases a <;> simp

variable (s hs)

/-- The basis `e₀`, `e₁`, `e₂`, `e₃` of the spin module. -/
noncomputable def basis : Module.Basis (Fin 4) k (V s hs) :=
  (Pi.basisFun k (Fin 4)).map (RepModule.of _)

/-- The vectors of the basis are the `e_j`. -/
theorem basis_apply (j : Fin 4) : basis s hs j = e s hs j := by
  simp [basis, e]

/-- The basis vectors are not zero. -/
theorem e_ne_zero (j : Fin 4) : e s hs j ≠ 0 := by
  rw [← basis_apply]
  exact Module.Basis.ne_zero _ _

/-- The basis vectors span the spin module. -/
theorem span_range_e : Submodule.span k (Set.range (e s hs)) = ⊤ := by
  have h : e s hs = basis s hs := funext fun j => (basis_apply s hs j).symm
  rw [h]
  exact (basis s hs).span_eq

/-- The weights of the four basis vectors are pairwise different. -/
theorem weight_wt_injective : Function.Injective fun j : Fin 4 => typeB2.weight (wt j) := by
  intro a b h
  have h1 := typeB2.weight_injective h
  have h2 := congrFun h1 0
  have h3 := congrFun h1 1
  revert h2 h3
  fin_cases a <;> fin_cases b <;> simp [wt]

/-- The braiding of the spin module of type `B₂` with itself, in the basis `e_a ⊗ e_b`, for
`q = s ^ 2`.  On `e₀ ⊗ e_b` it is `q, 1, 1, q⁻¹` times `e_b ⊗ e₀`, the values `q ^ (ϖ₀, μ)` at
the weights `μ` of the `e_b`; for instance
`e₁ ⊗ e₀ ↦ e₀ ⊗ e₁ + (q - q⁻¹) e₁ ⊗ e₀` and
`e₂ ⊗ e₁ ↦ q⁻¹ e₁ ⊗ e₂ + q⁻¹ (q² - q⁻²) e₂ ⊗ e₁ - q⁻³ (q - q⁻¹) e₃ ⊗ e₀`, where the long
root enters through `q₁ = q²`. -/
noncomputable def braid : V s hs ⊗[k] V s hs →ₗ[k] V s hs ⊗[k] V s hs :=
  ((basis s hs).tensorProduct (basis s hs)).constr k fun p =>
    ![![(s : k) ^ 2 • e s hs 0 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 0,
        e s hs 2 ⊗ₜ[k] e s hs 0,
        ((s : k) ^ 2)⁻¹ • e s hs 3 ⊗ₜ[k] e s hs 0],
      ![e s hs 0 ⊗ₜ[k] e s hs 1 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 0,
        (s : k) ^ 2 • e s hs 1 ⊗ₜ[k] e s hs 1,
        ((s : k) ^ 2)⁻¹ • e s hs 2 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)) • e s hs 3 ⊗ₜ[k] e s hs 0,
        e s hs 3 ⊗ₜ[k] e s hs 1],
      ![e s hs 0 ⊗ₜ[k] e s hs 2 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 2 ⊗ₜ[k] e s hs 0,
        ((s : k) ^ 2)⁻¹ • e s hs 1 ⊗ₜ[k] e s hs 2 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 1 +
          (-(((s : k) ^ 6)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹))) • e s hs 3 ⊗ₜ[k] e s hs 0,
        (s : k) ^ 2 • e s hs 2 ⊗ₜ[k] e s hs 2,
        e s hs 3 ⊗ₜ[k] e s hs 2],
      ![((s : k) ^ 2)⁻¹ • e s hs 0 ⊗ₜ[k] e s hs 3 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)) • e s hs 1 ⊗ₜ[k] e s hs 2 +
          (-(((s : k) ^ 6)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹))) • e s hs 2 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) * (1 + ((s : k) ^ 8)⁻¹)) • e s hs 3 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 3 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 3 ⊗ₜ[k] e s hs 1,
        e s hs 2 ⊗ₜ[k] e s hs 3 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 3 ⊗ₜ[k] e s hs 2,
        (s : k) ^ 2 • e s hs 3 ⊗ₜ[k] e s hs 3]] p.1 p.2

/-- The values of the braiding on the tensors `e_a ⊗ e_b`. -/
theorem braid_tmul (a b : Fin 4) :
    braid s hs (e s hs a ⊗ₜ[k] e s hs b) =
      ![![(s : k) ^ 2 • e s hs 0 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 0,
        e s hs 2 ⊗ₜ[k] e s hs 0,
        ((s : k) ^ 2)⁻¹ • e s hs 3 ⊗ₜ[k] e s hs 0],
      ![e s hs 0 ⊗ₜ[k] e s hs 1 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 1 ⊗ₜ[k] e s hs 0,
        (s : k) ^ 2 • e s hs 1 ⊗ₜ[k] e s hs 1,
        ((s : k) ^ 2)⁻¹ • e s hs 2 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)) • e s hs 3 ⊗ₜ[k] e s hs 0,
        e s hs 3 ⊗ₜ[k] e s hs 1],
      ![e s hs 0 ⊗ₜ[k] e s hs 2 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 2 ⊗ₜ[k] e s hs 0,
        ((s : k) ^ 2)⁻¹ • e s hs 1 ⊗ₜ[k] e s hs 2 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 4 - ((s : k) ^ 4)⁻¹)) • e s hs 2 ⊗ₜ[k] e s hs 1 +
          (-(((s : k) ^ 6)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹))) • e s hs 3 ⊗ₜ[k] e s hs 0,
        (s : k) ^ 2 • e s hs 2 ⊗ₜ[k] e s hs 2,
        e s hs 3 ⊗ₜ[k] e s hs 2],
      ![((s : k) ^ 2)⁻¹ • e s hs 0 ⊗ₜ[k] e s hs 3 +
          (((s : k) ^ 2)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹)) • e s hs 1 ⊗ₜ[k] e s hs 2 +
          (-(((s : k) ^ 6)⁻¹ * ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹))) • e s hs 2 ⊗ₜ[k] e s hs 1 +
          (((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) * (1 + ((s : k) ^ 8)⁻¹)) • e s hs 3 ⊗ₜ[k] e s hs 0,
        e s hs 1 ⊗ₜ[k] e s hs 3 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 3 ⊗ₜ[k] e s hs 1,
        e s hs 2 ⊗ₜ[k] e s hs 3 + ((s : k) ^ 2 - ((s : k) ^ 2)⁻¹) • e s hs 3 ⊗ₜ[k] e s hs 2,
        (s : k) ^ 2 • e s hs 3 ⊗ₜ[k] e s hs 3]] a b := by
  rw [← basis_apply, ← basis_apply, ← Module.Basis.tensorProduct_apply, braid,
    Module.Basis.constr_basis]

/-- Two linear maps on the tensor square of the spin module are equal when they agree on the
sixteen tensors `e_a ⊗ e_b`. -/
theorem ext_tmul {M : Type*} [AddCommGroup M] [Module k M]
    {f g : V s hs ⊗[k] V s hs →ₗ[k] M}
    (h : ∀ a b : Fin 4, f (e s hs a ⊗ₜ[k] e s hs b) = g (e s hs a ⊗ₜ[k] e s hs b)) : f = g := by
  refine ((basis s hs).tensorProduct (basis s hs)).ext fun p => ?_
  rw [Module.Basis.tensorProduct_apply, basis_apply, basis_apply]
  exact h _ _

/-- The tensors `e_a ⊗ e_b` are not zero. -/
theorem e_tmul_e_ne_zero (a b : Fin 4) : e s hs a ⊗ₜ[k] e s hs b ≠ 0 := by
  rw [← basis_apply, ← basis_apply, ← Module.Basis.tensorProduct_apply]
  exact Module.Basis.ne_zero _ _

/-- The braiding commutes with the action of `E_i` through `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem braid_comp_E (i : Fin 2) :
    braid s hs ∘ₗ
        (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i))
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (Finsupp.single i 1))) +
          TensorProduct.map LinearMap.id
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i))) =
      (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i))
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (Finsupp.single i 1))) +
          TensorProduct.map LinearMap.id
            (Algebra.lsmul k k (V s hs)
              (Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i))) ∘ₗ braid s hs := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul s hs fun a b => ?_
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      Algebra.lsmul_coe, LinearMap.id_apply, braid_tmul, E_smul_e, K_single_smul_e_eq,
      map_add, map_smul, map_zero, TensorProduct.tmul_smul,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, zero_add,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, one_smul] <;>
    (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- The braiding commutes with the action of `F_i` through `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem braid_comp_F (i : Fin 2) :
    braid s hs ∘ₗ
        (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i)) LinearMap.id +
          TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (-Finsupp.single i 1)))
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i))) =
      (TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i)) LinearMap.id +
          TensorProduct.map
            (Algebra.lsmul k k (V s hs)
              (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (-Finsupp.single i 1)))
            (Algebra.lsmul k k (V s hs)
              (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i))) ∘ₗ braid s hs := by
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  refine ext_tmul s hs fun a b => ?_
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      Algebra.lsmul_coe, LinearMap.id_apply, braid_tmul, F_smul_e, K_neg_single_smul_e_eq,
      map_add, map_smul, map_zero, smul_tmul_left,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, smul_zero, add_zero, zero_add,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, one_smul] <;>
    (match_scalars <;> first | ring1 | (field_simp <;> ring1))

/-- The eigenvalues of `K_μ` on `e₀`, `e₁`, `e₂`, `e₃` are `A`, `A⁻¹ B`, `A B⁻¹`, `A⁻¹`, for
`A = q ^ μ₀` and `B = q ^ (2 μ₁)`. -/
theorem exists_K_smul_e_eq (μ : Fin 2 →₀ ℤ) :
    ∃ A B : k, A ≠ 0 ∧ B ≠ 0 ∧ ∀ j : Fin 4,
      Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) μ • e s hs j =
        (![A, A⁻¹ * B, A * B⁻¹, A⁻¹] j) • e s hs j := by
  have d0 : typeB2.d 0 = 1 := rfl
  have d1 : typeB2.d 1 = 2 := rfl
  have hw : ∀ j, typeB2.weight (wt j) μ = μ 0 * wt j 0 + 2 * μ 1 * wt j 1 := by
    intro j
    rw [CartanDatum.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two,
      d0, d1]
    push_cast
    ring
  refine ⟨(((s ^ typeB2.index) ^ μ 0 : kˣ) : k), (((s ^ typeB2.index) ^ (2 * μ 1) : kˣ) : k),
    Units.ne_zero _, Units.ne_zero _, fun j => ?_⟩
  rw [K_smul_e, hw]
  congr 1
  fin_cases j <;> simp [wt, zpow_add, zpow_neg]

/-- The braiding commutes with the action of `K_μ` through `Δ K_μ = K_μ ⊗ K_μ`. -/
theorem braid_comp_K (μ : Fin 2 →₀ ℤ) :
    braid s hs ∘ₗ
        TensorProduct.map
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) μ))
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) μ)) =
      TensorProduct.map
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) μ))
          (Algebra.lsmul k k (V s hs)
            (Uq.K k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) μ)) ∘ₗ braid s hs := by
  obtain ⟨A, B, hA, hB, hK⟩ := exists_K_smul_e_eq s hs μ
  refine ext_tmul s hs fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Algebra.lsmul_coe, braid_tmul,
      hK, map_add, map_smul, smul_tmul_left, TensorProduct.tmul_smul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    (match_scalars <;> first | ring1 | field_simp)

/-- The spin module is generated by `e₀` as a module over the quantum group:
`e₁ = F₀ e₀`, `e₂ = F₁ e₁`, `e₃ = F₀ e₂`. -/
theorem span_e_zero :
    Submodule.span (Uq k (s ^ typeB2.index) (RootDatum.rootLattice typeB2)) {e s hs 0} = ⊤ := by
  have h0 : e s hs 0 ∈ Submodule.span
      (Uq k (s ^ typeB2.index) (RootDatum.rootLattice typeB2)) {e s hs 0} :=
    Submodule.subset_span rfl
  have h1 : e s hs 1 ∈ Submodule.span
      (Uq k (s ^ typeB2.index) (RootDatum.rootLattice typeB2)) {e s hs 0} := by
    have h := Submodule.smul_mem _
      (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) 0) h0
    rwa [F_smul_e] at h
  have h2 : e s hs 2 ∈ Submodule.span
      (Uq k (s ^ typeB2.index) (RootDatum.rootLattice typeB2)) {e s hs 0} := by
    have h := Submodule.smul_mem _
      (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) 1) h1
    rwa [F_smul_e] at h
  have h3 : e s hs 3 ∈ Submodule.span
      (Uq k (s ^ typeB2.index) (RootDatum.rootLattice typeB2)) {e s hs 0} := by
    have h := Submodule.smul_mem _
      (Uq.F k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) 0) h2
    rwa [F_smul_e] at h
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Submodule.span k (Set.range (e s hs)) := by
    rw [span_range_e]
    exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j, rfl⟩
    fin_cases j
    exacts [h0, h1, h2, h3]
  · exact Submodule.zero_mem _
  · exact fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy
  · exact fun a _ _ hx => Submodule.smul_of_tower_mem _ a hx

/-- A vector of weight `x` of the spin module is zero or a multiple of a basis vector `e_j` whose
weight is `x`. -/
theorem eq_zero_or_exists_eq_smul_e {x : Fin 2 → ℤ} {v : V s hs}
    (hv : v ∈ weightSpace (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (V s hs)
      (typeB2.weight x)) :
    v = 0 ∨ ∃ j, x = wt j ∧ ∃ a : k, v = a • e s hs j := by
  by_cases h : ∃ j, typeB2.weight x = typeB2.weight (wt j)
  · obtain ⟨j, hj⟩ := h
    obtain rfl : x = wt j := typeB2.weight_injective hj
    rw [weightSpace_eq_span_singleton_of_span_range (param_pow_ne_one s hs)
      (weight_wt_injective) (e_mem_weightSpace (s := s) (hs := hs)) (span_range_e s hs) j,
      Submodule.mem_span_singleton] at hv
    obtain ⟨a, rfl⟩ := hv
    exact Or.inr ⟨j, rfl, a, rfl⟩
  · simp only [not_exists] at h
    have h0 := weightSpace_eq_bot_of_span_range (param_pow_ne_one s hs)
      (e_mem_weightSpace (s := s) (hs := hs)) (span_range_e s hs) h
    rw [h0, Submodule.mem_bot] at hv
    exact Or.inl hv

/-- The scaled form of type `B₂`, with the first simple root short:
`2 x₀ y₀ + 2 x₀ y₁ + 2 x₁ y₀ + 4 x₁ y₁`, twice the form for which the short roots have square
length `2`. -/
theorem scaledWeightForm_typeB2 (x y : Fin 2 → ℤ) :
    typeB2.scaledWeightForm x y =
      2 * x 0 * y 0 + 2 * x 0 * y 1 + 2 * x 1 * y 0 + 4 * x 1 * y 1 := by
  have hc : typeB2.cartan = !![2, -2; -1, 2] := by decide
  have hd : typeB2.d = ![1, 2] := rfl
  simp [CartanDatum.scaledWeightForm, hc, hd, Matrix.adjugate_fin_two, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two]
  ring

/-- The braiding sends `v ⊗ w` to `s ^ (D (x, y)) • w ⊗ v` when `v` is a vector of weight `x`
killed by `E₀` and `E₁` and `w` is a vector of weight `y`. -/
theorem braid_highest (x y : Fin 2 → ℤ) (v w : V s hs)
    (hv : v ∈ weightSpace (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (V s hs)
      (typeB2.weight x))
    (hE : ∀ i, Uq.E k (s ^ typeB2.index) (RootDatum.rootLattice typeB2) i • v = 0)
    (hw : w ∈ weightSpace (s ^ typeB2.index) (RootDatum.rootLattice typeB2) (V s hs)
      (typeB2.weight y)) :
    braid s hs (v ⊗ₜ[k] w) = ((s ^ typeB2.scaledWeightForm x y : kˣ) : k) • w ⊗ₜ[k] v := by
  rcases eq_zero_or_exists_eq_smul_e s hs hv with rfl | ⟨j, rfl, a, rfl⟩
  · rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  rcases eq_zero_or_exists_eq_smul_e s hs hw with rfl | ⟨l, rfl, b, rfl⟩
  · rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  by_cases ha : a = 0
  · rw [ha, zero_smul, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  have hj : j = 0 := by
    have h0 : ![![0, e s hs 0, 0, e s hs 2], ![0, 0, e s hs 1, 0]] 0 j = 0 := by
      have h := hE 0
      rw [smul_algebra_smul_comm, E_smul_e, smul_eq_zero] at h
      exact h.resolve_left ha
    have h1 : ![![0, e s hs 0, 0, e s hs 2], ![0, 0, e s hs 1, 0]] 1 j = 0 := by
      have h := hE 1
      rw [smul_algebra_smul_comm, E_smul_e, smul_eq_zero] at h
      exact h.resolve_left ha
    fin_cases j
    · rfl
    · exact absurd h0 (e_ne_zero s hs 0)
    · exact absurd h1 (e_ne_zero s hs 1)
    · exact absurd h0 (e_ne_zero s hs 2)
  subst hj
  have hs0 : (s : k) ≠ 0 := s.ne_zero
  rw [TensorProduct.tmul_smul, smul_tmul_left, TensorProduct.tmul_smul, smul_tmul_left, map_smul,
    map_smul, braid_tmul, scaledWeightForm_typeB2]
  fin_cases l <;>
    simp only [wt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    norm_num <;> match_scalars <;> field_simp

end B2Braiding

end QuantumGroup
