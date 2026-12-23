import Canon.LinearAlgebra.CliffordAlgebra.SpinRepresentationData
import Canon.Topology.FiberBundle.Associated
import Canon.LinearAlgebra.CliffordAlgebra.SpinRepresentation.Sanity
import Canon.Lemmas.LinearAlgebra.CliffordAlgebra.ComplexModules
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2

open CliffordAlgebra
open scoped TensorProduct Matrix

noncomputable section

local notation "ℂCl(" V ")" => ℂ ⊗[ℝ] CliffordAlgebra (InnerProductSpace.negNormSq V)
local notation "α(" V ")" =>
  (Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) involute : ℂCl(V) →ₐ[ℂ] ℂCl(V))

universe u v

namespace InnerProductSpace.SpinRepresentation

open InnerProductSpace

section General

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- P. The representation of a record is a spin representation in the predicate's sense, the
witness being the stored `clifford`. -/
theorem isSpinRepresentation (ρ : SpinRepresentation.{u, v} V) : IsSpinRepresentation V ρ.rep :=
  ⟨ρ.clifford, ρ.nontrivial, ρ.irreducible, ρ.rep_eq⟩

/-- The spin representation is the action of `Spin^c(V)` through the Clifford algebra. -/
theorem rep_apply (ρ : SpinRepresentation.{u, v} V) (g : spinc V) (ψ : ρ.Δ) :
    ρ.rep g ψ = g • ψ := by
  rw [ρ.rep_eq]
  rfl

/-- The scalar `-1` lies in `Spin^c(V)` and acts on spinors as `-1`: the representation is not
trivial and does not factor through `SO(V)`. -/
theorem exists_rep_eq_neg (ρ : SpinRepresentation.{u, v} V) :
    ∃ g : spinc V, ∀ ψ : ρ.Δ, ρ.rep g ψ = -ψ := by
  have hm : (-1 : (ℂCl(V))ˣ) ∈ spinc V :=
    ⟨Subgroup.subset_closure (Or.inl ⟨-1, by simp, by
        rw [Units.val_neg, Units.val_one, TensorProduct.neg_tmul]; rfl⟩),
      Units.ext (by simp)⟩
  exact ⟨⟨-1, hm⟩, fun ψ => by rw [ρ.rep_eq]; simp⟩

/-- An element of `Spin^c(V)` which is a scalar `z` of the complex Clifford algebra acts on spinors
by multiplication with `z`, to the first power. -/
theorem rep_scalar (ρ : SpinRepresentation.{u, v} V) (g : spinc V) (z : ℂ)
    (hg : ((g : (ℂCl(V))ˣ) : ℂCl(V)) = algebraMap ℂ (ℂCl(V)) z) (ψ : ρ.Δ) :
    ρ.rep g ψ = z • ψ := by
  rw [ρ.rep_eq, hg, AlgHom.commutes, Module.algebraMap_end_apply]

/-- C1. A record with carrier in `Type v` exists iff a spin representation on some `W : Type v`
exists. -/
theorem nonempty_iff : Nonempty (SpinRepresentation.{u, v} V) ↔
    ∃ (W : Type v) (_ : AddCommGroup W) (_ : Module ℂ W) (ρ : Representation ℂ (spinc V) W),
      IsSpinRepresentation V ρ := by
  constructor
  · rintro ⟨ρ⟩
    exact ⟨ρ.Δ, inferInstance, inferInstance, _, ρ.isSpinRepresentation⟩
  · rintro ⟨W, _, _, ρ, f, hW, hirr, -⟩
    exact ⟨{ Δ := W, clifford := f, nontrivial := hW, irreducible := hirr }⟩

/-- C2 (a pin of the body). `g ∈ Spin^c(V)` acts by the stored Clifford action. -/
theorem smul_def (ρ : SpinRepresentation.{u, v} V) (g : spinc V) (ψ : ρ.Δ) :
    g • ψ = ρ.clifford ((g : (ℂCl(V))ˣ) : ℂCl(V)) ψ :=
  rfl

/-- C3. The carrier of a record is non-zero. -/
theorem nontrivial_Δ (ρ : SpinRepresentation.{u, v} V) : Nontrivial ρ.Δ :=
  ρ.nontrivial

/-- A subspace of the carrier which the Clifford algebra maps into itself is zero or everything:
a sum of two modules is no spin representation. -/
theorem eq_bot_or_eq_top (ρ : SpinRepresentation.{u, v} V) (U : Submodule ℂ ρ.Δ)
    (hU : ∀ (a : ℂCl(V)) (w : ρ.Δ), w ∈ U → ρ.clifford a w ∈ U) : U = ⊥ ∨ U = ⊤ :=
  ρ.irreducible U hU

/-- N1. -/
theorem not_subsingleton (ρ : SpinRepresentation.{u, v} V) : ¬ Subsingleton ρ.Δ :=
  fun h => not_nontrivial_iff_subsingleton.mpr h ρ.nontrivial

/-- C5 (a). The action of `Spin^c(V)` is additive. -/
theorem smul_add_Δ (ρ : SpinRepresentation.{u, v} V) (g : spinc V) (ψ φ : ρ.Δ) :
    g • (ψ + φ) = g • ψ + g • φ :=
  _root_.smul_add g ψ φ

/-- C5 (b). The action of `Spin^c(V)` is `ℂ`-homogeneous. -/
theorem smul_complex_comm (ρ : SpinRepresentation.{u, v} V) (g : spinc V) (c : ℂ) (ψ : ρ.Δ) :
    g • (c • ψ) = c • (g • ψ) :=
  smul_comm g c ψ

/-- C6 (a). The `ℂ`-linearity instance is found. -/
theorem smulCommClass (ρ : SpinRepresentation.{u, v} V) : SMulCommClass (spinc V) ℂ ρ.Δ :=
  inferInstance

/-- C6 (b). The `DistribMulAction` instance is found. -/
example (ρ : SpinRepresentation.{u, v} V) : DistribMulAction (spinc V) ρ.Δ := inferInstance

/-- The spinors of a space of dimension `n` have dimension `2 ^ ⌊n / 2⌋`. -/
theorem finrank_Δ (ρ : SpinRepresentation.{u, v} V) :
    Module.finrank ℂ ρ.Δ = 2 ^ (Module.finrank ℝ V / 2) :=
  have := ρ.nontrivial
  ComplexClifford.finrank_eq ρ.irreducible

/-- In even dimension there is only one module up to isomorphism, so only one spin
representation. -/
theorem exists_linearEquiv_of_even (hn : Even (Module.finrank ℝ V))
    (ρ ρ' : SpinRepresentation.{u, v} V) :
    ∃ φ : ρ.Δ ≃ₗ[ℂ] ρ'.Δ, (∀ a ψ, φ (ρ.clifford a ψ) = ρ'.clifford a (φ ψ)) ∧
      ∀ g ψ, φ (ρ.rep g ψ) = ρ'.rep g (φ ψ) := by
  have := ρ.nontrivial
  have := ρ'.nontrivial
  obtain ⟨φ, h⟩ := ComplexClifford.exists_linearEquiv_of_even hn ρ.irreducible ρ'.irreducible
  exact ⟨φ, h, fun g ψ => by rw [ρ.rep_eq, ρ'.rep_eq, h]⟩

/-- In odd dimension the complex volume element `i ^ ⌊(n + 1) / 2⌋ e₁ ⋯ eₙ` acts as `1` or
as `-1`. -/
theorem clifford_volumeElement_of_odd {n : ℕ} (hn : Odd n) (b : OrthonormalBasis (Fin n) ℝ V)
    (ρ : SpinRepresentation.{u, v} V) :
    ρ.clifford (ComplexClifford.volumeElement b) = 1 ∨
      ρ.clifford (ComplexClifford.volumeElement b) = -1 :=
  (ComplexClifford.eq_one_or_eq_neg_one (ComplexClifford.volumeElement_mul_self b)
    (ComplexClifford.volumeElement_comm b hn) ρ.irreducible).imp LinearMap.ext LinearMap.ext

/-- In every dimension the complex volume element acts as an involution, whose eigenspaces
split the spinors. -/
theorem isCompl_eigenspace {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)
    (ρ : SpinRepresentation.{u, v} V) :
    IsCompl (Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) 1)
      (Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) (-1)) :=
  ComplexClifford.isCompl_eigenspace b

/-- In even positive dimension these eigenspaces are the half-spin representations: they have half
the dimension of the spinors, `Spin^c(V)` keeps them, and it keeps no smaller subspace. -/
theorem halfSpin {n : ℕ} (hn : Even n) (h0 : 0 < n) (b : OrthonormalBasis (Fin n) ℝ V)
    (ρ : SpinRepresentation.{u, v} V) {μ : ℂ} (hμ : μ = 1 ∨ μ = -1) :
    Module.finrank ℂ (Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) μ) =
        2 ^ (n / 2 - 1) ∧
      (∀ g, ∀ ψ ∈ Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) μ,
        ρ.rep g ψ ∈ Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) μ) ∧
      ∀ U ≤ Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) μ,
        (∀ g, ∀ ψ ∈ U, ρ.rep g ψ ∈ U) →
          U = ⊥ ∨ U = Module.End.eigenspace (ρ.clifford (ComplexClifford.volumeElement b)) μ := by
  have := ρ.nontrivial
  refine ⟨ComplexClifford.finrank_eigenspace b hn h0 ρ.irreducible hμ, fun g ψ hψ => ?_,
    fun U hU hg => ComplexClifford.eq_bot_or_eq_eigenspace b hn h0 ρ.irreducible hμ hU
      fun g ψ hψ => ?_⟩
  · rw [ρ.rep_eq]
    exact ComplexClifford.spinc_mem_eigenspace b hn g hψ
  · rw [← ρ.rep_eq]
    exact hg g ψ hψ

end General

section Associated

/-- 
`MulAction` being reached through `DistribMulAction`; `[p·g, g⁻¹ψ] = [p, ψ]`. -/
theorem associated_mk_smul {B : Type} [TopologicalSpace B] {n : ℕ}
    (P : PrincipalBundle.{0} (spinc (EuclideanSpace ℝ (Fin n))) B)
    (ρ : SpinRepresentation.{0, 0} (EuclideanSpace ℝ (Fin n))) (p : P.E)
    (g : spinc (EuclideanSpace ℝ (Fin n))) (ψ : ρ.Δ) :
    (PrincipalBundle.Associated.mk P (MulOpposite.op g • p, g⁻¹ • ψ) : P.Associated ρ.Δ) =
      PrincipalBundle.Associated.mk P (p, ψ) :=
  (Quot.sound ⟨g, rfl⟩).symm

/-- C4 (b). The projection of `P ×_{Spin^c} Δ` sends `[p, ψ]` to the base point of `p`. -/
theorem associated_proj_mk {B : Type} [TopologicalSpace B] {n : ℕ}
    (P : PrincipalBundle.{0} (spinc (EuclideanSpace ℝ (Fin n))) B)
    (ρ : SpinRepresentation.{0, 0} (EuclideanSpace ℝ (Fin n))) (p : P.E) (ψ : ρ.Δ) :
    (PrincipalBundle.Associated.mk P (p, ψ) : P.Associated ρ.Δ).proj = P.proj p :=
  rfl

end Associated

namespace Pauli

/-- `ℝ³` with the Euclidean metric. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem negNormSq_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (v : W) :
    negNormSq W v = -‖v‖ ^ 2 := by
  simp only [negNormSq, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq]

theorem negNormSq_euclidean {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    negNormSq (EuclideanSpace ℝ (Fin n)) v = -∑ i, v i * v i := by
  rw [negNormSq_apply, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [sq]

/-- The `i`-th coordinate, as a linear form. -/
def coordₗ {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : StrongDual ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap

theorem coordₗ_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) : coordₗ i v = v i := by
  simp [coordₗ]

theorem sq_smul_three {A : Type*} [Ring A] [Algebra ℝ A] (a b c : A) (ha : a * a = -1)
    (hb : b * b = -1) (hc : c * c = -1) (hba : b * a = -(a * b)) (hca : c * a = -(a * c))
    (hcb : c * b = -(b * c)) (x y z : ℝ) :
    (x • a + y • b + z • c) * (x • a + y • b + z • c) =
      algebraMap ℝ A (-(x * x + y * y + z * z)) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, ha, hb, hc, hba, hca, hcb,
    Algebra.algebraMap_eq_smul_one]
  module

/-- The Pauli matrix `σ₁ = [[0, 1], [1, 0]]`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- The Pauli matrix `σ₂ = [[0, −i], [i, 0]]`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- The Pauli matrix `σ₃ = [[1, 0], [0, −1]]`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
/-- `−iσ₁`. -/
def P1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; -Complex.I, 0]
/-- `−iσ₂`. -/
def P2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
/-- `−iσ₃`. -/
def P3 : Matrix (Fin 2) (Fin 2) ℂ := !![-Complex.I, 0; 0, Complex.I]

theorem P1_eq : P1 = -Complex.I • sigma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, sigma1]
theorem P2_eq : P2 = -Complex.I • sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P2, sigma2]
theorem P3_eq : P3 = -Complex.I • sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P3, sigma3]
theorem P1_mul_P1 : P1 * P1 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two]
theorem P2_mul_P2 : P2 * P2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P2, Matrix.mul_apply, Fin.sum_univ_two]
theorem P3_mul_P3 : P3 * P3 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P3, Matrix.mul_apply, Fin.sum_univ_two]
theorem P1_mul_P2 : P1 * P2 = P3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, P2, P3, Matrix.mul_apply, Fin.sum_univ_two]
theorem P2_mul_P1 : P2 * P1 = -(P1 * P2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, P2, Matrix.mul_apply, Fin.sum_univ_two]
theorem P3_mul_P1 : P3 * P1 = -(P1 * P3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, P3, Matrix.mul_apply, Fin.sum_univ_two]
theorem P3_mul_P2 : P3 * P2 = -(P2 * P3) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P2, P3, Matrix.mul_apply, Fin.sum_univ_two]

theorem smul_P1_mulVec (w : Fin 2 → ℂ) : Complex.I • (P1 *ᵥ w) = ![w 1, w 0] := by
  funext i; fin_cases i <;> simp [P1, dotProduct, Fin.sum_univ_two, ← mul_assoc]
theorem smul_P3_mulVec (w : Fin 2 → ℂ) : Complex.I • (P3 *ᵥ w) = ![w 0, -w 1] := by
  funext i; fin_cases i <;> simp [P3, dotProduct, Fin.sum_univ_two, ← mul_assoc]

/-- A `ℂ`-subspace of `ℂ²` stable under `σ₁` and `σ₃` is `0` or `ℂ²`. -/
theorem pauli_irreducible (U : Submodule ℂ (Fin 2 → ℂ))
    (h1 : ∀ w ∈ U, ![w 1, w 0] ∈ U) (h3 : ∀ w ∈ U, ![w 0, -w 1] ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff U).1 hU
  have hs : ∀ v : Fin 2 → ℂ, v + ![v 0, -v 1] = (2 * v 0) • ![1, 0] := fun v => by
    funext i; fin_cases i <;> simp; ring
  have hd : ∀ v : Fin 2 → ℂ, v - ![v 0, -v 1] = (2 * v 1) • ![0, 1] := fun v => by
    funext i; fin_cases i <;> simp; ring
  have hscale : ∀ (c : ℂ) (x : Fin 2 → ℂ), c ≠ 0 → c • x ∈ U → x ∈ U := fun c x hc hx => by
    have := U.smul_mem c⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have he : ![(1 : ℂ), 0] ∈ U ∧ ![(0 : ℂ), 1] ∈ U := by
    by_cases h0 : w 0 = 0
    · have hw1 : w 1 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i <;> simp [h0, h])
      have hb : ![(0 : ℂ), 1] ∈ U :=
        hscale _ _ (mul_ne_zero two_ne_zero hw1) (hd w ▸ U.sub_mem hw (h3 w hw))
      exact ⟨by simpa using h1 _ hb, hb⟩
    · have ha : ![(1 : ℂ), 0] ∈ U :=
        hscale _ _ (mul_ne_zero two_ne_zero h0) (hs w ▸ U.add_mem hw (h3 w hw))
      exact ⟨ha, by simpa using h1 _ ha⟩
  refine Submodule.eq_top_iff'.2 fun x => ?_
  have hx : x = x 0 • ![(1 : ℂ), 0] + x 1 • ![(0 : ℂ), 1] := by
    funext i; fin_cases i <;> simp
  rw [hx]
  exact U.add_mem (U.smul_mem _ he.1) (U.smul_mem _ he.2)

/-- `v ↦ v₁(−iσ₁) + v₂(−iσ₂) + v₃(−iσ₃)` on `ℝ³`. -/
def L3 : E3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (coordₗ 0).smulRight P1 + (coordₗ 1).smulRight P2 + (coordₗ 2).smulRight P3

theorem L3_apply (v : E3) : L3 v = v 0 • P1 + v 1 • P2 + v 2 • P3 := by
  simp [L3, coordₗ_apply]

theorem L3_sq (v : E3) : L3 v * L3 v = algebraMap ℝ _ (negNormSq E3 v) := by
  rw [L3_apply, negNormSq_euclidean, Fin.sum_univ_three]
  exact sq_smul_three _ _ _ P1_mul_P1 P2_mul_P2 P3_mul_P3 P2_mul_P1 P3_mul_P1 P3_mul_P2 _ _ _

theorem L3_e0 : L3 (EuclideanSpace.single 0 1) = P1 := by simp [L3_apply]
theorem L3_e1 : L3 (EuclideanSpace.single 1 1) = P2 := by simp [L3_apply]
theorem L3_e2 : L3 (EuclideanSpace.single 2 1) = P3 := by simp [L3_apply]

/-- `v ↦ v₁(iσ₁) + v₂(iσ₂) + v₃(iσ₃)`, the other sign. -/
def L3plus : E3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := -L3

theorem L3plus_sq (v : E3) : L3plus v * L3plus v = algebraMap ℝ _ (negNormSq E3 v) := by
  rw [L3plus, LinearMap.neg_apply, neg_mul_neg, L3_sq]

/-- `Cl(ℝ³) → M₂(ℂ)`, `e_j ↦ −iσ_j`. -/
def cl3 : CliffordAlgebra (negNormSq E3) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift _ ⟨L3, L3_sq⟩

/-- `Cl(ℝ³) → M₂(ℂ)`, `e_j ↦ +iσ_j`. -/
def cl3plus : CliffordAlgebra (negNormSq E3) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift _ ⟨L3plus, L3plus_sq⟩

/-- The `ℂ`-linear extension of `cl3`. -/
def F3 : ℂCl(E3) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) cl3 fun z b =>
    show Commute (Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ) z) (cl3 b) from
      Algebra.commutes z (cl3 b)

/-- The `ℂ`-linear extension of `cl3plus`. -/
def F3plus : ℂCl(E3) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) cl3plus fun z b =>
    show Commute (Algebra.ofId ℂ (Matrix (Fin 2) (Fin 2) ℂ) z) (cl3plus b) from
      Algebra.commutes z (cl3plus b)

/-- The Clifford action `e_j ↦ −iσ_j` on `ℂ²`. -/
def cliffordMinus : ℂCl(E3) →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp F3

/-- The Clifford action `e_j ↦ +iσ_j` on `ℂ²`. -/
def cliffordPlus : ℂCl(E3) →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp F3plus

/-- `e_j = 1 ⊗ [εⱼ]` in `Cl^c(ℝ³)`. -/
def e (j : Fin 3) : ℂCl(E3) := 1 ⊗ₜ ι (negNormSq E3) (EuclideanSpace.single j 1)

/-- The complex volume element `ω^c = −e₁e₂e₃` (pdf p. 13). -/
def omegaC : ℂCl(E3) := -(e 0 * e 1 * e 2)

theorem F3_e (j : Fin 3) : F3 (e j) = L3 (EuclideanSpace.single j 1) := by
  rw [e, F3, Algebra.TensorProduct.lift_tmul, map_one, one_mul, cl3, lift_ι_apply]

theorem F3plus_e (j : Fin 3) : F3plus (e j) = -L3 (EuclideanSpace.single j 1) := by
  rw [e, F3plus, Algebra.TensorProduct.lift_tmul, map_one, one_mul, cl3plus, lift_ι_apply,
    L3plus, LinearMap.neg_apply]

theorem cliffordMinus_apply (a : ℂCl(E3)) (w : Fin 2 → ℂ) : cliffordMinus a w = F3 a *ᵥ w := rfl

theorem cliffordPlus_apply (a : ℂCl(E3)) (w : Fin 2 → ℂ) : cliffordPlus a w = F3plus a *ᵥ w :=
  rfl

theorem cliffordMinus_irreducible (U : Submodule ℂ (Fin 2 → ℂ))
    (hU : ∀ a w, w ∈ U → cliffordMinus a w ∈ U) : U = ⊥ ∨ U = ⊤ :=
  pauli_irreducible U
    (fun w hw => by
      have h := U.smul_mem Complex.I (hU (e 0) w hw)
      rwa [cliffordMinus_apply, F3_e, L3_e0, smul_P1_mulVec] at h)
    (fun w hw => by
      have h := U.smul_mem Complex.I (hU (e 2) w hw)
      rwa [cliffordMinus_apply, F3_e, L3_e2, smul_P3_mulVec] at h)

theorem cliffordPlus_irreducible (U : Submodule ℂ (Fin 2 → ℂ))
    (hU : ∀ a w, w ∈ U → cliffordPlus a w ∈ U) : U = ⊥ ∨ U = ⊤ :=
  pauli_irreducible U
    (fun w hw => by
      have h := U.smul_mem (-Complex.I) (hU (e 0) w hw)
      rwa [cliffordPlus_apply, F3plus_e, L3_e0, Matrix.neg_mulVec, smul_neg, neg_smul, neg_neg,
        smul_P1_mulVec] at h)
    (fun w hw => by
      have h := U.smul_mem (-Complex.I) (hU (e 2) w hw)
      rwa [cliffordPlus_apply, F3plus_e, L3_e2, Matrix.neg_mulVec, smul_neg, neg_smul, neg_neg,
        smul_P3_mulVec] at h)

/-- The module `Δ = ℂ²` of pdf p. 13 with `e_j ↦ −iσ_j`, the print's fixed choice. -/
def minus : SpinRepresentation.{0, 0} E3 where
  Δ := Fin 2 → ℂ
  clifford := cliffordMinus
  nontrivial := inferInstance
  irreducible := cliffordMinus_irreducible

/-- The module `Δ = ℂ²` with `e_j ↦ +iσ_j`, the other irreducible `Cl^c(ℝ³)`-module. -/
def plus : SpinRepresentation.{0, 0} E3 where
  Δ := Fin 2 → ℂ
  clifford := cliffordPlus
  nontrivial := inferInstance
  irreducible := cliffordPlus_irreducible

/-- `cl3plus` is `cl3` after the grading involution. -/
theorem cl3plus_eq : cl3plus = cl3.comp involute := by
  refine CliffordAlgebra.hom_ext (LinearMap.ext fun v => ?_)
  show cl3plus (ι _ v) = cl3 (involute (ι _ v))
  rw [involute_ι, map_neg, cl3plus, cl3, lift_ι_apply, lift_ι_apply, L3plus, LinearMap.neg_apply]

/-- `F3plus` is `F3` after the grading involution `α = id ⊗ involute`. -/
theorem F3plus_eq : F3plus = F3.comp α(E3) := by
  refine Algebra.TensorProduct.ext' fun z b => ?_
  rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, F3plus, F3,
    Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, cl3plus_eq,
    AlgHom.comp_apply]

theorem cliffordPlus_eq : cliffordPlus = cliffordMinus.comp α(E3) := by
  rw [cliffordPlus, F3plus_eq]
  rfl

/-- Elements of `Spin^c(ℝ³)` are fixed by the grading involution. -/
theorem alpha_spinc (g : spinc E3) :
    α(E3) ((g : (ℂCl(E3))ˣ) : ℂCl(E3)) = ((g : (ℂCl(E3))ˣ) : ℂCl(E3)) := by
  have hfix : Units.map (α(E3) : ℂCl(E3) →* ℂCl(E3)) (g : (ℂCl(E3))ˣ) = g := g.2.2
  have h := congrArg Units.val hfix
  rwa [Units.coe_map, MonoidHom.coe_coe] at h

end Pauli

open Pauli

/-- The sum of two copies of the irreducible module on `ℂ²` carries no spin representation. -/
theorem not_exists_equiv_minus_prod :
    ¬ ∃ (ρ : SpinRepresentation.{0, 0} E3) (φ : ρ.Δ ≃ₗ[ℂ] (Fin 2 → ℂ) × (Fin 2 → ℂ)),
      ∀ a w, φ (ρ.clifford a w) = (cliffordMinus a (φ w).1, cliffordMinus a (φ w).2) := by
  rintro ⟨ρ, φ, h⟩
  let U : Submodule ℂ ρ.Δ :=
    LinearMap.ker ((LinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)).comp φ.toLinearMap)
  have hU : ∀ a w, w ∈ U → ρ.clifford a w ∈ U := fun a w hw => by
    have hw' : (φ w).2 = 0 := hw
    show (φ (ρ.clifford a w)).2 = 0
    rw [h, hw', map_zero]
  rcases ρ.irreducible U hU with hU' | hU'
  · have hm : φ.symm (1, 0) ∈ U := by
      show (φ (φ.symm (1, 0))).2 = 0
      rw [φ.apply_symm_apply]
    rw [hU', Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hm
    exact one_ne_zero hm.1
  · have hm : φ.symm (0, 1) ∈ U := hU' ▸ Submodule.mem_top
    have hm' : (φ (φ.symm (0, 1))).2 = 0 := hm
    rw [φ.apply_symm_apply] at hm'
    exact one_ne_zero hm'

/-- The plane, an even dimension, has a spin representation, on `ℂ²`. -/
theorem nonempty_plane :
    Nonempty (SpinRepresentation.{0, 0} (EuclideanSpace ℝ (Fin 2))) :=
  nonempty_iff.2 ⟨Fin 2 → ℂ, inferInstance, inferInstance, _,
    SpinRepresentationSanity.isSpinRepresentation_f2⟩

/-- Every spin representation of the zero space is a line. -/
theorem finrank_eq_one_of_zero_space
    (ρ : SpinRepresentation.{0, 0} (EuclideanSpace ℝ (Fin 0))) :
    Module.finrank ℂ ρ.Δ = 1 := by
  have hsc : ∀ a, ∃ c : ℂ, a = algebraMap ℂ ℂCl(EuclideanSpace ℝ (Fin 0)) c := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero _).symm⟩
    | tmul z x =>
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, x = algebraMap ℝ _ r := by
        induction x using CliffordAlgebra.induction with
        | algebraMap r => exact ⟨r, rfl⟩
        | ι v => exact ⟨0, by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
        | mul x y hx hy =>
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          exact ⟨a * b, (map_mul _ _ _).symm⟩
        | add x y hx hy =>
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          exact ⟨a + b, (map_add _ _ _).symm⟩
      refine ⟨r • z, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one r, Algebra.TensorProduct.algebraMap_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rfl
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (map_add _ _ _).symm⟩
  have := ρ.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : ρ.Δ)
  rcases ρ.irreducible (Submodule.span ℂ {w}) fun a x hx => by
      obtain ⟨c, rfl⟩ := hsc a
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ hx with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) hw
  · rw [← finrank_top ℂ ρ.Δ, ← h, finrank_span_singleton hw]

/-- In an algebra, a product of three anticommuting square roots of `-1` squares to one and
commutes with the first of them. -/
theorem mul_three_sq {A : Type*} [Ring A] {a b c : A} (ha : a * a = -1) (hb : b * b = -1)
    (hc : c * c = -1) (hba : b * a = -(a * b)) (hca : c * a = -(a * c))
    (hcb : c * b = -(b * c)) : a * b * c * (a * b * c) = 1 :=
  calc a * b * c * (a * b * c) = a * b * (c * a) * b * c := by noncomm_ring
    _ = -(a * (b * a) * (c * b) * c) := by rw [hca]; noncomm_ring
    _ = -((a * a) * (b * b) * (c * c)) := by rw [hba, hcb]; noncomm_ring
    _ = 1 := by rw [ha, hb, hc]; simp

/-- The complex volume element squares to one. -/
theorem omegaC_mul_self : omegaC * omegaC = 1 := by
  have hsq : ∀ i, e i * e i = -1 := fun i => by
    rw [e, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar, negNormSq_apply,
      PiLp.norm_single, norm_one, one_pow, map_neg, map_one, TensorProduct.tmul_neg]
    rfl
  have hanti : ∀ i j, i ≠ j → e i * e j = -(e j * e i) := fun i j hij => by
    rw [e, e, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← TensorProduct.tmul_neg, ι_mul_ι_comm_of_isOrtho]
    simp [QuadraticMap.IsOrtho, negNormSq_euclidean, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all
  rw [omegaC]
  rw [neg_mul_neg (α := ℂCl(E3))]
  exact mul_three_sq (hsq 0) (hsq 1) (hsq 2) (hanti 1 0 (by decide)) (hanti 2 0 (by decide))
    (hanti 2 1 (by decide))

/-- Each `e j` acts on `minus` by a skew-Hermitian matrix for the standard inner product. -/
theorem minus_clifford_e_conjTranspose (j : Fin 3) :
    (LinearMap.toMatrix' (minus.clifford (e j)))ᴴ = -LinearMap.toMatrix' (minus.clifford (e j)) := by
  have hc : LinearMap.toMatrix' (minus.clifford (e j)) = F3 (e j) :=
    LinearMap.toMatrix'_toLin' (F3 (e j))
  rw [hc, F3_e]
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [L3_e0, L3_e1, L3_e2, P1, P2, P3, Matrix.conjTranspose_apply]

/-- E1 (a). `minus` sends `e_j` to `−iσ_j`. -/
theorem minus_clifford_e :
    minus.clifford (e 0) = Matrix.toLinAlgEquiv' (-Complex.I • sigma1) ∧
    minus.clifford (e 1) = Matrix.toLinAlgEquiv' (-Complex.I • sigma2) ∧
    minus.clifford (e 2) = Matrix.toLinAlgEquiv' (-Complex.I • sigma3) := by
  refine ⟨?_, ?_, ?_⟩ <;> show Matrix.toLinAlgEquiv' (F3 _) = _ <;> rw [F3_e]
  · rw [L3_e0, P1_eq]
  · rw [L3_e1, P2_eq]
  · rw [L3_e2, P3_eq]

/-- E1. On the print's module, `ω^c = −e₁e₂e₃` acts as the identity (pdf p. 13). Catches a definition that
takes the sign `+iσ_j` as the print's choice. -/
theorem minus_clifford_omegaC : minus.clifford omegaC = 1 := by
  show Matrix.toLinAlgEquiv' (F3 omegaC) = 1
  rw [omegaC, map_neg, map_mul, map_mul, F3_e, F3_e, F3_e, L3_e0, L3_e1, L3_e2, P1_mul_P2,
    P3_mul_P3, neg_neg, map_one]

/-- S1 (a). `plus` sends `e_j` to `+iσ_j`. -/
theorem plus_clifford_e :
    plus.clifford (e 0) = Matrix.toLinAlgEquiv' (Complex.I • sigma1) ∧
    plus.clifford (e 1) = Matrix.toLinAlgEquiv' (Complex.I • sigma2) ∧
    plus.clifford (e 2) = Matrix.toLinAlgEquiv' (Complex.I • sigma3) := by
  refine ⟨?_, ?_, ?_⟩ <;> show Matrix.toLinAlgEquiv' (F3plus _) = _ <;> rw [F3plus_e]
  · rw [L3_e0, P1_eq, neg_smul, neg_neg]
  · rw [L3_e1, P2_eq, neg_smul, neg_neg]
  · rw [L3_e2, P3_eq, neg_smul, neg_neg]

/-- S1. On `plus`, `ω^c` acts as `−1`. -/
theorem plus_clifford_omegaC : plus.clifford omegaC = -1 := by
  show Matrix.toLinAlgEquiv' (F3plus omegaC) = -1
  rw [omegaC, map_neg, map_mul, map_mul, F3plus_e, F3plus_e, F3plus_e, L3_e0, L3_e1, L3_e2,
    neg_mul_neg, P1_mul_P2, mul_neg, P3_mul_P3, neg_neg, map_neg, map_one]

/-- S2. The two records have different Clifford actions. -/
theorem minus_clifford_ne_plus_clifford : minus.clifford ≠ plus.clifford := by
  intro h
  have h1 : (1 : Module.End ℂ (Fin 2 → ℂ)) = -1 :=
    (minus_clifford_omegaC.symm.trans (congrArg (fun f => f omegaC) h)).trans plus_clifford_omegaC
  have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single 0 1)) 0
  norm_num at h2

/-- S3. The two records have the same restriction to `Spin^c(ℝ³)`: the module is not recovered
from the restricted representation (pdf p. 158). -/
theorem minus_smul_eq_plus_smul (g : spinc E3) (ψ : Fin 2 → ℂ) :
    (g • (show minus.Δ from ψ) : minus.Δ) = (g • (show plus.Δ from ψ) : plus.Δ) := by
  show cliffordMinus ((g : (ℂCl(E3))ˣ) : ℂCl(E3)) ψ = cliffordPlus ((g : (ℂCl(E3))ˣ) : ℂCl(E3)) ψ
  rw [cliffordPlus_eq, AlgHom.comp_apply, alpha_spinc]

end InnerProductSpace.SpinRepresentation
