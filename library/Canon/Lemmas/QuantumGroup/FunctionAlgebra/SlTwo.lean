/-
The matrix coefficients of the vector representation of quantum `𝔰𝔩₂` and their relations.
-/
import Canon.QuantumGroup.GenericCategory
import Canon.Lemmas.Hopf.MatrixCoefficient
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.Tilting.RankOneTrace

/-!
# The matrix coefficients of the vector representation of quantum `𝔰𝔩₂`

Let `q` be a unit of a field that is not a root of unity, and let `U` be the quantum group of the
root lattice datum of type `A₁`, with generators `E`, `F` and `K_μ`.  The vector representation
of `U` is the representation on the space of columns of length two in which

* `E e₀ = 0`, `E e₁ = e₀`, `F e₀ = e₁`, `F e₁ = 0`,
* `K_μ e₀ = q ^ μ e₀` and `K_μ e₁ = q ^ (-μ) e₁`.

It is of type 1 (`QuantumGroup.SlTwoVector.isTypeOne_vectorRep`).  Its matrix
coefficients `u i j`, the functionals `x ↦ (x e_j)_i` on `U`
(`QuantumGroup.SlTwoVector.entry`), satisfy in the convolution algebra the relations
of the quantum `2 × 2` matrices of determinant one: with `a = u 0 0`, `b = u 0 1`, `c = u 1 0`
and `d = u 1 1`,

* `b a = q a b`, `d c = q c d`, `c a = q a c`, `d b = q b d` and `b c = c b`,
* `a d - q⁻¹ b c = 1` and `d a - q c b = 1`.

The first, the second and the last two relations, together with `b c - q a d = -q`, say that the
vector `e₁ ⊗ e₀ - q e₀ ⊗ e₁` of the tensor square is invariant
(`QuantumGroup.SlTwoVector.tensorRep_vectorRep_singlet`); the others come from the
invariant functional `e₀* ⊗ e₁* - q⁻¹ e₁* ⊗ e₀*`
(`QuantumGroup.SlTwoVector.invariantForm_comp_tensorRep`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace SlTwoVector

section Field

variable {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The fundamental weight of type `A₁`, as an additive map on the root lattice: it sends
`μ` to its coordinate. -/
def vectorWeight : (Fin 1 →₀ ℤ) →+ ℤ := Finsupp.applyAddHom 0

include hq in
/-- The difference `q_i - q_i⁻¹` is not zero when `q` is not a root of unity. -/
theorem pow_sub_inv_ne_zero :
    ((q ^ (CartanDatum.typeA 1).d default : kˣ) : k) -
      (((q ^ (CartanDatum.typeA 1).d default)⁻¹ : kˣ) : k) ≠ 0 :=
  val_pow_sub_inv_ne_zero hq ((CartanDatum.typeA 1).d_pos default)

/-- The value of the fundamental weight at the simple root is `d`. -/
theorem vectorWeight_root :
    vectorWeight ((RootDatum.rootLattice (CartanDatum.typeA 1)).root default) =
      ((CartanDatum.typeA 1).d default : ℤ) * ((1 : ℕ) : ℤ) := by
  simp [vectorWeight, RootDatum.rootLattice, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The pairing of the root lattice datum of type `A₁` with the simple root. -/
theorem pairing_typeA_one (μ : Fin 1 →₀ ℤ) :
    (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 μ = 2 * μ 0 := by
  simp [RootDatum.rootLattice, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
    Finsupp.liftAddHom_apply, Finsupp.sum_fintype]
  ring

/-- The simple root of type `A₁` has coordinate `1`. -/
theorem root_typeA_one_apply (i : Fin 1) :
    (RootDatum.rootLattice (CartanDatum.typeA 1)).root i 0 = 1 := by
  fin_cases i
  simp [RootDatum.rootLattice]

/-- The vector representation of quantum `𝔰𝔩₂` in matrix form: the homomorphism of algebras from
the quantum group to the `2 × 2` matrices of the simple module of highest weight `1`. -/
noncomputable def matrixRep :
    Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  Sl2Weyl.rep q (RootDatum.rootLattice (CartanDatum.typeA 1)) vectorWeight 1
    (pow_sub_inv_ne_zero q hq) vectorWeight_root

/-- The matrix of `E` in the vector representation. -/
theorem matrixRep_E (i : Fin 1) : matrixRep q hq (Uq.E k q _ i) = !![0, 1; 0, 0] := by
  rw [matrixRep, Sl2Weyl.rep_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.E_apply, qInt_one]

/-- The matrix of `F` in the vector representation. -/
theorem matrixRep_F (i : Fin 1) : matrixRep q hq (Uq.F k q _ i) = !![0, 0; 1, 0] := by
  rw [matrixRep, Sl2Weyl.rep_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Sl2Weyl.F_apply, qInt_one]

/-- The matrix of `K_μ` in the vector representation. -/
theorem matrixRep_K (μ : Fin 1 →₀ ℤ) :
    matrixRep q hq (Uq.K k q _ μ) =
      !![((q ^ μ 0 : kˣ) : k), 0; 0, ((q ^ (-μ 0) : kˣ) : k)] := by
  rw [matrixRep, Sl2Weyl.rep_K]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Sl2Weyl.torus, vectorWeight, pairing_typeA_one]
  rw [show μ 0 - 2 * μ 0 = -μ 0 by ring, zpow_neg]

/-- A homomorphism of algebras from the quantum group to the `2 × 2` matrices that takes the
values of the vector representation at the generators is the vector representation. -/
theorem eq_matrixRep
    {ρ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[k] Matrix (Fin 2) (Fin 2) k}
    (hE : ∀ i, ρ (Uq.E k q _ i) = !![0, 1; 0, 0]) (hF : ∀ i, ρ (Uq.F k q _ i) = !![0, 0; 1, 0])
    (hK : ∀ μ, ρ (Uq.K k q _ μ) = !![((q ^ μ 0 : kˣ) : k), 0; 0, ((q ^ (-μ 0) : kˣ) : k)]) :
    ρ = matrixRep q hq :=
  Uq.hom_ext (fun i => (hE i).trans (matrixRep_E q hq i).symm)
    (fun i => (hF i).trans (matrixRep_F q hq i).symm)
    fun μ => (hK μ).trans (matrixRep_K q hq μ).symm

/-- The vector representation of quantum `𝔰𝔩₂`, on the columns of length two: the simple module
of highest weight `1`. -/
noncomputable def vectorRep :
    Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[k] Module.End k (Fin 2 → k) :=
  columnRep (matrixRep q hq)

/-- The action of `E` in the vector representation. -/
theorem vectorRep_E (i : Fin 1) (x : Fin 2 → k) :
    vectorRep q hq (Uq.E k q _ i) x = ![x 1, 0] := by
  rw [vectorRep, columnRep_apply, matrixRep_E]
  funext l
  fin_cases l <;> simp [Matrix.mulVec, dotProduct]

/-- The action of `F` in the vector representation. -/
theorem vectorRep_F (i : Fin 1) (x : Fin 2 → k) :
    vectorRep q hq (Uq.F k q _ i) x = ![0, x 0] := by
  rw [vectorRep, columnRep_apply, matrixRep_F]
  funext l
  fin_cases l <;> simp [Matrix.mulVec, dotProduct]

/-- The action of `K_μ` in the vector representation. -/
theorem vectorRep_K (μ : Fin 1 →₀ ℤ) (x : Fin 2 → k) :
    vectorRep q hq (Uq.K k q _ μ) x =
      ![((q ^ μ 0 : kˣ) : k) * x 0, ((q ^ (-μ 0) : kˣ) : k) * x 1] := by
  rw [vectorRep, columnRep_apply, matrixRep_K]
  funext l
  fin_cases l <;> simp [Matrix.mulVec, dotProduct]

/-- The vector representation is of type 1: it is spanned by the two coordinate vectors, of
weights `ϖ` and `-ϖ`. -/
theorem isTypeOne_vectorRep :
    IsTypeOne q (RootDatum.rootLattice (CartanDatum.typeA 1)) (RepModule (vectorRep q hq)) := by
  rw [IsTypeOne, eq_top_iff]
  rintro x -
  have hx : x = RepModule.of (vectorRep q hq) (x 0 • ![1, 0] + x 1 • ![0, 1]) := by
    funext l
    change x l = (x 0 • ![1, 0] + x 1 • ![0, 1] : Fin 2 → k) l
    fin_cases l <;> simp
  rw [hx, map_add, map_smul, map_smul]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨vectorWeight, fun i => ?_, fun μ => ?_⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨-vectorWeight, fun i => ?_, fun μ => ?_⟩))
  · rw [Subsingleton.elim i default, vectorWeight_root]
    exact dvd_mul_right _ _
  · rw [RepModule.smul_of, vectorRep_K, ← map_smul]
    congr 1
    funext l
    fin_cases l <;> simp [vectorWeight]
  · rw [Subsingleton.elim i default, AddMonoidHom.neg_apply, vectorWeight_root]
    exact (dvd_mul_right _ _).neg_right
  · rw [RepModule.smul_of, vectorRep_K, ← map_smul]
    congr 1
    funext l
    fin_cases l <;> simp [vectorWeight]


/-- The action of `E` on the first coordinate vector. -/
theorem vectorRep_E_zero (i : Fin 1) : vectorRep q hq (Uq.E k q _ i) ![1, 0] = 0 := by
  rw [vectorRep_E]
  funext l
  fin_cases l <;> simp

/-- The action of `E` on the second coordinate vector. -/
theorem vectorRep_E_one (i : Fin 1) : vectorRep q hq (Uq.E k q _ i) ![0, 1] = ![1, 0] := by
  rw [vectorRep_E]
  funext l
  fin_cases l <;> simp

/-- The action of `F` on the first coordinate vector. -/
theorem vectorRep_F_zero (i : Fin 1) : vectorRep q hq (Uq.F k q _ i) ![1, 0] = ![0, 1] := by
  rw [vectorRep_F]
  funext l
  fin_cases l <;> simp

/-- The action of `F` on the second coordinate vector. -/
theorem vectorRep_F_one (i : Fin 1) : vectorRep q hq (Uq.F k q _ i) ![0, 1] = 0 := by
  rw [vectorRep_F]
  funext l
  fin_cases l <;> simp

/-- The action of `K_μ` on the first coordinate vector. -/
theorem vectorRep_K_zero (μ : Fin 1 →₀ ℤ) :
    vectorRep q hq (Uq.K k q _ μ) ![1, 0] = ((q ^ μ 0 : kˣ) : k) • ![1, 0] := by
  rw [vectorRep_K]
  funext l
  fin_cases l <;> simp

/-- The action of `K_μ` on the second coordinate vector. -/
theorem vectorRep_K_one (μ : Fin 1 →₀ ℤ) :
    vectorRep q hq (Uq.K k q _ μ) ![0, 1] = ((q ^ (-μ 0) : kˣ) : k) • ![0, 1] := by
  rw [vectorRep_K]
  funext l
  fin_cases l <;> simp

/-- On a tensor product, `F_i` acts as `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorRep_F {Λ : Type*} [AddCommGroup Λ] {I : Type*} {C : CartanDatum I}
    {R : LatticeDatum C Λ} {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W) (i : I) :
    Hopf.tensorRep ρ σ (Uq.F k q R i) =
      TensorProduct.map (ρ (Uq.F k q R i)) LinearMap.id +
        TensorProduct.map (ρ (Uq.K k q R (-R.root i))) (σ (Uq.F k q R i)) := by
  rw [Hopf.tensorRep_apply, Uq.comul_apply, Uq.comul_F, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, map_one]
  rfl

/-- The invariant vector `e₁ ⊗ e₀ - q e₀ ⊗ e₁` of the tensor square of the vector
representation. -/
noncomputable def singlet : (Fin 2 → k) ⊗[k] (Fin 2 → k) :=
  ![0, 1] ⊗ₜ[k] ![1, 0] - (q : k) • (![1, 0] ⊗ₜ[k] ![0, 1])

/-- The quantum group acts on the invariant vector through the counit. -/
theorem tensorRep_vectorRep_singlet (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    Hopf.tensorRep (vectorRep q hq) (vectorRep q hq) x (singlet q) =
      Uq.counit k q _ x • singlet q := by
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      Module.End.one_apply, Algebra.algebraMap_self_apply]
  | E i =>
    rw [Hopf.tensorRep_of_comul_eq _ _ ((Uq.comul_apply _).trans (Uq.comul_E i)), Uq.counit_E,
      zero_smul, singlet, map_sub, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, vectorRep_E_zero, vectorRep_E_one, vectorRep_K_zero,
      root_typeA_one_apply, zpow_one, LinearMap.id_apply, LinearMap.id_apply,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.tmul_smul, add_zero,
      zero_add, sub_self]
  | F i =>
    rw [tensorRep_F, Uq.counit_F, zero_smul, singlet, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, vectorRep_F_zero, vectorRep_F_one,
      vectorRep_K_zero, vectorRep_K_one, Finsupp.neg_apply, root_typeA_one_apply, neg_neg,
      zpow_one, LinearMap.id_apply, LinearMap.id_apply, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, ← TensorProduct.smul_tmul', zero_add, add_zero, sub_self]
  | K μ =>
    rw [Hopf.tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K μ), Uq.counit_K, one_smul,
      singlet, map_sub, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      vectorRep_K_zero, vectorRep_K_one, TensorProduct.smul_tmul_smul,
      TensorProduct.smul_tmul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
      neg_add_cancel, add_neg_cancel, zpow_zero, Units.val_one, one_smul, one_smul]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
  | mul x y hx hy =>
    rw [map_mul, Module.End.mul_apply, hy, map_smul, hx, map_mul, mul_smul, smul_comm]


/-- The invariant linear functional `e₀* ⊗ e₁* - q⁻¹ e₁* ⊗ e₀*` on the tensor square of the
vector representation. -/
noncomputable def invariantForm : Module.Dual k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
      (LinearMap.proj 0 ⊗ₜ[k] LinearMap.proj 1) -
    (q : k)⁻¹ • TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
      (LinearMap.proj 1 ⊗ₜ[k] LinearMap.proj 0)

/-- The value of the invariant functional at a pure tensor. -/
theorem invariantForm_tmul (x y : Fin 2 → k) :
    invariantForm q (x ⊗ₜ[k] y) = x 0 * y 1 - (q : k)⁻¹ * (x 1 * y 0) :=
  rfl

/-- The invariant functional intertwines the action of the quantum group with the counit. -/
theorem invariantForm_comp_tensorRep
    (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    invariantForm q ∘ₗ Hopf.tensorRep (vectorRep q hq) (vectorRep q hq) x =
      Uq.counit k q _ x • invariantForm q := by
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul,
      Module.End.one_eq_id, LinearMap.comp_id, Algebra.algebraMap_self_apply]
  | E i =>
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.comp_apply,
      Hopf.tensorRep_of_comul_eq _ _ ((Uq.comul_apply _).trans (Uq.comul_E i)),
      LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, map_add,
      invariantForm_tmul, invariantForm_tmul, vectorRep_E, vectorRep_E, vectorRep_K,
      root_typeA_one_apply, Uq.counit_E, zero_smul, LinearMap.zero_apply]
    simp
    ring
  | F i =>
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.comp_apply, tensorRep_F, LinearMap.add_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, map_add, invariantForm_tmul, invariantForm_tmul, vectorRep_F,
      vectorRep_F, vectorRep_K, Finsupp.neg_apply, root_typeA_one_apply, Uq.counit_F, zero_smul,
      LinearMap.zero_apply]
    simp
    ring
  | K μ =>
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.comp_apply, Hopf.tensorRep_of_isGroupLikeElem _ _ (Uq.isGroupLikeElem_K μ),
      TensorProduct.map_tmul, invariantForm_tmul, vectorRep_K, vectorRep_K, Uq.counit_K,
      one_smul, invariantForm_tmul]
    have h : ((q : k) ^ μ 0) ≠ 0 := zpow_ne_zero _ q.ne_zero
    simp
    field_simp
  | add x y hx hy => rw [map_add, LinearMap.comp_add, hx, hy, map_add, add_smul]
  | mul x y hx hy =>
    rw [map_mul, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hx, LinearMap.smul_comp, hy,
      map_mul, mul_smul]


/-- The vector representation of quantum `𝔰𝔩₂`, as a finite-dimensional representation. -/
noncomputable abbrev vectorObj :
    Hopf.FDRep k (Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) where
  V := Fin 2 → k
  ρ := vectorRep q hq

/-- The matrix coefficient `u_{ij}` of the vector representation, the linear functional
`x ↦ (x e_j)_i` on the quantum group, in the convolution algebra. -/
noncomputable def entry (i j : Fin 2) :
    WithConv (Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₗ[k] k) :=
  WithConv.toConv ((vectorObj q hq).coeff (Pi.single j 1) (LinearMap.proj i))

/-- The value of the matrix coefficient `u_{ij}`. -/
theorem entry_apply (i j : Fin 2) (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    (entry q hq i j).ofConv x = vectorRep q hq x (Pi.single j 1) i :=
  rfl

/-- The matrix coefficient `u_{ij}` is the entry `(i, j)` of the matrix of the vector
representation. -/
theorem entry_apply_eq (i j : Fin 2)
    (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    (entry q hq i j).ofConv x = matrixRep q hq x i j := by
  rw [entry_apply, vectorRep, columnRep_apply, Matrix.mulVec_single_one]
  rfl

/-- The first coordinate vector. -/
theorem single_zero_eq : (Pi.single 0 1 : Fin 2 → k) = ![1, 0] := by
  funext l
  fin_cases l <;> simp

/-- The second coordinate vector. -/
theorem single_one_eq : (Pi.single 1 1 : Fin 2 → k) = ![0, 1] := by
  funext l
  fin_cases l <;> simp

open CategoryTheory MonoidalCategory in
/-- The product of two matrix coefficients is a matrix coefficient of the tensor square. -/
theorem entry_mul_entry (i j l m : Fin 2)
    (x : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1))) :
    (entry q hq i j * entry q hq l m).ofConv x =
      TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
        (LinearMap.proj i ⊗ₜ[k] LinearMap.proj l)
        (Hopf.tensorRep (vectorRep q hq) (vectorRep q hq) x
          ((Pi.single j 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single m 1 : Fin 2 → k))) := by
  rw [entry, entry, Hopf.FDRep.toConv_coeff_mul_toConv_coeff]
  rfl

/-- The relations of the matrix coefficients of the vector representation that come from the
invariant vector of its tensor square. -/
theorem entry_mul_entry_sub (i l : Fin 2) :
    entry q hq i 1 * entry q hq l 0 - (q : k) • (entry q hq i 0 * entry q hq l 1) =
      TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
        (LinearMap.proj i ⊗ₜ[k] LinearMap.proj l) (singlet q) • 1 := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  have h := congrArg (TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
    (LinearMap.proj i ⊗ₜ[k] LinearMap.proj l)) (tensorRep_vectorRep_singlet q hq x)
  rw [map_smul] at h
  have h2 : TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
      (LinearMap.proj i ⊗ₜ[k] LinearMap.proj l)
      (Hopf.tensorRep (vectorRep q hq) (vectorRep q hq) x (singlet q)) =
      (entry q hq i 1 * entry q hq l 0).ofConv x -
        (q : k) • (entry q hq i 0 * entry q hq l 1).ofConv x := by
    rw [entry_mul_entry, entry_mul_entry, single_zero_eq, single_one_eq, singlet, map_sub,
      map_smul, map_sub, map_smul]
  change (entry q hq i 1 * entry q hq l 0).ofConv x -
      (q : k) • (entry q hq i 0 * entry q hq l 1).ofConv x =
    TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
      (LinearMap.proj i ⊗ₜ[k] LinearMap.proj l) (singlet q) •
      algebraMap k k (Coalgebra.counit x)
  rw [← h2, h, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl


/-- The relations of the matrix coefficients of the vector representation that come from the
invariant functional on its tensor square. -/
theorem entry_mul_entry_sub_inv (j m : Fin 2) :
    entry q hq 0 j * entry q hq 1 m - (q : k)⁻¹ • (entry q hq 1 j * entry q hq 0 m) =
      invariantForm q ((Pi.single j 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single m 1 : Fin 2 → k)) • 1 := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  have h := LinearMap.congr_fun (invariantForm_comp_tensorRep q hq x)
    ((Pi.single j 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single m 1 : Fin 2 → k))
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
  have h2 : invariantForm q (Hopf.tensorRep (vectorRep q hq) (vectorRep q hq) x
      ((Pi.single j 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single m 1 : Fin 2 → k))) =
      (entry q hq 0 j * entry q hq 1 m).ofConv x -
        (q : k)⁻¹ • (entry q hq 1 j * entry q hq 0 m).ofConv x := by
    rw [entry_mul_entry, entry_mul_entry]
    rfl
  change (entry q hq 0 j * entry q hq 1 m).ofConv x -
      (q : k)⁻¹ • (entry q hq 1 j * entry q hq 0 m).ofConv x =
    invariantForm q ((Pi.single j 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single m 1 : Fin 2 → k)) •
      algebraMap k k (Coalgebra.counit x)
  rw [← h2, h, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- `b a = q a b`. -/
theorem entry_zero_one_mul_entry_zero_zero :
    entry q hq 0 1 * entry q hq 0 0 = (q : k) • (entry q hq 0 0 * entry q hq 0 1) := by
  have h := entry_mul_entry_sub q hq 0 0
  rw [show TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
    (LinearMap.proj 0 ⊗ₜ[k] LinearMap.proj 0) (singlet q) = 0 by simp [singlet], zero_smul] at h
  exact sub_eq_zero.1 h

/-- `d c = q c d`. -/
theorem entry_one_one_mul_entry_one_zero :
    entry q hq 1 1 * entry q hq 1 0 = (q : k) • (entry q hq 1 0 * entry q hq 1 1) := by
  have h := entry_mul_entry_sub q hq 1 1
  rw [show TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
    (LinearMap.proj 1 ⊗ₜ[k] LinearMap.proj 1) (singlet q) = 0 by simp [singlet], zero_smul] at h
  exact sub_eq_zero.1 h

/-- `d a - q c b = 1`. -/
theorem entry_one_one_mul_entry_zero_zero_sub :
    entry q hq 1 1 * entry q hq 0 0 - (q : k) • (entry q hq 1 0 * entry q hq 0 1) = 1 := by
  have h := entry_mul_entry_sub q hq 1 0
  rwa [show TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
    (LinearMap.proj 1 ⊗ₜ[k] LinearMap.proj 0) (singlet q) = 1 by simp [singlet], one_smul] at h

/-- `a d - q⁻¹ b c = 1`. -/
theorem entry_zero_zero_mul_entry_one_one_sub :
    entry q hq 0 0 * entry q hq 1 1 - (q : k)⁻¹ • (entry q hq 0 1 * entry q hq 1 0) = 1 := by
  have h := entry_mul_entry_sub q hq 0 1
  rw [show TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
    (LinearMap.proj 0 ⊗ₜ[k] LinearMap.proj 1) (singlet q) = -(q : k) by simp [singlet]] at h
  have h' : (q : k)⁻¹ • (entry q hq 0 1 * entry q hq 1 0) - entry q hq 0 0 * entry q hq 1 1 =
      -1 := by
    have h1 := congrArg (fun t => (q : k)⁻¹ • t) h
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ q.ne_zero, one_smul, smul_neg, neg_smul]
      using h1
  rw [← neg_sub, h', neg_neg]

/-- `c a = q a c`. -/
theorem entry_one_zero_mul_entry_zero_zero :
    entry q hq 1 0 * entry q hq 0 0 = (q : k) • (entry q hq 0 0 * entry q hq 1 0) := by
  have h := entry_mul_entry_sub_inv q hq 0 0
  rw [show invariantForm q ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) = 0 by
    simp [invariantForm_tmul], zero_smul, sub_eq_zero] at h
  rw [h, smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul]

/-- `d b = q b d`. -/
theorem entry_one_one_mul_entry_zero_one :
    entry q hq 1 1 * entry q hq 0 1 = (q : k) • (entry q hq 0 1 * entry q hq 1 1) := by
  have h := entry_mul_entry_sub_inv q hq 1 1
  rw [show invariantForm q ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) = 0 by
    simp [invariantForm_tmul], zero_smul, sub_eq_zero] at h
  rw [h, smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul]

/-- `b c = c b`. -/
theorem entry_zero_one_mul_entry_one_zero :
    entry q hq 0 1 * entry q hq 1 0 = entry q hq 1 0 * entry q hq 0 1 := by
  have h := entry_mul_entry_sub_inv q hq 0 1
  rw [show invariantForm q ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) = 1 by
    simp [invariantForm_tmul], one_smul] at h
  have h' := (entry_zero_zero_mul_entry_one_one_sub q hq).trans h.symm
  have h'' := congrArg (fun t => (q : k) • t) (sub_right_injective h')
  simpa only [smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul] using h''

end Field

end SlTwoVector

end QuantumGroup
