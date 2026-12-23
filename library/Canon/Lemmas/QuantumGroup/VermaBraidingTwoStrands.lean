/-
Operators on two neighbouring factors of a tensor power, and the vector `η ⊗ η` of the tensor
square of a Verma module in type `A₁`.
-/
import Canon.Lemmas.QuantumGroup.VermaBraidingUnit
import Canon.Lemmas.QuantumGroup.VermaTypeAOne
import Canon.Lemmas.RootSystem.LongestWords
import Canon.LinearAlgebra.TensorPowerSite
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position

/-!
# Lemmas for the braid group representation on the tensor powers of a Verma module

* `TensorPower.adjacentOperator_tprod_of_apply_eq_smul`: an operator on two neighbouring factors
  multiplies a pure tensor by `c` when the operator on `W ⊗ W` multiplies the tensor of the two
  entries by `c`.
* `TensorPower.isUnit_adjacentOperator`: an invertible operator on `W ⊗ W` gives invertible
  operators on the tensor powers.
* `QuantumGroup.VermaModuleB.braiding_typeAOne_vermaVac_tmul_vermaVac`: in type `A₁` the braiding
  multiplies `η ⊗ η` by `s ^ (-x²)`.
* `QuantumGroup.VermaModuleB.tprod_vermaVac_typeAOne_ne_zero`: in type `A₁` the pure tensor
  `η ⊗ η` of the second tensor power is not zero.
-/

open scoped TensorProduct

namespace TensorPower

variable {k : Type*} [CommSemiring k] {W : Type*} [AddCommMonoid W] [Module k W]

/-- If an operator `X` on `W ⊗ W` multiplies the tensor of the entries `i` and `i + 1` of a pure
tensor by `c`, then `X` on the factors `i` and `i + 1` of the tensor power multiplies the pure
tensor by `c`. -/
theorem adjacentOperator_tprod_of_apply_eq_smul (n : ℕ) (i : Fin (n - 1)) (a b : Fin n)
    (ha : (a : ℕ) = i) (hb : (b : ℕ) = i + 1) (X : Module.End k (W ⊗[k] W)) (f : Fin n → W)
    (c : k) (hX : X (f a ⊗ₜ[k] f b) = c • (f a ⊗ₜ[k] f b)) :
    adjacentOperator k W n i X (PiTensorProduct.tprod k f) = c • PiTensorProduct.tprod k f := by
  have hi : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  have ha' : a = ⟨i.val, Nat.lt_of_succ_lt hi⟩ := Fin.ext ha
  have hb' : b = ⟨i.val + 1, hi⟩ := Fin.ext hb
  subst ha' hb'
  have hS : PiTensorProduct.pairSplit k W (⟨i.val, Nat.lt_of_succ_lt hi⟩ : Fin n)
      ⟨i.val + 1, hi⟩ (by simp [Fin.ext_iff]) (PiTensorProduct.tprod k f) =
      (f ⟨i.val, Nat.lt_of_succ_lt hi⟩ ⊗ₜ[k] f ⟨i.val + 1, hi⟩) ⊗ₜ[k]
        PiTensorProduct.tprod k (fun a : {a : Fin n // a ≠ ⟨i.val, Nat.lt_of_succ_lt hi⟩ ∧
          a ≠ ⟨i.val + 1, hi⟩} => f a) := by
    unfold PiTensorProduct.pairSplit
    simp only [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.congr_tmul,
      PiTensorProduct.subsingletonEquiv_apply_tprod, LinearEquiv.refl_apply, Equiv.symm_symm]
    rfl
  simp only [adjacentOperator, LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_symm]
  rw [LinearEquiv.symm_apply_eq, map_smul, hS, TensorProduct.map_tmul, hX, LinearMap.id_apply,
    ← TensorProduct.smul_tmul']

/-- An invertible operator on `W ⊗ W` is invertible on every pair of neighbouring factors of a
tensor power. -/
theorem isUnit_adjacentOperator (n : ℕ) (i : Fin (n - 1)) {X : Module.End k (W ⊗[k] W)}
    (hX : IsUnit X) : IsUnit (adjacentOperator k W n i X) := by
  have hone : adjacentOperator k W n i 1 = 1 := by
    simp [adjacentOperator, Module.End.one_eq_id]
  have hmul : ∀ Y Z : Module.End k (W ⊗[k] W), adjacentOperator k W n i (Y * Z) =
      adjacentOperator k W n i Y * adjacentOperator k W n i Z := by
    intro Y Z
    simp only [adjacentOperator, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp]
    congr 1
    ext
    simp
  obtain ⟨u, rfl⟩ := hX
  exact ⟨⟨adjacentOperator k W n i (u : Module.End k (W ⊗[k] W)), adjacentOperator k W n i
    ((u⁻¹ : (Module.End k (W ⊗[k] W))ˣ) : Module.End k (W ⊗[k] W)),
    by rw [← hmul, Units.mul_inv, hone], by rw [← hmul, Units.inv_mul, hone]⟩, rfl⟩

end TensorPower

namespace QuantumGroup

namespace VermaModuleB

open CartanDatum

variable {k : Type*} [Field k] (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
  (x : Fin 1 → ℤ)

/-- In type `A₁`, with `q = s²`, the diagonal part multiplies `η ⊗ η` by `s ^ (-x²)` in the
Verma module of highest weight `x`. -/
theorem diagonalPart_typeAOne_vermaVac_tmul_vermaVac :
    diagonalPart s hq isLongestWord_typeA_one x
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
          ⊗ₜ[k]
          vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x)) =
      ((s ^ (-(x 0 * x 0)) : kˣ) : k) •
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
          ⊗ₜ[k]
          vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x)) := by
  have hb : ∀ n, pbwBasis hq isLongestWord_typeA_one x n =
      Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x) := by
    intro n
    rw [pbwBasis, Module.Basis.mk_apply, typeAOne_negPBWMonomial]
  have hw0 : pbwWeight (typeA 1) [0] x (fun _ => 0) = x := by
    simp [pbwWeight]
  rw [diagonalPart, typeAOne_constr_vermaVac_tmul_vermaVac _ x _ hb, hb, pow_zero, one_smul,
    hw0, typeAOne_scaledWeightForm]

/-- In type `A₁`, with `q = s²`, the braiding multiplies `η ⊗ η` by `s ^ (-x²)` in the Verma
module of highest weight `x`. -/
theorem braiding_typeAOne_vermaVac_tmul_vermaVac :
    braiding s hq isLongestWord_typeA_one x
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
          ⊗ₜ[k]
          vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x)) =
      ((s ^ (-(x 0 * x 0)) : kˣ) : k) •
        (vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)
          ⊗ₜ[k]
          vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x)) := by
  rw [braiding, Module.End.mul_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, rMatrix,
    Module.End.mul_apply, diagonalPart_typeAOne_vermaVac_tmul_vermaVac, map_smul,
    quasiRMatrix_tmul_vermaVac_eq]

/-- In type `A₁` the pure tensor `η ⊗ η` of the second tensor power of a Verma module is not
zero. -/
theorem tprod_vermaVac_typeAOne_ne_zero (q : kˣ) :
    PiTensorProduct.tprod k
      ![vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x),
        vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)] ≠ 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := typeAOne_exists_tmul_coord q x 0 0
  have h1 := hφ 0 0
  simp only [pow_zero, one_smul, and_self, if_true] at h1
  have h2 := congrArg (fun t => φ (TensorPower.tensorSquareEquiv.symm t)) h
  simp only [TuraevBraid.tensorSquareEquiv_symm_tprod, map_zero] at h2
  rw [show (![vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x),
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)] :
        Fin 2 → VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) 0 =
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) from rfl,
    show (![vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x),
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)] :
        Fin 2 → VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) 1 =
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) from rfl, h1] at h2
  exact one_ne_zero h2

end VermaModuleB

end QuantumGroup
