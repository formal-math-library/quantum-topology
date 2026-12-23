/-
The Yang–Baxter equation for the braiding of a Verma module in type `A₁`.
-/
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.VermaBraidingUnit
import Canon.Lemmas.QuantumGroup.VermaTypeAOne
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.YangBaxter.Ladder

/-!
# The Yang–Baxter equation for the braiding of a Verma module in type `A₁`

Let `M` be the Verma module of highest weight `x` of the quantum group of type `A₁` at
`q = s²`, with `q` not a root of unity, and let `B` be its braiding, an operator on `M ⊗ M`.

## Main results

* `QuantumGroup.VermaModuleB.typeAOne_braiding_F_pow_tmul_F_pow`: the braiding on the basis,
  `B (F^a η ⊗ F^c η) = s^(-(x - 2a)(x - 2c)) ∑ n ≤ a, γ a n • (F^(c + n) η ⊗ F^(a - n) η)` with
  `γ a n = c_n ∏_{j < n} [a - j] [x - a + 1 + j]`.
* `QuantumGroup.VermaModuleB.typeAOne_braiding_yangBaxter`: the Yang–Baxter equation
  `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on `M ⊗ (M ⊗ M)`.

The equation follows from `YangBaxter.yangBaxter_of_ladder_basis`: the braiding commutes with
the operator `F ⊗ K⁻¹ + 1 ⊗ F` by which the generator `F` acts on a tensor product, and this
comes down to the recursion `typeAOne_quasiRCoeff_mul_prod_succ` for the coefficients `γ a n`.
-/

open scoped TensorProduct

namespace QuantumGroup

section Scalars

variable {k : Type*} [Field k] {q : kˣ}

/-- `[A] [Y] - [A - m] [Y + m] = [m] [Y - A + m]` for quantum integers. -/
theorem qInt_mul_qInt_sub_qInt_sub_mul_qInt_add (A Y m : ℤ) :
    qInt q A * qInt q Y - qInt q (A - m) * qInt q (Y + m) = qInt q m * qInt q (Y - A + m) := by
  have h := qInt_mul_qInt_sub_cyclic q A (Y + m) m
  rw [show Y + m - m = Y by ring, show m - A = -(A - m) by ring,
    show A - (Y + m) = -(Y - A + m) by ring, qInt_neg, qInt_neg] at h
  linear_combination h

namespace VermaModuleB

/-- The coefficients of the quasi-R-matrix satisfy `c_(n+1) [n + 1] = -q^(-n) (q - q⁻¹) c_n`,
for `q` not a root of unity. -/
theorem quasiRCoeff_succ_mul_qInt (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (n : ℕ) :
    quasiRCoeff q (n + 1) * qInt q ((n : ℤ) + 1) =
      -(((q ^ (-(n : ℤ)) : kˣ) : k) * ((q : k) - ((q⁻¹ : kˣ) : k)) * quasiRCoeff q n) := by
  have h1 : qInt q ((n : ℤ) + 1) ≠ 0 := KBinomial.qInt_ne_zero hq (by omega)
  have h2 : qFactorial q n ≠ 0 := KBinomial.qFactorial_ne_zero hq n
  have h3 : ((q ^ (-(((n + 1) * (n + 1 - 1) / 2 : ℕ) : ℤ)) : kˣ) : k) =
      ((q ^ (-(n : ℤ)) : kˣ) : k) * ((q ^ (-((n * (n - 1) / 2 : ℕ) : ℤ)) : kˣ) : k) := by
    rw [Nat.triangle_succ, ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  rw [quasiRCoeff, quasiRCoeff, qFactorial_succ, h3]
  field_simp
  ring

/-- The product `∏_{j < a + 1} [a - j] [x - a + 1 + j]` vanishes: its last factor is `[0]`. -/
theorem typeAOne_prod_qInt_eq_zero (x : ℤ) (a : ℕ) :
    ∏ j ∈ Finset.range (a + 1), qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j) = 0 :=
  Finset.prod_eq_zero (Finset.self_mem_range_succ a) (by simp)

/-- The recursion for the coefficients `γ a n = c_n ∏_{j < n} [a - j] [x - a + 1 + j]` of the
braiding of the Verma module of highest weight `x` in type `A₁`: for `n ≤ a`,
`γ (a + 1) (n + 1) + q^(x - 2a) γ a n = q^(-(x - 2(a - n))) γ a n + γ a (n + 1)`. -/
theorem typeAOne_quasiRCoeff_mul_prod_succ (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : ℤ) {a n : ℕ}
    (hn : n ≤ a) :
    quasiRCoeff q (n + 1) *
          ∏ j ∈ Finset.range (n + 1),
            qInt q ((a + 1 - j : ℕ) : ℤ) * qInt q (x - (a + 1 : ℕ) + 1 + j) +
        ((q ^ (x - 2 * (a : ℤ)) : kˣ) : k) *
          (quasiRCoeff q n *
            ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) =
      ((q ^ (-(x - 2 * ((a - n : ℕ) : ℤ))) : kˣ) : k) *
          (quasiRCoeff q n *
            ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) +
        quasiRCoeff q (n + 1) *
          ∏ j ∈ Finset.range (n + 1), qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j) := by
  have hP : ∏ j ∈ Finset.range (n + 1),
        qInt q ((a + 1 - j : ℕ) : ℤ) * qInt q (x - (a + 1 : ℕ) + 1 + j) =
      (∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) *
        (qInt q ((a : ℤ) + 1) * qInt q (x - a)) := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right]
      congr 2
      push_cast
      ring
    · rw [show ((a + 1 - 0 : ℕ) : ℤ) = (a : ℤ) + 1 from rfl,
        show x - ((a + 1 : ℕ) : ℤ) + 1 + ((0 : ℕ) : ℤ) = x - a by push_cast; ring]
  rw [hP, Finset.prod_range_succ]
  have e0 := qInt_mul_qInt_sub_qInt_sub_mul_qInt_add (q := q) ((a : ℤ) + 1) (x - a) ((n : ℤ) + 1)
  rw [show (a : ℤ) + 1 - ((n : ℤ) + 1) = ((a - n : ℕ) : ℤ) by omega,
    show x - a + ((n : ℤ) + 1) = x - a + 1 + n by ring,
    show x - (a : ℤ) - (a + 1) + (n + 1) = x - 2 * a + n by ring] at e0
  have e1 := quasiRCoeff_succ_mul_qInt hq n
  have e2 := sub_inv_mul_qInt q (x - 2 * a + n)
  have e3 : ((q ^ (-(n : ℤ)) : kˣ) : k) * ((q ^ (x - 2 * (a : ℤ) + n) : kˣ) : k) =
      ((q ^ (x - 2 * (a : ℤ)) : kˣ) : k) := val_zpow_mul_val_zpow q (by ring)
  have e4 : ((q ^ (-(n : ℤ)) : kˣ) : k) * ((q ^ (-(x - 2 * (a : ℤ) + n)) : kˣ) : k) =
      ((q ^ (-(x - 2 * ((a - n : ℕ) : ℤ))) : kˣ) : k) :=
    val_zpow_mul_val_zpow q (by push_cast [Nat.cast_sub hn]; ring)
  linear_combination (quasiRCoeff q (n + 1) *
      ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) * e0 +
    ((∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) *
      qInt q (x - 2 * a + n)) * e1 -
    (((q ^ (-(n : ℤ)) : kˣ) : k) * quasiRCoeff q n *
      ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) * e2 -
    (quasiRCoeff q n *
      ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) * e3 +
    (quasiRCoeff q n *
      ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x - a + 1 + j)) * e4

end VermaModuleB

end Scalars

namespace VermaModuleB

open CartanDatum

variable {k : Type*} [Field k] (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
  (x : Fin 1 → ℤ)

/-- In type `A₁`, with `q = s²`, the braiding of the Verma module of highest weight `x` on the
vectors `F^a η ⊗ F^c η`: the flip and the diagonal part give `s ^ (-(x - 2a)(x - 2c))` times
`F^c η ⊗ F^a η`, and the term `n` of the quasi-R-matrix then moves `n` factors `F` from the right
to the left, with the coefficient `c_n ∏_{j < n} [a - j] [x - a + 1 + j]`. -/
theorem typeAOne_braiding_F_pow_tmul_F_pow (a c : ℕ) :
    braiding s hq isLongestWord_typeA_one x
        ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ c •
            vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
              ((typeA 1).weight x))) =
      ((s ^ (-((x 0 - 2 * (a : ℤ)) * (x 0 - 2 * (c : ℤ)))) : kˣ) : k) •
        ∑ n ∈ Finset.range (a + 1),
          (quasiRCoeff (s ^ (typeA 1).index) n *
              ∏ j ∈ Finset.range n, qInt (s ^ (typeA 1).index) ((a - j : ℕ) : ℤ) *
                qInt (s ^ (typeA 1).index) (x 0 - a + 1 + j)) •
            ((Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ (c + n) •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x)) ⊗ₜ[k]
              (Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ (a - n) •
                vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
                  ((typeA 1).weight x))) := by
  have hb : ∀ n, pbwBasis hq isLongestWord_typeA_one x n =
      Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
        vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
          ((typeA 1).weight x) := by
    intro n
    rw [pbwBasis, Module.Basis.mk_apply, typeAOne_negPBWMonomial]
  have hΘ : quasiRMatrix hq isLongestWord_typeA_one x =
      quasiRFactor hq isLongestWord_typeA_one x (0 : Fin 1) := by
    simp [quasiRMatrix, List.ofFn_succ]
  rw [braiding, Module.End.mul_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, rMatrix,
    Module.End.mul_apply, diagonalPart, typeAOne_constr_tmul _ x _ hb, hb, hb, map_smul, hΘ,
    quasiRFactor_tmul_eq_finsum, pbwWeight, pbwWeight, typeAOne_sub_sum_toWeight_wordRoot,
    typeAOne_sub_sum_toWeight_wordRoot, typeAOne_scaledWeightForm]
  simp only [Uq.posRootVector_singleton, Uq.negRootVector_singleton, typeAOne_wordRoot,
    typeAOne_rootNorm_single]
  rw [show (2 : ℤ) / 2 = 1 from rfl, zpow_one,
    typeAOne_finsum_F_pow_smul_tmul_E_pow_smul _ x hq _ c a, mul_comm (x 0 - 2 * (c : ℤ))]

/-- In type `A₁`, with `q = s²` not a root of unity, the braiding `B` of the Verma module `M` of
highest weight `x` satisfies the Yang–Baxter equation `B₁₂ B₂₃ B₁₂ = B₂₃ B₁₂ B₂₃` on
`M ⊗ (M ⊗ M)`, where `B₂₃ = id ⊗ B` and `B₁₂` is `B ⊗ id` carried along the associator. -/
theorem typeAOne_braiding_yangBaxter :
    (TensorProduct.assoc k
          (VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x))
          (VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x))
          (VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
            ((typeA 1).weight x))).conj
          ((braiding s hq isLongestWord_typeA_one x).rTensor _) *
        (braiding s hq isLongestWord_typeA_one x).lTensor _ *
        (TensorProduct.assoc k _ _ _).conj ((braiding s hq isLongestWord_typeA_one x).rTensor _) =
      (braiding s hq isLongestWord_typeA_one x).lTensor _ *
        (TensorProduct.assoc k _ _ _).conj ((braiding s hq isLongestWord_typeA_one x).rTensor _) *
        (braiding s hq isLongestWord_typeA_one x).lTensor _ := by
  let b : Module.Basis ℕ k (VermaModuleB (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      ((typeA 1).weight x)) :=
    Module.Basis.mk
      (linearIndependent_F_pow_smul_vermaVac (s ^ (typeA 1).index)
        (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
      (span_F_pow_smul_vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
        ((typeA 1).weight x)).ge
  have hb : ∀ j : ℕ, b j = Uq.F k (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 ^ j •
      vermaVac (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) :=
    fun j => Module.Basis.mk_apply _ _ j
  have hs : ∀ z : ℤ, (s ^ (typeA 1).index) ^ z = s ^ (2 * z) := fun z => by
    rw [typeAOne_index, ← zpow_mul]
  refine YangBaxter.yangBaxter_of_ladder_basis b (braiding s hq isLongestWord_typeA_one x)
    (fun a c => ((s ^ (-((x 0 - 2 * (a : ℤ)) * (x 0 - 2 * (c : ℤ)))) : kˣ) : k))
    (fun a n => quasiRCoeff (s ^ (typeA 1).index) n *
      ∏ j ∈ Finset.range n, qInt (s ^ (typeA 1).index) ((a - j : ℕ) : ℤ) *
        qInt (s ^ (typeA 1).index) (x 0 - a + 1 + j))
    (fun c => (((s ^ (typeA 1).index) ^ (-(x 0 - 2 * (c : ℤ))) : kˣ) : k))
    (fun a => (((s ^ (typeA 1).index) ^ (x 0 - 2 * (a : ℤ)) : kˣ) : k))
    (fun a c => by simp only [hb]; exact typeAOne_braiding_F_pow_tmul_F_pow s hq x a c)
    (fun a => Units.ne_zero _)
    (fun a => by simp [quasiRCoeff, qFactorial_zero])
    (fun a => by rw [typeAOne_prod_qInt_eq_zero, mul_zero])
    (fun a n hn => typeAOne_quasiRCoeff_mul_prod_succ hq (x 0) hn)
    (fun a c => ?_) (fun a c => ?_) (fun a c n hn => ?_) (fun a c n hn => ?_)
  · rw [hs, ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  · rw [hs, ← Units.val_mul, ← zpow_add]
    congr 2
    push_cast
    ring
  · rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    push_cast [Nat.cast_sub hn]
    ring
  · rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
    congr 2
    push_cast [Nat.cast_sub hn]
    ring

end VermaModuleB

end QuantumGroup
