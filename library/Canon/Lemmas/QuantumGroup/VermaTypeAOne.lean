/-
The Verma modules of the quantum group of type `A₁`: the action of the powers of `E` on the
vectors `F ^ b η`, and the coordinates of the tensor square.
-/
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.ParameterOne
import Canon.Lemmas.QuantumGroup.PBW
import Canon.Lemmas.QuantumGroup.HighestWeight.Verma
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.QuantumInvariant.WeightForm
import Canon.QuantumGroup.PBW
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Verma modules in type `A₁`

For the Cartan datum `typeA 1` and the word `[0]`: the root, its weight and square length, the
determinant of the Cartan matrix and the form on weights; the ordered monomials; the formula
`E ^ n (F ^ b η) = ∏_{j < n} [b - j] [x - b + 1 + j] F ^ (b - n) η` in the Verma module of highest
weight `x`, for `q` not a root of unity; the finiteness of the sums `∑ c n • (u n ⊗ E ^ n y)`; and
the coordinate functionals of the tensor square in the vectors `F ^ a η ⊗ F ^ b η`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace VermaModuleB

open CartanDatum

/-! ### The Cartan datum of type `A₁` -/

/-- The only root of the word `[0]` in type `A₁` is the simple root. -/
theorem typeAOne_wordRoot (r : Fin [(0 : Fin 1)].length) :
    (typeA 1).wordRoot [0] r = Finsupp.single 0 1 := by
  obtain ⟨r, hr⟩ := r
  obtain rfl : r = 0 := by simpa using hr
  simp [CartanDatum.wordRoot, CartanDatum.wordProd_nil]

/-- The simple root of type `A₁` has the coordinate `2`. -/
theorem typeAOne_toWeight_single :
    (typeA 1).toWeight ⇑(Finsupp.single (0 : Fin 1) (1 : ℤ)) = fun _ => 2 := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [CartanDatum.toWeight, CartanDatum.simpleRoot, typeA, ofSymm, CartanMatrix.A]

/-- The simple root of type `A₁` has the square length `2`. -/
theorem typeAOne_rootNorm_single :
    (typeA 1).rootNorm ⇑(Finsupp.single (0 : Fin 1) (1 : ℤ)) = 2 := by
  rw [CartanDatum.rootNorm, typeAOne_toWeight_single]
  simp [CartanDatum.form, typeA, ofSymm]

/-- The Cartan matrix of type `A₁` has the determinant `2`. -/
theorem typeAOne_index : (typeA 1).index = 2 := by
  simp [CartanDatum.index, typeA, ofSymm, CartanMatrix.A]

/-- In type `A₁` twice the form of the weights with coordinates `y`, `z` is `y z`. -/
theorem typeAOne_scaledWeightForm (y z : Fin 1 → ℤ) :
    (typeA 1).scaledWeightForm y z = y 0 * z 0 := by
  simp [CartanDatum.scaledWeightForm, Matrix.adjugate_subsingleton, dotProduct, Matrix.mulVec,
    typeA, ofSymm]

/-- In type `A₁` the sum `∑ r, n r • γ_r` has the coordinate `2 n 0`. -/
theorem typeAOne_sum_toWeight_wordRoot (n : Fin [(0 : Fin 1)].length → ℕ) :
    ∑ r, (n r : ℤ) • (typeA 1).toWeight ⇑((typeA 1).wordRoot [0] r) =
      fun _ => 2 * (n 0 : ℤ) := by
  funext i
  have h : ∀ r : Fin [(0 : Fin 1)].length,
      (typeA 1).toWeight ⇑((typeA 1).wordRoot [0] r) = fun _ => 2 := fun r => by
    rw [typeAOne_wordRoot, typeAOne_toWeight_single]
  simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : (Finset.univ : Finset (Fin [(0 : Fin 1)].length)) = {0} := rfl
  rw [h1, Finset.sum_singleton]
  ring

/-- In type `A₁` the weight `x - ∑ r, n r • γ_r` has the coordinate `x 0 - 2 n 0`. -/
theorem typeAOne_sub_sum_toWeight_wordRoot (x : Fin 1 → ℤ)
    (n : Fin [(0 : Fin 1)].length → ℕ) :
    x - ∑ r, (n r : ℤ) • (typeA 1).toWeight ⇑((typeA 1).wordRoot [0] r) =
      fun _ => x 0 - 2 * (n 0 : ℤ) := by
  rw [typeAOne_sum_toWeight_wordRoot]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

variable {k : Type*} [Field k] (q : kˣ)

/-- The ordered monomials of the word `[0]` in type `A₁` are the powers of `F`. -/
theorem typeAOne_negPBWMonomial (n : Fin [(0 : Fin 1)].length → ℕ) :
    Uq.negPBWMonomial k q (typeA 1) [0] n =
      Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 :=
  pbwMonomialF_singleton _ _ _ _ _ _ 0 n

/-! ### The Verma modules of type `A₁` -/

variable (x : Fin 1 → ℤ)

/-- In the Verma module of type `A₁` of highest weight `x`,
`E (F ^ (m + 1) η) = [m + 1] [x - m] F ^ m η`. -/
theorem typeAOne_E_smul_F_pow_succ_smul_vermaVac (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (m : ℕ) :
    Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (m + 1) •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) =
      (qInt q ((m + 1 : ℕ) : ℤ) * qInt q (x 0 - m)) •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ m •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) := by
  have hv : ((q ^ (typeA 1).d 0 : kˣ) : k) - (((q ^ (typeA 1).d 0)⁻¹ : kˣ) : k) ≠ 0 :=
    val_pow_sub_inv_ne_zero hq ((typeA 1).d_pos 0)
  have h := Uq.E_smul_F_pow_succ_smul
    (K_smul_vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (E_smul_vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) 0) hv
    (LatticeDatum.weight_rootLattice_root (typeA 1) x 0) m
  have hd : (typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- In the Verma module of type `A₁` of highest weight `x`, for `n ≤ b`,
`E ^ n (F ^ b η) = ∏_{j < n} [b - j] [x - b + 1 + j] F ^ (b - n) η`. -/
theorem typeAOne_E_pow_smul_F_pow_smul_vermaVac (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {n b : ℕ}
    (hnb : n ≤ b) :
    Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) =
      (∏ j ∈ Finset.range n, qInt q ((b - j : ℕ) : ℤ) * qInt q (x 0 - b + 1 + j)) •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (b - n) •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : n ≤ b := by omega
    obtain ⟨m, hm⟩ : ∃ m, b - n = m + 1 := ⟨b - n - 1, by omega⟩
    rw [pow_succ', mul_smul, ih hn, smul_comm, hm,
      typeAOne_E_smul_F_pow_succ_smul_vermaVac q x hq m, smul_smul, Finset.prod_range_succ]
    have h1 : b - (n + 1) = m := by omega
    have h2 : ((m + 1 : ℕ) : ℤ) = ((b - n : ℕ) : ℤ) := by rw [hm]
    have h3 : x 0 - (m : ℤ) = x 0 - b + 1 + n := by omega
    rw [h1, h2, h3]

/-- In the Verma module of type `A₁`, `E ^ n` kills `F ^ b η` for `b < n`. -/
theorem typeAOne_E_pow_smul_F_pow_smul_vermaVac_of_lt (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {n b : ℕ} (hbn : b < n) :
    Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (b + 1) := ⟨n - (b + 1), by omega⟩
  have h1 := typeAOne_E_pow_smul_F_pow_smul_vermaVac q x hq (le_refl b)
  rw [Nat.sub_self, pow_zero, one_smul] at h1
  have h2 : Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 •
      (∏ j ∈ Finset.range b, qInt q ((b - j : ℕ) : ℤ) * qInt q (x 0 - b + 1 + j)) •
        vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) = 0 := by
    rw [smul_comm, E_smul_vermaVac, smul_zero]
  rw [pow_add, mul_smul, pow_succ', mul_smul, h1, h2, smul_zero]

/-- In the tensor square of the Verma module of type `A₁`, the sum over `n` of the vectors
`c n • (u n ⊗ E ^ n (F ^ b η))` has at most the `b + 1` first terms. -/
theorem typeAOne_finsum_tmul_E_pow_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (c : ℕ → k)
    (u : ℕ → VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) (b : ℕ) :
    ∑ᶠ n : ℕ, c n • (u n ⊗ₜ[k] (Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      ∑ n ∈ Finset.range (b + 1), c n • (u n ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
          Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  by_contra h
  have hbn : b < n := by simpa using h
  exact hn (by
    change c n • (u n ⊗ₜ[k] _) = 0
    rw [typeAOne_E_pow_smul_F_pow_smul_vermaVac_of_lt q x hq hbn, TensorProduct.tmul_zero,
      smul_zero])

/-- In the tensor square of the Verma module of type `A₁`, the sum over `n` of the vectors
`c n • (E ^ n (F ^ a η) ⊗ u n)` has at most the `a + 1` first terms. -/
theorem typeAOne_finsum_E_pow_smul_tmul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (c : ℕ → k)
    (u : ℕ → VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) (a : ℕ) :
    ∑ᶠ n : ℕ, c n • ((Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
        Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k] u n) =
      ∑ n ∈ Finset.range (a + 1), c n •
        ((Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
          Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k] u n) := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  by_contra h
  have han : a < n := by simpa using h
  exact hn (by
    change c n • (_ ⊗ₜ[k] u n) = 0
    rw [typeAOne_E_pow_smul_F_pow_smul_vermaVac_of_lt q x hq han, TensorProduct.zero_tmul,
      smul_zero])

/-- The coordinates of the tensor square of the Verma module of type `A₁` in the basis of the
vectors `F ^ a η ⊗ F ^ b η`. -/
theorem typeAOne_exists_tmul_coord (a b : ℕ) :
    ∃ φ : VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) →ₗ[k] k,
      ∀ a' b' : ℕ, φ ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a' •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
        (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b' •
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
        if a' = a ∧ b' = b then 1 else 0 := by
  classical
  let b₁ : Module.Basis ℕ k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :=
    Module.Basis.mk
      (linearIndependent_F_pow_smul_vermaVac q (RootDatum.rootLattice (typeA 1))
        ((typeA 1).weight x))
      (span_F_pow_smul_vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)).ge
  have hb₁ : ∀ j : ℕ, b₁ j = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ j •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) := fun j =>
    Module.Basis.mk_apply _ _ j
  refine ⟨(b₁.tensorProduct b₁).coord (a, b), fun a' b' => ?_⟩
  rw [← hb₁, ← hb₁, ← Module.Basis.tensorProduct_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  simp [Prod.ext_iff]

/-- In the tensor square of the Verma module of type `A₁` of highest weight `x`, the sum over `n`
of the vectors `c n • (F ^ n (F ^ a η) ⊗ E ^ n (F ^ b η))` is the sum over `n ≤ b` of the vectors
`c n ∏_{j < n} [b - j] [x - b + 1 + j] • (F ^ (a + n) η ⊗ F ^ (b - n) η)`. -/
theorem typeAOne_finsum_F_pow_smul_tmul_E_pow_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (c : ℕ → k) (a b : ℕ) :
    ∑ᶠ n : ℕ, c n • ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
          Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
          Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      ∑ n ∈ Finset.range (b + 1),
        (c n * ∏ j ∈ Finset.range n, qInt q ((b - j : ℕ) : ℤ) * qInt q (x 0 - b + 1 + j)) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (a + n) •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (b - n) •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) := by
  rw [typeAOne_finsum_tmul_E_pow_smul q x hq]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnb : n ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [typeAOne_E_pow_smul_F_pow_smul_vermaVac q x hq hnb, TensorProduct.tmul_smul, smul_smul,
    ← mul_smul, ← pow_add, add_comm n a]

/-- In the tensor square of the Verma module of type `A₁` of highest weight `x`, the sum over `n`
of the vectors `c n • (E ^ n (F ^ a η) ⊗ F ^ n (F ^ b η))` is the sum over `n ≤ a` of the vectors
`c n ∏_{j < n} [a - j] [x - a + 1 + j] • (F ^ (a - n) η ⊗ F ^ (b + n) η)`. -/
theorem typeAOne_finsum_E_pow_smul_tmul_F_pow_smul (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (c : ℕ → k) (a b : ℕ) :
    ∑ᶠ n : ℕ, c n • ((Uq.E k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
          Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
        (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n •
          Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ b •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      ∑ n ∈ Finset.range (a + 1),
        (c n * ∏ j ∈ Finset.range n, qInt q ((a - j : ℕ) : ℤ) * qInt q (x 0 - a + 1 + j)) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (a - n) •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ (b + n) •
              vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) := by
  rw [typeAOne_finsum_E_pow_smul_tmul q x hq]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hna : n ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [typeAOne_E_pow_smul_F_pow_smul_vermaVac q x hq hna, ← TensorProduct.smul_tmul', smul_smul,
    ← mul_smul, ← pow_add, add_comm n b]

/-- An operator on the tensor square of the Verma module of type `A₁` that is given on the
tensor basis of a basis `b` with `b n = F ^ (n 0) η`: its value on `F ^ a η ⊗ F ^ c η`. -/
theorem typeAOne_constr_tmul
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (a c : ℕ) :
    (b.tensorProduct b).constr k g
        ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ a •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ c •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      g (fun _ => a, fun _ => c) := by
  have ha := hb fun _ => a
  have hc := hb fun _ => c
  rw [← ha, ← hc, ← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis]

/-- The value on `η ⊗ η` of an operator given on the tensor basis of a basis `b` with
`b n = F ^ (n 0) η`. -/
theorem typeAOne_constr_vermaVac_tmul_vermaVac
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :
    (b.tensorProduct b).constr k g
        (vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) =
      g (fun _ => 0, fun _ => 0) := by
  have h := typeAOne_constr_tmul q x b hb g 0 0
  simpa only [pow_zero, one_smul, pow_one] using h

/-- The value on `η ⊗ F η` of an operator given on the tensor basis of a basis `b` with
`b n = F ^ (n 0) η`. -/
theorem typeAOne_constr_vermaVac_tmul_F
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :
    (b.tensorProduct b).constr k g
        (vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      g (fun _ => 0, fun _ => 1) := by
  have h := typeAOne_constr_tmul q x b hb g 0 1
  simpa only [pow_zero, one_smul, pow_one] using h

/-- The value on `F η ⊗ η` of an operator given on the tensor basis of a basis `b` with
`b n = F ^ (n 0) η`. -/
theorem typeAOne_constr_F_tmul_vermaVac
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :
    (b.tensorProduct b).constr k g
        ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) =
      g (fun _ => 1, fun _ => 0) := by
  have h := typeAOne_constr_tmul q x b hb g 1 0
  simpa only [pow_zero, one_smul, pow_one] using h

/-- The value on `η ⊗ F² η` of an operator given on the tensor basis of a basis `b` with
`b n = F ^ (n 0) η`. -/
theorem typeAOne_constr_vermaVac_tmul_F_sq
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :
    (b.tensorProduct b).constr k g
        (vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      g (fun _ => 0, fun _ => 2) := by
  have h := typeAOne_constr_tmul q x b hb g 0 2
  simpa only [pow_zero, one_smul, pow_one] using h

/-- The value on `F η ⊗ F η` of an operator given on the tensor basis of a basis `b` with
`b n = F ^ (n 0) η`. -/
theorem typeAOne_constr_F_tmul_F
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :
    (b.tensorProduct b).constr k g
        ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))) =
      g (fun _ => 1, fun _ => 1) := by
  have h := typeAOne_constr_tmul q x b hb g 1 1
  simpa only [pow_zero, one_smul, pow_one] using h

/-- The value on `F² η ⊗ η` of an operator given on the tensor basis of a basis `b` with
`b n = F ^ (n 0) η`. -/
theorem typeAOne_constr_F_sq_tmul_vermaVac
    (b : Module.Basis (Fin [(0 : Fin 1)].length → ℕ) k
      (VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)))
    (hb : ∀ n, b n = Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ n 0 •
      vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x))
    (g : (Fin [(0 : Fin 1)].length → ℕ) × (Fin [(0 : Fin 1)].length → ℕ) →
      VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x) ⊗[k]
        VermaModuleB q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) :
    (b.tensorProduct b).constr k g
        ((Uq.F k q (RootDatum.rootLattice (typeA 1)) 0 ^ 2 •
            vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) ⊗ₜ[k]
          vermaVac q (RootDatum.rootLattice (typeA 1)) ((typeA 1).weight x)) =
      g (fun _ => 2, fun _ => 0) := by
  have h := typeAOne_constr_tmul q x b hb g 2 0
  simpa only [pow_zero, one_smul, pow_one] using h

/-- The parameter `q = s ^ 2` of type `A₁` is not a root of unity for `s = 2` in `ℚ`. -/
theorem typeAOne_unitTwo_zpow_index_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    (Sl2Weyl.unitTwo ^ (typeA 1).index) ^ n ≠ 1 := by
  intro h
  rw [typeAOne_index, ← zpow_natCast, ← zpow_mul] at h
  have h1 : ((Sl2Weyl.unitTwo ^ ((2 : ℤ) * n) : ℚˣ) : ℚ) =
      ((Sl2Weyl.unitTwo ^ (0 : ℤ) : ℚˣ) : ℚ) := by
    rw [h, zpow_zero]
  have h2 := Sl2Weyl.unitTwo_zpow_injective h1
  omega

end VermaModuleB

end QuantumGroup
