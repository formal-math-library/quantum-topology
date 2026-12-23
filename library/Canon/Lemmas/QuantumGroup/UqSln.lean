/-
The quantum group of type `A` over the field of rational functions: relations, universal property
and the vector representation.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.GeneratorNonzero
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.SerreTwo
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Diagonal

/-!
# The quantum group of type `A_m` over `ℚ(q)`

Lemmas on the quantum group `QuantumGroup.Uq` over the field `ℚ(q)` of rational functions, at
the parameter `q`, for the Cartan datum `CartanDatum.typeA m` and its root lattice: the algebra
`U_q(𝔰𝔩_(m+1))` of Khovanov and Lauda.

* The defining relations in the form of the source, with `i · i = 2`, `i · j = -1` for
  neighbours and `i · j = 0` otherwise (`UqTypeA.K_mul_E_mul_K_neg`, `UqTypeA.E_mul_F_sub`,
  `UqTypeA.serre_E`, `UqTypeA.E_mul_E_comm`, …).
* The universal property for these relations (`UqTypeA.existsUnique_algHom`).
* The generators do not vanish, `K_i` has infinite order, and the exponent of `q` in the
  relation between `K_i` and `E_j` is determined (`UqTypeA.eq_zpow_of_K_mul_E_mul_K_neg`).
* The vector representation on `ℚ(q)^(m+1)` by matrix units (`SlnVector`,
  `UqTypeA.exists_algHom_vector`), in which the `E` of neighbours do not commute
  (`UqTypeA.E_mul_E_ne_of_adjacent`).
* For `m = 0` the algebra is `ℚ(q)` (`UqTypeA.algebraMap_bijective_of_eq_zero`).
* For any lattice data, the scalars in the relations between `K_μ` and `E_i`, `F_i` are
  determined (`Uq.eq_of_K_mul_E_mul_K_neg`, `Uq.eq_of_K_mul_F_mul_K_neg`).
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- If `K_μ E_i K_μ⁻¹` is `c` times `E_i`, then `c` is the scalar `q ^ ⟨μ, α_i⟩` of the defining
relation, when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem eq_of_K_mul_E_mul_K_neg (i : I) (μ : Λ) (c : k)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i)
    (h : K k q R μ * E k q R i * K k q R (-μ) = c • E k q R i) :
    c = ((q ^ R.pairing i μ : kˣ) : k) := by
  refine eq_of_K_mul_E_eq_smul k q R i μ c hq hR ?_
  have h1 := congrArg (· * K k q R μ) h
  simp only [mul_assoc, K_neg_mul_K, mul_one, smul_mul_assoc] at h1
  exact h1

/-- If `K_μ F_i K_μ⁻¹` is `c` times `F_i`, then `c` is the scalar `q ^ (-⟨μ, α_i⟩)` of the
defining relation, when `q_i - q_i⁻¹ ≠ 0` and `root i` is not its own negative. -/
theorem eq_of_K_mul_F_mul_K_neg (i : I) (μ : Λ) (c : k)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) (hR : R.root i ≠ -R.root i)
    (h : K k q R μ * F k q R i * K k q R (-μ) = c • F k q R i) :
    c = ((q ^ (-R.pairing i μ) : kˣ) : k) := by
  refine eq_of_K_mul_F_eq_smul k q R i μ c hq hR ?_
  have h1 := congrArg (· * K k q R μ) h
  simp only [mul_assoc, K_neg_mul_K, mul_one, smul_mul_assoc] at h1
  exact h1

end Uq

namespace SlnVector

open Matrix

variable {m : ℕ}

/-- The matrix of `E_i` in the vector representation: the matrix unit `e_(i, i+1)`. -/
noncomputable def E (i : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ) :=
  Matrix.single i.castSucc i.succ 1

/-- The matrix of `F_i` in the vector representation: the matrix unit `e_(i+1, i)`. -/
noncomputable def F (i : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ) :=
  Matrix.single i.succ i.castSucc 1

/-- The diagonal entries of `K_i` in the vector representation: `q` in place `i`, `q⁻¹` in
place `i + 1` and `1` elsewhere. -/
noncomputable def kEntry (i : Fin m) (a : Fin (m + 1)) : RatFunc ℚ :=
  if a = i.castSucc then RatFunc.X else if a = i.succ then RatFunc.X⁻¹ else 1

/-- The diagonal entries of `K_i` are not zero. -/
theorem kEntry_ne_zero (i : Fin m) (a : Fin (m + 1)) : kEntry i a ≠ 0 := by
  unfold kEntry
  split_ifs
  · exact RatFunc.X_ne_zero
  · exact inv_ne_zero RatFunc.X_ne_zero
  · exact one_ne_zero

/-- The matrix of `K_i` in the vector representation. -/
noncomputable def K (i : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ) :=
  Matrix.diagonal (kEntry i)

/-- The matrix of `K_i⁻¹` in the vector representation. -/
noncomputable def Kinv (i : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ) :=
  Matrix.diagonal fun a => (kEntry i a)⁻¹

/-- `K_i K_i⁻¹ = K_i⁻¹ K_i = 1` for the matrices of the vector representation. -/
theorem K_mul_Kinv (i : Fin m) : K i * Kinv i = 1 ∧ Kinv i * K i = 1 := by
  constructor
  · rw [K, Kinv, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (kEntry_ne_zero i a)
  · rw [K, Kinv, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact inv_mul_cancel₀ (kEntry_ne_zero i a)

/-- The matrices `K_i` of the vector representation commute. -/
theorem K_mul_K_comm (i j : Fin m) : K i * K j = K j * K i := by
  rw [K, K, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  exact mul_comm _ _

/-- Conjugation by the diagonal matrix `K_i` multiplies the matrix unit `e_(a, b)` by the
quotient of the entries of `K_i` at `a` and at `b`. -/
theorem K_mul_single_mul_Kinv (i : Fin m) (a b : Fin (m + 1)) :
    K i * Matrix.single a b (1 : RatFunc ℚ) * Kinv i =
      (kEntry i a * (kEntry i b)⁻¹) • Matrix.single a b (1 : RatFunc ℚ) := by
  ext x y
  rw [K, Kinv, mul_diagonal, diagonal_mul, Matrix.smul_apply, single_apply, smul_eq_mul]
  by_cases h : a = x ∧ b = y
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    simp

/-- The quotient of the entries of `K_i` at `j` and at `j + 1` is `q ^ (i · j)`. -/
theorem kEntry_ratio (i j : Fin m) :
    kEntry i j.castSucc * (kEntry i j.succ)⁻¹ = RatFunc.X ^
      (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) := by
  simp only [kEntry, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | (simp; done) | (simp only [inv_inv]; exact (zpow_two _).symm)

/-- `K_i E_j K_i⁻¹ = q ^ (i · j) E_j` in the vector representation. -/
theorem K_mul_E_mul_Kinv (i j : Fin m) :
    K i * E j * Kinv i = (RatFunc.X : RatFunc ℚ) ^
      (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) • E j := by
  rw [E, K_mul_single_mul_Kinv, kEntry_ratio]

/-- The quotient of the entries of `K_i` at `j + 1` and at `j` is `q ^ (-(i · j))`. -/
theorem kEntry_ratio' (i j : Fin m) :
    kEntry i j.succ * (kEntry i j.castSucc)⁻¹ = RatFunc.X ^
      (-(if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ)) := by
  rw [_root_.zpow_neg, ← kEntry_ratio, mul_inv, inv_inv, mul_comm]

/-- `K_i F_j K_i⁻¹ = q ^ (-(i · j)) F_j` in the vector representation. -/
theorem K_mul_F_mul_Kinv (i j : Fin m) :
    K i * F j * Kinv i = (RatFunc.X : RatFunc ℚ) ^
      (-(if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ)) • F j := by
  rw [F, K_mul_single_mul_Kinv, kEntry_ratio']

/-- `E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q - q⁻¹)` in the vector representation. -/
theorem E_mul_F_sub (i j : Fin m) :
    E i * F j - F j * E i =
      if i = j then ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)⁻¹ • (K i - Kinv i) else 0 := by
  split_ifs with h
  · subst h
    rw [E, F, single_mul_single_same, single_mul_single_same, one_mul]
    ext x y
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, K, Kinv, diagonal_apply,
      diagonal_apply, single_apply, single_apply, smul_eq_mul]
    have h0 : (RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹ ≠ 0 := by
      simpa using val_sub_val_inv_ne_zero (genericParameter ℚ) ratFuncX_zpow_eq_one
    have hcs : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
    by_cases hxy : x = y
    · subst hxy
      simp only [and_self, if_true, kEntry]
      by_cases h1 : x = i.castSucc
      · subst h1
        rw [if_pos rfl, if_neg hcs.symm, if_pos rfl, sub_zero, inv_mul_cancel₀ h0]
      · rw [if_neg (Ne.symm h1), if_neg h1]
        by_cases h2 : x = i.succ
        · subst h2
          rw [if_pos rfl, if_pos rfl, inv_inv, zero_sub, ← neg_sub RatFunc.X, mul_neg,
            inv_mul_cancel₀ h0]
        · rw [if_neg (Ne.symm h2), if_neg h2, inv_one, sub_self, sub_self, mul_zero]
    · rw [if_neg hxy, if_neg hxy, if_neg (fun h => hxy (h.1.symm.trans h.2)),
        if_neg (fun h => hxy (h.1.symm.trans h.2))]
      simp
  · rw [E, F, single_mul_single_of_ne (h := fun h' => h (Fin.succ_injective _ h')),
      single_mul_single_of_ne (h := fun h' => h (Fin.castSucc_injective _ h').symm), sub_zero]

/-- `E_i E_j = 0` in the vector representation unless `j = i + 1`. -/
theorem E_mul_E_of_not {i j : Fin m} (h : ¬(i : ℕ) + 1 = j) : E i * E j = 0 := by
  rw [E, E, single_mul_single_of_ne]
  intro h'
  apply h
  have := congrArg Fin.val h'
  simpa using this

/-- `F_i F_j = 0` in the vector representation unless `i = j + 1`. -/
theorem F_mul_F_of_not {i j : Fin m} (h : ¬(j : ℕ) + 1 = i) : F i * F j = 0 := by
  rw [F, F, single_mul_single_of_ne]
  intro h'
  apply h
  have := congrArg Fin.val h'
  simpa using this.symm

/-- `E_i E_j E_i = 0` in the vector representation. -/
theorem E_mul_E_mul_E (i j : Fin m) : E i * E j * E i = 0 := by
  by_cases h : (i : ℕ) + 1 = j
  · rw [mul_assoc, E_mul_E_of_not (i := j) (j := i) (by omega), mul_zero]
  · rw [E_mul_E_of_not h, zero_mul]

/-- `F_i F_j F_i = 0` in the vector representation. -/
theorem F_mul_F_mul_F (i j : Fin m) : F i * F j * F i = 0 := by
  by_cases h : (j : ℕ) + 1 = i
  · rw [mul_assoc, F_mul_F_of_not (i := j) (j := i) (by omega), mul_zero]
  · rw [F_mul_F_of_not h, zero_mul]

/-- `E_i² = 0` in the vector representation. -/
theorem E_sq (i : Fin m) : E i ^ 2 = 0 := by
  rw [pow_two, E_mul_E_of_not (by omega)]

/-- `F_i² = 0` in the vector representation. -/
theorem F_sq (i : Fin m) : F i ^ 2 = 0 := by
  rw [pow_two, F_mul_F_of_not (by omega)]

/-- `E_i E_(i+1) = e_(i, i+2)` in the vector representation. -/
theorem E_mul_E_succ {i j : Fin m} (h : (i : ℕ) + 1 = j) :
    E i * E j = Matrix.single i.castSucc j.succ 1 := by
  have h' : i.succ = j.castSucc := Fin.ext (by simpa using h)
  rw [E, E, h', single_mul_single_same, one_mul]

end SlnVector

namespace UqTypeA

open Finsupp

variable {m : ℕ}

/-- The generator `E_i` of the quantum group of type `A_m` over `ℚ(q)` on the root lattice. -/
noncomputable abbrev E (i : Fin m) :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) :=
  Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) i

/-- The generator `F_i` of the quantum group of type `A_m` over `ℚ(q)` on the root lattice. -/
noncomputable abbrev F (i : Fin m) :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) :=
  Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) i

/-- The generator `K_i` of the quantum group of type `A_m` over `ℚ(q)` on the root lattice: the
generator `K_μ` at the simple root `μ = α_i`. -/
noncomputable abbrev K (i : Fin m) :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) :=
  Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) (single i 1)

/-- The generator `K_i⁻¹` of the quantum group of type `A_m` over `ℚ(q)` on the root lattice: the
generator `K_μ` at `μ = -α_i`. -/
noncomputable abbrev Kinv (i : Fin m) :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)) :=
  Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m))
    (-single i 1)

/-- The Cartan matrix of type `A_m`: `2` on the diagonal, `-1` for neighbours, `0` otherwise. -/
theorem cartan_apply (i j : Fin m) :
    (CartanDatum.typeA m).cartan i j =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 :=
  rfl

/-- The form of the root lattice of type `A_m` on simple roots: `i · j`. -/
theorem pairing_single (i j : Fin m) :
    (RootDatum.rootLattice (CartanDatum.typeA m)).pairing j (single i 1) =
      if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 := by
  have h := (RootDatum.rootLattice (CartanDatum.typeA m)).pairing_root i j
  have hd : ((CartanDatum.typeA m).d i : ℤ) = 1 := rfl
  rw [hd, one_mul, cartan_apply] at h
  exact h

/-- The powers of the parameter of `ℚ(q)` are the powers of the indeterminate. -/
theorem val_genericParameter_zpow (e : ℤ) :
    ((genericParameter ℚ ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ e := by
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- `K_i K_i⁻¹ = K_i⁻¹ K_i = 1`. -/
theorem K_mul_K_neg (i : Fin m) : K i * Kinv i = 1 ∧
    Kinv i * K i = 1 :=
  ⟨Uq.K_mul_K_neg _, Uq.K_neg_mul_K _⟩

/-- `K_i E_j K_i⁻¹ = q ^ (i · j) E_j`, with `i · i = 2`, `i · j = -1` for neighbours and
`i · j = 0` otherwise. -/
theorem K_mul_E_mul_K_neg (i j : Fin m) :
    K i * E j * Kinv i =
      (RatFunc.X : RatFunc ℚ) ^
        (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) • E j := by
  rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, pairing_single,
    val_genericParameter_zpow]

/-- `K_i F_j K_i⁻¹ = q ^ (-(i · j)) F_j`. -/
theorem K_mul_F_mul_K_neg (i j : Fin m) :
    K i * F j * Kinv i =
      (RatFunc.X : RatFunc ℚ) ^
        (-(if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ)) •
          F j := by
  rw [Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, pairing_single,
    val_genericParameter_zpow]

/-- `E_i F_j - F_j E_i = δ_ij (K_i - K_i⁻¹) / (q - q⁻¹)`. -/
theorem E_mul_F_sub (i j : Fin m) :
    E i * F j - F j * E i =
      if i = j then ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)⁻¹ • (K i - Kinv i) else 0 := by
  split_ifs with h
  · subst h
    rw [Uq.E_mul_F_sub]
    have hd : (CartanDatum.typeA m).d i = 1 := rfl
    rw [hd, pow_one]
    simp [RootDatum.rootLattice, K, Kinv]
  · rw [Uq.E_mul_F_comm h, sub_self]

/-- The exponent of the quantum Serre relation of neighbours is `2`. -/
theorem serreExp_of_adjacent {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (CartanDatum.typeA m).serreExp i j = 2 := by
  have hij : i ≠ j := by
    rintro rfl
    omega
  have h1 : (CartanDatum.typeA m).cartan i j = -1 := by
    rw [cartan_apply, if_neg hij, if_pos h]
  rw [CartanDatum.serreExp, h1]
  rfl

/-- The exponent of the quantum Serre relation of two nodes that are not neighbours is `1`. -/
theorem serreExp_of_far {i j : Fin m} (hij : i ≠ j) (h : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) :
    (CartanDatum.typeA m).serreExp i j = 1 := by
  have h1 : (CartanDatum.typeA m).cartan i j = 0 := by
    rw [cartan_apply, if_neg hij, if_neg h]
  rw [CartanDatum.serreExp, h1]
  rfl

/-- Neighbours are different nodes. -/
theorem ne_of_adjacent {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : i ≠ j := by
  rintro rfl
  omega

/-- All `q_i` are `q` in type `A`. -/
theorem val_genericParameter_pow_d (i : Fin m) :
    ((genericParameter ℚ ^ (CartanDatum.typeA m).d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X :=
  pow_one _

/-- The quantum Serre relation of neighbours:
`E_i² E_j - (q + q⁻¹) E_i E_j E_i + E_j E_i² = 0`. -/
theorem serre_E {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    E i ^ 2 * E j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (E i * E j * E i) +
      E j * E i ^ 2 = 0 := by
  have h1 := Uq.qSerre_E (k := RatFunc ℚ) (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA m)) (ne_of_adjacent h)
  rw [serreExp_of_adjacent h, qSerre_exp_two] at h1
  have hd : (CartanDatum.typeA m).d i = 1 := rfl
  rw [hd, pow_one] at h1
  simpa using h1

/-- The quantum Serre relation of neighbours:
`F_i² F_j - (q + q⁻¹) F_i F_j F_i + F_j F_i² = 0`. -/
theorem serre_F {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    F i ^ 2 * F j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (F i * F j * F i) +
      F j * F i ^ 2 = 0 := by
  have h1 := Uq.qSerre_F (k := RatFunc ℚ) (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA m)) (ne_of_adjacent h)
  rw [serreExp_of_adjacent h, qSerre_exp_two] at h1
  have hd : (CartanDatum.typeA m).d i = 1 := rfl
  rw [hd, pow_one] at h1
  simpa using h1

/-- The quantum Serre element of exponent `1` is the commutator. -/
theorem qSerre_exp_one {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (v : Rˣ) (x y : A) :
    qSerre R v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial_zero_right, qBinomial_self, sub_eq_add_neg]

/-- `E_i E_j = E_j E_i` for two different nodes that are not neighbours. -/
theorem E_mul_E_comm {i j : Fin m} (hij : i ≠ j) (h : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) :
    E i * E j = E j * E i := by
  have h1 := Uq.qSerre_E (k := RatFunc ℚ) (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA m)) hij
  rw [serreExp_of_far hij h, qSerre_exp_one] at h1
  exact sub_eq_zero.mp h1

/-- `F_i F_j = F_j F_i` for two different nodes that are not neighbours. -/
theorem F_mul_F_comm {i j : Fin m} (hij : i ≠ j) (h : ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)) :
    F i * F j = F j * F i := by
  have h1 := Uq.qSerre_F (k := RatFunc ℚ) (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA m)) hij
  rw [serreExp_of_far hij h, qSerre_exp_one] at h1
  exact sub_eq_zero.mp h1

/-- The powers of `q_i = q` are the powers of the indeterminate. -/
theorem val_genericParameter_pow_d_zpow (i : Fin m) (e : ℤ) :
    (((genericParameter ℚ ^ (CartanDatum.typeA m).d i) ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      RatFunc.X ^ e := by
  have hd : (CartanDatum.typeA m).d i = 1 := rfl
  rw [hd, pow_one, val_genericParameter_zpow]

/-- `q_i - q_i⁻¹ = q - q⁻¹` in type `A`. -/
theorem val_genericParameter_pow_d_sub_inv (i : Fin m) :
    ((genericParameter ℚ ^ (CartanDatum.typeA m).d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((genericParameter ℚ ^ (CartanDatum.typeA m).d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      RatFunc.X - RatFunc.X⁻¹ := by
  have hd : (CartanDatum.typeA m).d i = 1 := rfl
  rw [hd, pow_one]
  simp

section Universal

variable {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (e f κ κ' : Fin m → B)

/-- The universal property of the quantum group of type `A_m` over `ℚ(q)` with torus the root
lattice, with the relations in the form of Khovanov and Lauda. -/
theorem existsUnique_algHom
    (hκ : ∀ i, κ i * κ' i = 1 ∧ κ' i * κ i = 1) (hκκ : ∀ i j, κ i * κ j = κ j * κ i)
    (hκe : ∀ i j : Fin m, κ i * e j * κ' i = (RatFunc.X : RatFunc ℚ) ^
      (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) • e j)
    (hκf : ∀ i j : Fin m, κ i * f j * κ' i = (RatFunc.X : RatFunc ℚ) ^
      (-(if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ)) • f j)
    (hef : ∀ i j, e i * f j - f j * e i =
      if i = j then ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)⁻¹ • (κ i - κ' i) else 0)
    (hse : ∀ i j : Fin m, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      e i ^ 2 * e j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (e i * e j * e i) +
        e j * e i ^ 2 = 0)
    (hsf : ∀ i j : Fin m, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      f i ^ 2 * f j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (f i * f j * f i) +
        f j * f i ^ 2 = 0)
    (hce : ∀ i j : Fin m, i ≠ j → ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → e i * e j = e j * e i)
    (hcf : ∀ i j : Fin m, i ≠ j → ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → f i * f j = f j * f i) :
    ∃! φ : Uq (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[RatFunc ℚ] B,
      (∀ i, φ (E i) = e i) ∧ (∀ i, φ (F i) = f i) ∧ (∀ i, φ (K i) = κ i) ∧
        ∀ i, φ (Kinv i) = κ' i := by
  let κu : Fin m → Bˣ := fun i => ⟨κ i, κ' i, (hκ i).1, (hκ i).2⟩
  have hS : ∀ (x y : Fin m → B),
      (∀ i j : Fin m, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
        x i ^ 2 * x j - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹) • (x i * x j * x i) +
          x j * x i ^ 2 = 0) →
      (∀ i j : Fin m, i ≠ j → ¬((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) → x i * x j = x j * x i) →
      ∀ i j : Fin m, i ≠ j → qSerre (RatFunc ℚ) (genericParameter ℚ ^ (CartanDatum.typeA m).d i)
        ((CartanDatum.typeA m).serreExp i j) (x i) (x j) = 0 := by
    intro x y h2 h1 i j hij
    have hd : (CartanDatum.typeA m).d i = 1 := rfl
    by_cases h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [serreExp_of_adjacent h, qSerre_exp_two, hd, pow_one]
      simpa using h2 i j h
    · rw [serreExp_of_far hij h, qSerre_exp_one]
      exact sub_eq_zero.mpr (h1 i j hij h)
  let φ : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[RatFunc ℚ] B :=
    Uq.liftRootLattice e f κu (fun i j => Units.ext (hκκ i j))
      (fun i j => by
        rw [val_genericParameter_pow_d_zpow, cartan_apply]
        exact hκe i j)
      (fun i j => by
        rw [val_genericParameter_pow_d_zpow, cartan_apply]
        exact hκf i j)
      (fun i => by
        rw [val_genericParameter_pow_d_sub_inv]
        have h := hef i i
        rw [if_pos rfl] at h
        exact h)
      (fun i j hij => by
        have h := hef i j
        rw [if_neg hij] at h
        exact sub_eq_zero.mp h)
      (hS e e hse hce) (hS f f hsf hcf)
  have hφK : ∀ i, φ (K i) = κ i := fun i =>
    Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i
  have hinv : ∀ (ψ : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[RatFunc ℚ] B),
      (∀ i, ψ (K i) = κ i) → ∀ i, ψ (Kinv i) = κ' i := by
    intro ψ hψ i
    have h1 : ψ (Kinv i) * κ i = 1 := by
      rw [← hψ i, ← map_mul, Uq.K_neg_mul_K, map_one]
    calc ψ (Kinv i) = ψ (Kinv i) * (κ i * κ' i) := by
          rw [(hκ i).1, mul_one]
      _ = κ' i := by rw [← mul_assoc, h1, one_mul]
  refine ⟨φ, ⟨fun i => Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i,
    fun i => Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i, hφK, hinv φ hφK⟩, ?_⟩
  rintro ψ ⟨hE, hF, hK, -⟩
  refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · rw [hE]
    exact (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i).symm
  · rw [hF]
    exact (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i).symm
  · rw [hK]
    exact (hφK i).symm

end Universal

/-- The algebra is generated by the `E_i`, `F_i`, `K_i` and `K_i⁻¹`. -/
theorem adjoin_generators :
    Algebra.adjoin (RatFunc ℚ) (Set.range E ∪ Set.range F ∪
      Set.range (fun i : Fin m => K i) ∪
      Set.range (fun i : Fin m => Kinv i)) = ⊤ :=
  Uq.adjoin_rootLattice_generators

/-- `q_i - q_i⁻¹ ≠ 0` over `ℚ(q)`. -/
theorem val_pow_d_sub_inv_ne_zero (i : Fin m) :
    ((genericParameter ℚ ^ (CartanDatum.typeA m).d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((genericParameter ℚ ^ (CartanDatum.typeA m).d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ≠ 0 := by
  rw [val_genericParameter_pow_d_sub_inv]
  simpa using val_sub_val_inv_ne_zero (genericParameter ℚ) ratFuncX_zpow_eq_one

/-- A simple root is not its own negative. -/
theorem root_ne_neg_root (i : Fin m) :
    (RootDatum.rootLattice (CartanDatum.typeA m)).root i ≠
      -(RootDatum.rootLattice (CartanDatum.typeA m)).root i := by
  intro h
  have h1 := DFunLike.congr_fun h i
  have h2 : (RootDatum.rootLattice (CartanDatum.typeA m)).root i = single i 1 := rfl
  rw [h2, Finsupp.neg_apply, single_eq_same] at h1
  omega

/-- `E_i ≠ 0`. -/
theorem E_ne_zero (i : Fin m) : E i ≠ 0 :=
  Uq.E_ne_zero_of_root_ne_neg _ _ _ i (val_pow_d_sub_inv_ne_zero i) (root_ne_neg_root i)

/-- `F_i ≠ 0`. -/
theorem F_ne_zero (i : Fin m) : F i ≠ 0 :=
  Uq.F_ne_zero_of_root_ne_neg _ _ _ i (val_pow_d_sub_inv_ne_zero i) (root_ne_neg_root i)

/-- `E_i` and `F_i` do not commute. -/
theorem E_mul_F_ne (i : Fin m) : E i * F i ≠ F i * E i :=
  Uq.E_mul_F_ne _ _ _ i (val_pow_d_sub_inv_ne_zero i) (root_ne_neg_root i)

/-- `K_i` has infinite order: no positive power of it is `1`. -/
theorem K_single_pow_ne_one (i : Fin m) {a : ℕ} (ha : a ≠ 0) : K i ^ a ≠ 1 := by
  rw [← Uq.K_nsmul, ← Uq.K_zero (k := RatFunc ℚ) (q := genericParameter ℚ)
    (R := RootDatum.rootLattice (CartanDatum.typeA m))]
  intro h
  have h1 := DFunLike.congr_fun (Uq.K_injective _ _ _ h) i
  rw [Finsupp.smul_apply, single_eq_same, Finsupp.zero_apply] at h1
  simp at h1
  exact ha h1

/-- `K_i ≠ K_i⁻¹`. -/
theorem K_single_ne_K_neg (i : Fin m) : K i ≠ Kinv i := fun h =>
  root_ne_neg_root i (Uq.K_injective _ _ _ h)

/-- The exponent in `K_i E_j K_i⁻¹ = q ^ (i · j) E_j` is determined: a scalar `c` with
`K_i E_j K_i⁻¹ = c E_j` is `q ^ (i · j)`. -/
theorem eq_zpow_of_K_mul_E_mul_K_neg (i j : Fin m) (c : RatFunc ℚ)
    (h : K i * E j * Kinv i = c • E j) :
    c = RatFunc.X ^
      (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) := by
  rw [K_mul_E_mul_K_neg] at h
  have h1 : ((RatFunc.X : RatFunc ℚ) ^
      (if i = j then 2 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0 : ℤ) - c) •
        E j = 0 := by
    rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h1 with h2 | h2
  · exact (sub_eq_zero.mp h2).symm
  · exact absurd h2 (E_ne_zero j)

section Vector

/-- The vector representation of the quantum group of type `A_m` over `ℚ(q)` on `ℚ(q)^(m+1)`:
`E_i ↦ e_(i, i+1)`, `F_i ↦ e_(i+1, i)`, and `K_i` to the diagonal matrix with `q` in place `i`,
`q⁻¹` in place `i + 1` and `1` elsewhere. -/
theorem exists_algHom_vector :
    ∃ φ : Uq (RatFunc ℚ) (genericParameter ℚ)
        (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[RatFunc ℚ]
          Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ),
      (∀ i, φ (E i) = Matrix.single i.castSucc i.succ 1) ∧
      (∀ i, φ (F i) = Matrix.single i.succ i.castSucc 1) ∧
      (∀ i, φ (K i) = Matrix.diagonal fun a =>
        if a = i.castSucc then RatFunc.X else if a = i.succ then RatFunc.X⁻¹ else 1) ∧
      ∀ i, φ (Kinv i) = Matrix.diagonal fun a =>
        if a = i.castSucc then RatFunc.X⁻¹ else if a = i.succ then RatFunc.X else 1 := by
  obtain ⟨φ, ⟨hE, hF, hK, hK'⟩, -⟩ := existsUnique_algHom (m := m) SlnVector.E SlnVector.F
    SlnVector.K SlnVector.Kinv SlnVector.K_mul_Kinv SlnVector.K_mul_K_comm
    SlnVector.K_mul_E_mul_Kinv SlnVector.K_mul_F_mul_Kinv SlnVector.E_mul_F_sub
    (fun i j _ => by
      rw [SlnVector.E_sq, SlnVector.E_mul_E_mul_E, zero_mul, mul_zero, smul_zero, sub_zero,
        add_zero])
    (fun i j _ => by
      rw [SlnVector.F_sq, SlnVector.F_mul_F_mul_F, zero_mul, mul_zero, smul_zero, sub_zero,
        add_zero])
    (fun i j _ h => by
      rw [SlnVector.E_mul_E_of_not (fun h' => h (Or.inl h')),
        SlnVector.E_mul_E_of_not (fun h' => h (Or.inr h'))])
    (fun i j _ h => by
      rw [SlnVector.F_mul_F_of_not (fun h' => h (Or.inr h')),
        SlnVector.F_mul_F_of_not (fun h' => h (Or.inl h'))])
  refine ⟨φ, hE, hF, hK, fun i => ?_⟩
  rw [hK', SlnVector.Kinv]
  congr 1
  funext a
  unfold SlnVector.kEntry
  split_ifs <;> simp

/-- In the quantum group of type `A_m` over `ℚ(q)` the generators `E_i`, `E_j` of neighbours do
not commute. -/
theorem E_mul_E_ne_of_adjacent {i j : Fin m} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    E i * E j ≠ E j * E i := by
  obtain ⟨φ, hE, -, -, -⟩ := exists_algHom_vector (m := m)
  have key : ∀ a b : Fin m, (a : ℕ) + 1 = b → E a * E b ≠ E b * E a := by
    intro a b hab h0
    have h1 := congrArg φ h0
    rw [map_mul, map_mul, hE, hE] at h1
    have h2 : (SlnVector.E a * SlnVector.E b : Matrix (Fin (m + 1)) (Fin (m + 1)) (RatFunc ℚ)) =
        SlnVector.E b * SlnVector.E a := h1
    rw [SlnVector.E_mul_E_succ hab, SlnVector.E_mul_E_of_not (by omega)] at h2
    have h3 := congrFun (congrFun h2 a.castSucc) b.succ
    rw [Matrix.single_apply_same] at h3
    exact one_ne_zero h3
  rcases h with h | h
  · exact key i j h
  · exact (key j i h).symm

end Vector

/-- Without nodes the algebra is the ground field `ℚ(q)`. -/
theorem algebraMap_bijective_of_eq_zero (hm : m = 0) :
    Function.Bijective (algebraMap (RatFunc ℚ)
      (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice (CartanDatum.typeA m)))) := by
  subst hm
  have : Nontrivial (Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice (CartanDatum.typeA 0))) :=
    ⟨⟨_, 0, Uq.K_ne_zero _ _ _ 0⟩⟩
  refine ⟨(algebraMap (RatFunc ℚ) _).injective, ?_⟩
  intro x
  refine Uq.induction_on (P := fun x => ∃ a, algebraMap (RatFunc ℚ) _ a = x) x
    (fun r => ⟨r, rfl⟩) (fun i => i.elim0) (fun i => i.elim0)
    (fun μ => ⟨1, ?_⟩) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
  · rw [map_one, Subsingleton.elim μ 0, Uq.K_zero]
  · obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  · obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

end UqTypeA

end QuantumGroup
