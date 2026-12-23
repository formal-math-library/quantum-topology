/-
The defining representation of the quantum group of type A.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.CartanDatum
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.IntervalCases

/-!
# The defining representation of the quantum group of type `A_n`

On `k^(n+1)` the element `E i` sends `e_(i+1)` to `e_i`, `F i` sends `e_i` to `e_(i+1)`, and
`K μ` multiplies `e_a` by `s ^ χ a μ`, where the exponents `χ` are additive in `μ` and `q = s ^ D`;
`D` is the denominator needed to pair `μ` with the weights of the defining representation.

For the weight lattice one can take `D = n + 1` and `χ = TypeAVector.weightExp`.
-/

namespace QuantumGroup

namespace TypeAVector

variable {k : Type*} [Field k] {n : ℕ}

/-- The matrix of `E i`. -/
def E (k : Type*) [Field k] (i : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.single i.castSucc i.succ 1

/-- The matrix of `F i`. -/
def F (k : Type*) [Field k] (i : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.single i.succ i.castSucc 1

/-- The diagonal matrix with entries `s ^ e a`. -/
def torus (s : kˣ) (e : Fin (n + 1) → ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.diagonal fun a => ((s ^ e a : kˣ) : k)

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum (CartanDatum.typeA n) Λ)

/-- Exponents `χ` that extend the pairing of `R` to the weights of the defining representation,
at the denominator `D`: neighbouring weights differ by a simple root, and the values on the simple
roots are those of `ε_a`. -/
def IsWeightExp (D : ℤ) (χ : Fin (n + 1) → Λ →+ ℤ) : Prop :=
  (∀ i μ, χ i.castSucc μ - χ i.succ μ = D * R.pairing i μ) ∧
    ∀ a i, χ a (R.root i) =
      D * ((if a = i.castSucc then 1 else 0) - if a = i.succ then 1 else 0)

variable {R} {D : ℤ} {χ : Fin (n + 1) → Λ →+ ℤ}

/-- The torus commutes past a matrix unit up to the ratio of its entries. -/
theorem torus_mul_single (s : kˣ) (e : Fin (n + 1) → ℤ) (a b : Fin (n + 1)) :
    torus s e * Matrix.single a b (1 : k) =
      ((s ^ (e a - e b) : kˣ) : k) • (Matrix.single a b (1 : k) * torus s e) := by
  ext x y
  simp only [torus, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
    Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [mul_one, one_mul, ← Units.val_mul, ← zpow_add, sub_add_cancel]
  · simp

/-- In type `A` the Serre exponent is `2` for neighbours and `1` otherwise. -/
theorem serreExp_typeA {i j : Fin n} (h : i ≠ j) :
    (CartanDatum.typeA n).serreExp i j =
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then 2 else 1 := by
  simp only [CartanDatum.serreExp, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A,
    Matrix.of_apply, if_neg h]
  split_ifs <;> rfl

/-- The quantum Serre element of exponent `2` vanishes if `x² = 0` and `x y x = 0`, that of
exponent `1` if `x y = 0` and `y x = 0`. -/
theorem qSerre_eq_zero {A : Type*} [Ring A] [Algebra k A] (v : kˣ) (x y : A) :
    ((x * x = 0 ∧ x * y * x = 0) → qSerre k v 2 x y = 0) ∧
      ((x * y = 0 ∧ y * x = 0) → qSerre k v 1 x y = 0) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : l < 3 := Finset.mem_range.mp hl
    interval_cases l
    · simp [pow_two, h₁]
    · simp [h₂]
    · simp [pow_two, h₁]
  · rintro ⟨h₁, h₂⟩
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : l < 2 := Finset.mem_range.mp hl
    interval_cases l <;> simp [h₁, h₂]

variable (s q : kˣ)

/-- The defining representation. -/
noncomputable def rep (hs : q = s ^ D) (hq : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0)
    (hχ : IsWeightExp R D χ) : Uq k q R →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Uq.lift (E k) (F k) (fun μ => torus s fun a => χ a μ)
    (by ext a b; simp [torus, Matrix.diagonal_apply, Matrix.one_apply])
    (fun μ ν => by
      simp only [torus, Matrix.diagonal_mul_diagonal, ← Units.val_mul, ← zpow_add, map_add])
    (fun μ i => by
      rw [E, torus_mul_single, hχ.1, hs, ← zpow_mul])
    (fun μ i => by
      rw [F, torus_mul_single, ← neg_sub, hχ.1, hs, ← zpow_mul, mul_neg])
    (fun i => by
      have h1 : q ^ (CartanDatum.typeA n).d i = q := pow_one q
      rw [h1, E, F, Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one,
        eq_inv_smul_iff₀ hq]
      ext a b
      have hi : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
      rcases eq_or_ne a b with rfl | hab
      · simp only [torus, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
          Matrix.single_apply, map_neg, hχ.2, smul_eq_mul]
        by_cases ha : a = i.castSucc
        · subst ha
          simp [hs, hi, hi.symm]
        · by_cases hb : a = i.succ
          · subst hb
            simp [hs, hi, hi.symm]
          · simp [Ne.symm ha, Ne.symm hb, ha, hb]
      · have ha : ∀ c, ¬(c = a ∧ c = b) := fun c hc => hab (hc.1.symm.trans hc.2)
        simp [torus, hab, ha])
    (fun i j h => by
      rw [E, F, Matrix.single_mul_single_of_ne _ _ _ _ (by simpa using h),
        Matrix.single_mul_single_of_ne _ _ _ _ (by simpa using h.symm)])
    (fun i j h => by
      rw [serreExp_typeA h]
      split_ifs with hij
      · exact (qSerre_eq_zero _ _ _).1 ⟨Matrix.single_mul_single_of_ne _ _ _ _
          (Fin.castSucc_lt_succ).ne' _, by
          unfold E
          by_cases h' : i.succ = j.castSucc
          · rw [h', Matrix.single_mul_single_same,
              Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff] at h' ⊢; omega)]
          · rw [Matrix.single_mul_single_of_ne _ _ _ _ h', zero_mul]⟩
      · exact (qSerre_eq_zero _ _ _).2
          ⟨Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]; omega) _,
            Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]; omega) _⟩)
    (fun i j h => by
      rw [serreExp_typeA h]
      split_ifs with hij
      · exact (qSerre_eq_zero _ _ _).1 ⟨Matrix.single_mul_single_of_ne _ _ _ _
          (Fin.castSucc_lt_succ).ne _, by
          unfold F
          by_cases h' : i.castSucc = j.succ
          · rw [h', Matrix.single_mul_single_same,
              Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff] at h' ⊢; omega)]
          · rw [Matrix.single_mul_single_of_ne _ _ _ _ h', zero_mul]⟩
      · exact (qSerre_eq_zero _ _ _).2
          ⟨Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]; omega) _,
            Matrix.single_mul_single_of_ne _ _ _ _ (by simp [Fin.ext_iff]; omega) _⟩)

/-- The exponent of `s` by which `K μ`, `μ` in fundamental-weight coordinates, acts on `e_a`:
`(n + 1) (μ, ε_a)`. -/
def weightExp (a : Fin (n + 1)) : (Fin n → ℤ) →+ ℤ where
  toFun x := ∑ j, x j * ((if a.val ≤ j.val then (n : ℤ) + 1 else 0) - ((j.val : ℤ) + 1))
  map_zero' := by simp
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]

/-- A weighted column sum of the Cartan matrix of type `A` is a second difference, for weights
vanishing at both ends. -/
theorem sum_cartan_A_mul (g : ℕ → ℤ) (h0 : g 0 = 0) (h1 : g (n + 1) = 0) (i : Fin n) :
    ∑ j : Fin n, CartanMatrix.A n j i * g (j.val + 1) =
      2 * g (i.val + 1) - g i.val - g (i.val + 2) := by
  have e : ∀ j : Fin n, CartanMatrix.A n j i * g (j.val + 1) =
      (if j.val = i.val then 2 * g (i.val + 1) else 0) -
        (if j.val + 1 = i.val then g i.val else 0) -
        if i.val + 1 = j.val then g (i.val + 2) else 0 := fun j => by
    simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first
      | (simp_all; done)
      | (exfalso; omega)
      | (rw [show j.val + 1 = i.val + 2 by omega]; ring)
  simp only [e, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · simp [← Fin.ext_iff]
    · rcases Nat.eq_zero_or_pos i.val with h | h
      · simp [h, h0]
      · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
        · simp [Nat.sub_add_cancel h]
        · exact fun j _ hj => if_neg fun hh => hj (Fin.ext (by simp; omega))
        · simp
  · rcases (show i.val + 1 = n ∨ i.val + 1 < n by omega) with h | h
    · rw [show i.val + 2 = n + 1 by omega, h1]
      simp
    · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
      · simp
      · exact fun j _ hj => if_neg fun hh => hj (Fin.ext (by simp; omega))
      · simp

/-- `weightExp` gives the weights of the defining representation on the weight lattice. -/
theorem isWeightExp_weightExp :
    IsWeightExp (LatticeDatum.weightLattice (CartanDatum.typeA n)) ((n : ℤ) + 1) weightExp := by
  refine ⟨fun i x => ?_, fun a i => ?_⟩
  · simp only [weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LatticeDatum.weightLattice_pairing,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [CartanDatum.typeA, CartanDatum.ofSymm]
      ring
    · intro j _ hj
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
      · rw [if_neg (by omega), if_neg (by omega), sub_self]
      · rw [if_pos (by omega), if_pos (by omega), sub_self]
    · simp
  · let g : ℕ → ℤ := fun t => (if a.val < t then (n : ℤ) + 1 else 0) - t
    have key := sum_cartan_A_mul (n := n) g (by simp [g]) (by simp [g, a.isLt]) i
    simp only [weightExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LatticeDatum.weightLattice_root]
    have e : ∀ j : Fin n, (CartanDatum.typeA n).cartan j i *
        ((if a.val ≤ j.val then (n : ℤ) + 1 else 0) - ((j.val : ℤ) + 1)) =
          CartanMatrix.A n j i * g (j.val + 1) := fun j => by
      simp [g, CartanDatum.typeA, CartanDatum.ofSymm]
    rw [Finset.sum_congr rfl fun j _ => e j, key]
    simp only [g, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> push_cast <;> omega

end TypeAVector

end QuantumGroup
