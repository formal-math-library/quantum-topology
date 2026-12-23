/-
Real Clifford algebras on at most three generators of equal square `±1` are super division
algebras: every nonzero even or odd element is a unit. On four or more generators they are not.
-/
import Canon.Lemmas.CliffordAlgebra.Injective
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Small real Clifford algebras are super division algebras

For the form `ε (x₁² + … + xₙ²)` on `ℝⁿ` with `ε = ±1` and `n ≤ 3`, the even part of the Clifford
algebra is the image of `ℝ`, `ℂ` or the quaternions, and the odd part is a generator times the
even part.  So every nonzero homogeneous element is invertible.  For `n ≥ 4` the even element
`1 + e₁ e₂ e₃ e₄` is a zero divisor.

* `CliffordAlgebra.isUnit_of_mem_evenOdd_zero_of_range`: if the products `ι m₁ * ι m₂` lie in
  the image of a division algebra, every nonzero even element is a unit.
* `CliffordAlgebra.isUnit_of_mem_evenOdd_one`: with an odd unit, the nonzero odd elements are
  units as soon as the nonzero even ones are.
* `CliffordAlgebra.isUnit_of_mem_evenOdd_weightedSumSquares`: the statement for `n ≤ 3`.
* `CliffordAlgebra.exists_not_isUnit_of_four_le`: a nonzero even element that is not a unit, for
  `n ≥ 4`.
* `CliffordAlgebra.exists_algEquiv_complex`: for `n = 1` and `ε = -1` the algebra is `ℂ`.
-/

open scoped Quaternion

namespace CliffordAlgebra

section General

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

/-- If all products `ι m₁ * ι m₂` lie in a subalgebra, so does every even element. -/
theorem mem_of_mem_evenOdd_zero {S : Subalgebra ℝ (CliffordAlgebra Q)}
    (h : ∀ m₁ m₂ : M, ι Q m₁ * ι Q m₂ ∈ S) {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) :
    x ∈ S := by
  induction x, hx using even_induction with
  | algebraMap r => exact S.algebraMap_mem r
  | add x y _ _ ihx ihy => exact S.add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih => exact S.mul_mem (h m₁ m₂) ih

/-- If all products `ι m₁ * ι m₂` lie in the image of a division algebra, every nonzero even
element of the Clifford algebra is a unit. -/
theorem isUnit_of_mem_evenOdd_zero_of_range {D : Type*} [DivisionRing D] [Algebra ℝ D]
    (φ : D →ₐ[ℝ] CliffordAlgebra Q) (h : ∀ m₁ m₂ : M, ι Q m₁ * ι Q m₂ ∈ φ.range)
    {x : CliffordAlgebra Q} (hx : x ∈ evenOdd Q 0) (hx0 : x ≠ 0) : IsUnit x := by
  obtain ⟨q, rfl⟩ := mem_of_mem_evenOdd_zero h hx
  exact (isUnit_iff_ne_zero.2 fun h0 => hx0 (by rw [h0, map_zero])).map φ

/-- With an odd unit `u`, the nonzero odd elements are units as soon as the nonzero even elements
are: `u * x` is even. -/
theorem isUnit_of_mem_evenOdd_one {u : CliffordAlgebra Q} (hu : u ∈ evenOdd Q 1)
    (hu' : IsUnit u) (h : ∀ x ∈ evenOdd Q 0, x ≠ 0 → IsUnit x) {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 1) (hx0 : x ≠ 0) : IsUnit x := by
  obtain ⟨v, rfl⟩ := hu'
  have h1 : (v : CliffordAlgebra Q) * x ∈ evenOdd Q 0 := by
    have := SetLike.mul_mem_graded hu hx
    rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at this
  have h2 : (v : CliffordAlgebra Q) * x ≠ 0 := fun h0 => hx0 (by
    rw [← one_mul x, ← v.inv_mul, mul_assoc, h0, mul_zero])
  have h3 : x = ((v⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * (v * x) := by
    rw [← mul_assoc, v.inv_mul, one_mul]
  rw [h3]
  exact (v⁻¹).isUnit.mul (h _ h1 h2)

/-- The Clifford algebra of the zero module has no nonzero odd element. -/
theorem eq_zero_of_mem_evenOdd_one_of_subsingleton [Subsingleton M] {x : CliffordAlgebra Q}
    (hx : x ∈ evenOdd Q 1) : x = 0 := by
  induction x, hx using odd_induction with
  | ι v => rw [Subsingleton.elim v 0, map_zero]
  | add x y _ _ ihx ihy => rw [ihx, ihy, add_zero]
  | ι_mul_ι_mul m₁ m₂ x _ ih => rw [ih, mul_zero]

end General

section Weighted

variable {n : ℕ} {ε : ℝ}

/-- The form `ε (x₁² + … + xₙ²)` takes the value `ε` on each basis vector. -/
theorem weightedSumSquares_single (a : Fin n) :
    QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => ε) (Pi.single a 1) = ε := by
  rw [QuadraticMap.weightedSumSquares_apply,
    Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
  simp

/-- Each generator of the Clifford algebra of `ε (x₁² + … + xₙ²)` has square `ε`. -/
theorem ι_single_mul_self (a : Fin n) :
    ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) *
        ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) =
      algebraMap ℝ _ ε := by
  rw [ι_sq_scalar, weightedSumSquares_single]

/-- Distinct generators of the Clifford algebra of `ε (x₁² + … + xₙ²)` anticommute. -/
theorem ι_single_mul_ι_single_of_ne {a b : Fin n} (hab : a ≠ b) :
    ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) *
        ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single b 1) =
      -(ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single b 1) *
        ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1)) := by
  have hp : QuadraticMap.polar (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
      (Pi.single a 1) (Pi.single b 1) = 0 := by
    simp only [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Pi.add_apply,
      smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne i a with rfl | hia
    · rw [Pi.single_eq_of_ne hab]
      ring
    · rw [Pi.single_eq_of_ne hia]
      ring
  have h := ι_mul_ι_add_swap (Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
    (Pi.single a 1) (Pi.single b 1)
  rw [hp, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- A subalgebra that contains the products of two generators contains all products
`ι m₁ * ι m₂`. -/
theorem ι_mul_ι_mem_of_single
    {S : Subalgebra ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε))}
    (h : ∀ a b : Fin n,
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) *
        ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single b 1) ∈ S)
    (m₁ m₂ : Fin n → ℝ) :
    ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) m₁ *
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) m₂ ∈ S := by
  have e : ∀ m : Fin n → ℝ, ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) m =
      ∑ a, m a • ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) :=
    fun m => by
      conv_lhs => rw [← Finset.univ_sum_single m]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e m₁, e m₂, Finset.sum_mul_sum]
  refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
  rw [smul_mul_smul_comm]
  exact S.smul_mem (h a b) _

/-- A subalgebra that contains the products `e_a e_b` of two generators with `a < b` contains
all products `ι m₁ * ι m₂`. -/
theorem ι_mul_ι_mem_of_single_lt
    {S : Subalgebra ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε))}
    (h : ∀ a b : Fin n, a < b →
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) *
        ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single b 1) ∈ S)
    (m₁ m₂ : Fin n → ℝ) :
    ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) m₁ *
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) m₂ ∈ S := by
  refine ι_mul_ι_mem_of_single (fun a b => ?_) m₁ m₂
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact h a b hab
  · rw [ι_single_mul_self]
    exact S.algebraMap_mem ε
  · rw [ι_single_mul_ι_single_of_ne hab.ne']
    exact S.neg_mem (h b a hab)

/-- For `n ≤ 1` every nonzero even element of the Clifford algebra of `ε (x₁² + … + xₙ²)` is a
unit: the even part is `ℝ`. -/
theorem isUnit_of_mem_evenOdd_zero_of_le_one (hn : n ≤ 1)
    {x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)}
    (hx : x ∈ evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) 0) (hx0 : x ≠ 0) :
    IsUnit x :=
  isUnit_of_mem_evenOdd_zero_of_range (Algebra.ofId ℝ _)
    (ι_mul_ι_mem_of_single_lt fun a b hab => absurd hab (by omega)) hx hx0

/-- For `ε = ±1` the product of two distinct generators has square `-1`. -/
theorem ι_single_mul_ι_single_mul_self (hε : ε * ε = 1) {a b : Fin n} (hab : a ≠ b) :
    ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) *
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single b 1) *
      (ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single a 1) *
        ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) (Pi.single b 1)) = -1 := by
  rw [mul_assoc, ← mul_assoc _ _ (ι _ (Pi.single b 1)), ι_single_mul_ι_single_of_ne hab.symm,
    neg_mul, mul_neg, mul_assoc, ι_single_mul_self, ← mul_assoc, ι_single_mul_self, ← map_mul,
    hε, map_one]

/-- For `n = 2` and `ε = ±1` every nonzero even element of the Clifford algebra of
`ε (x₁² + x₂²)` is a unit: the even part is the image of `ℂ`, with `i ↦ e₁ e₂`. -/
theorem isUnit_of_mem_evenOdd_zero_two (hε : ε * ε = 1)
    {x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 2 => ε)}
    (hx : x ∈ evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 2 => ε) 0) (hx0 : x ≠ 0) :
    IsUnit x := by
  have hI := ι_single_mul_ι_single_mul_self hε (show (0 : Fin 2) ≠ 1 by decide)
  refine isUnit_of_mem_evenOdd_zero_of_range (Complex.lift ⟨_, hI⟩)
    (ι_mul_ι_mem_of_single_lt fun a b hab => ?_) hx hx0
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
  exact ⟨Complex.I, Complex.liftAux_apply_I _ hI⟩

/-- For `ε = ±1` the products `e₁ e₂` and `e₂ e₃` of generators of the Clifford algebra of
`ε (x₁² + x₂² + x₃²)` are the units `i` and `j` of a copy of the quaternions. -/
def quaternionBasis (hε : ε * ε = 1) :
    QuaternionAlgebra.Basis
      (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 3 => ε)) (-1 : ℝ) 0 (-1) where
  i := ι _ (Pi.single 0 1) * ι _ (Pi.single 1 1)
  j := ι _ (Pi.single 1 1) * ι _ (Pi.single 2 1)
  k := ι _ (Pi.single 0 1) * ι _ (Pi.single 1 1) * (ι _ (Pi.single 1 1) * ι _ (Pi.single 2 1))
  i_mul_i := by
    rw [ι_single_mul_ι_single_mul_self hε (by decide), zero_smul, add_zero, neg_smul, one_smul]
  j_mul_j := by
    rw [ι_single_mul_ι_single_mul_self hε (by decide), neg_smul, one_smul]
  i_mul_j := rfl
  j_mul_i := by
    rw [zero_smul, zero_sub, mul_assoc, ← mul_assoc (ι _ (Pi.single 2 1)),
      ι_single_mul_ι_single_of_ne (show (2 : Fin 3) ≠ 0 by decide), neg_mul, mul_neg,
      mul_assoc, ← mul_assoc (ι _ (Pi.single 1 1)) (ι _ (Pi.single 0 1)),
      ι_single_mul_ι_single_of_ne (show (1 : Fin 3) ≠ 0 by decide), neg_mul, neg_neg,
      mul_assoc (ι _ (Pi.single 0 1)) (ι _ (Pi.single 1 1)),
      ι_single_mul_ι_single_of_ne (show (2 : Fin 3) ≠ 1 by decide), mul_neg, mul_neg,
      ← mul_assoc (ι _ (Pi.single 0 1))]

/-- For `n = 3` and `ε = ±1` every nonzero even element of the Clifford algebra of
`ε (x₁² + x₂² + x₃²)` is a unit: the even part is the image of the quaternions, with
`i ↦ e₁ e₂` and `j ↦ e₂ e₃`. -/
theorem isUnit_of_mem_evenOdd_zero_three (hε : ε * ε = 1)
    {x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 3 => ε)}
    (hx : x ∈ evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 3 => ε) 0) (hx0 : x ≠ 0) :
    IsUnit x := by
  refine isUnit_of_mem_evenOdd_zero_of_range (D := ℍ[ℝ]) (quaternionBasis hε).liftHom
    (ι_mul_ι_mem_of_single_lt fun a b hab => ?_) hx hx0
  have hab' : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by omega
  rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨⟨0, 1, 0, 0⟩, ?_⟩
    change (quaternionBasis hε).lift _ = _
    simp [QuaternionAlgebra.Basis.lift, quaternionBasis]
  · refine ⟨⟨0, 0, 1, 0⟩, ?_⟩
    change (quaternionBasis hε).lift _ = _
    simp [QuaternionAlgebra.Basis.lift, quaternionBasis]
  · refine ⟨⟨0, 0, 0, ε⟩, ?_⟩
    have hk : (quaternionBasis hε).k = ε • (ι _ (Pi.single 0 1) * ι _ (Pi.single 2 1)) := by
      change ι _ (Pi.single 0 1) * ι _ (Pi.single 1 1) *
        (ι _ (Pi.single 1 1) * ι _ (Pi.single 2 1)) = _
      rw [mul_assoc, ← mul_assoc (ι _ (Pi.single 1 1)), ι_single_mul_self, ← Algebra.smul_def,
        mul_smul_comm]
    change (quaternionBasis hε).lift _ = _
    simp only [QuaternionAlgebra.Basis.lift, map_zero, zero_smul, add_zero, zero_add, hk,
      smul_smul, hε, one_smul]

/-- For `n ≤ 3` and `ε = ±1` the real Clifford algebra of the form `ε (x₁² + … + xₙ²)`, graded by
its even and odd parts, is a super division algebra: every nonzero even or odd element is a
unit. -/
theorem isUnit_of_mem_evenOdd_weightedSumSquares (hn : n ≤ 3) (hε : n ≠ 0 → ε * ε = 1)
    (i : ZMod 2) {x : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)}
    (hx : x ∈ evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) i) (hx0 : x ≠ 0) :
    IsUnit x := by
  have even : ∀ y ∈ evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) 0,
      y ≠ 0 → IsUnit y := by
    intro y hy hy0
    interval_cases n
    · exact isUnit_of_mem_evenOdd_zero_of_le_one (by norm_num) hy hy0
    · exact isUnit_of_mem_evenOdd_zero_of_le_one le_rfl hy hy0
    · exact isUnit_of_mem_evenOdd_zero_two (hε (by norm_num)) hy hy0
    · exact isUnit_of_mem_evenOdd_zero_three (hε (by norm_num)) hy hy0
  have h01 : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  rcases h01 i with rfl | rfl
  · exact even x hx hx0
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd (eq_zero_of_mem_evenOdd_one_of_subsingleton hx) hx0
    · have hε' := hε hpos.ne'
      have h1 : ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
            (Pi.single (⟨0, hpos⟩ : Fin n) 1) *
          ε • ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
            (Pi.single (⟨0, hpos⟩ : Fin n) 1) = 1 := by
        rw [mul_smul_comm, ι_single_mul_self, Algebra.smul_def, ← map_mul, hε', map_one]
      have h2 : ε • ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
            (Pi.single (⟨0, hpos⟩ : Fin n) 1) *
          ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
            (Pi.single (⟨0, hpos⟩ : Fin n) 1) = 1 := by
        rw [smul_mul_assoc, ι_single_mul_self, Algebra.smul_def, ← map_mul, hε', map_one]
      exact isUnit_of_mem_evenOdd_one (ι_mem_evenOdd_one _ _) ⟨⟨_, _, h1, h2⟩, rfl⟩ even hx hx0

/-- In a ring where `a + a = 0` forces `a = 0`, if `η` has square `1` and anticommutes with a
nonzero element, then `1 + η` is neither zero nor a unit: `(1 + η) (1 - η) = 0` and `η ≠ ±1`. -/
theorem one_add_ne_zero_and_not_isUnit {A : Type*} [Ring A] (h2 : ∀ a : A, a + a = 0 → a = 0)
    {η e : A} (hη : η * η = 1) (he : e ≠ 0) (hanti : e * η = -(η * e)) :
    1 + η ≠ 0 ∧ ¬ IsUnit (1 + η) := by
  refine ⟨fun h => he (h2 e ?_), fun h => he (h2 e ?_)⟩
  · have h1 : η = -1 := eq_neg_of_add_eq_zero_right h
    rw [h1, mul_neg, mul_one, neg_mul, one_mul, neg_neg] at hanti
    nth_rewrite 1 [← hanti]
    exact neg_add_cancel e
  · have h0 : (1 + η) * (1 - η) = 0 := by
      rw [mul_sub, mul_one, add_mul, one_mul, hη]
      abel
    have h1 : η = 1 := (sub_eq_zero.1 (h.mul_right_eq_zero.1 h0)).symm
    rw [h1, mul_one, one_mul] at hanti
    nth_rewrite 2 [hanti]
    exact add_neg_cancel e

/-- For `n ≥ 4` and `ε = ±1` the real Clifford algebra of the form `ε (x₁² + … + xₙ²)` is not a
super division algebra: `η = e₁ e₂ e₃ e₄` has square `1` and anticommutes with `e₁`, so the even
element `1 + η` is neither zero nor a unit. -/
theorem exists_not_isUnit_of_four_le (hn : 4 ≤ n) (hε : ε * ε = 1) :
    ∃ x ∈ evenOdd (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) 0,
      x ≠ 0 ∧ ¬ IsUnit x := by
  have hsw : ∀ {a b : Fin n}, a ≠ b →
      ∀ z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε),
        ι _ (Pi.single a 1) * (ι _ (Pi.single b 1) * z) =
          -(ι _ (Pi.single b 1) * (ι _ (Pi.single a 1) * z)) := fun hab z => by
    rw [← mul_assoc, ι_single_mul_ι_single_of_ne hab, neg_mul, mul_assoc]
  have h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have h20 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have h30 : (⟨3, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have h21 : (⟨2, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h31 : (⟨3, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h32 : (⟨3, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  refine ⟨1 + ι _ (Pi.single (⟨0, by omega⟩ : Fin n) 1) * ι _ (Pi.single ⟨1, by omega⟩ 1) *
      (ι _ (Pi.single ⟨2, by omega⟩ 1) * ι _ (Pi.single ⟨3, by omega⟩ 1)), ?_, ?_⟩
  · refine Submodule.add_mem _ SetLike.GradedOne.one_mem ?_
    have := SetLike.mul_mem_graded
      (ι_mul_ι_mem_evenOdd_zero (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
        (Pi.single (⟨0, by omega⟩ : Fin n) 1) (Pi.single ⟨1, by omega⟩ 1))
      (ι_mul_ι_mem_evenOdd_zero (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε)
        (Pi.single (⟨2, by omega⟩ : Fin n) 1) (Pi.single ⟨3, by omega⟩ 1))
    rwa [zero_add] at this
  · refine one_add_ne_zero_and_not_isUnit (fun a ha => ?_) (e := ι _ (Pi.single ⟨0, by omega⟩ 1))
      ?_ ?_ ?_
    · rw [← two_smul ℝ a] at ha
      exact (smul_eq_zero.1 ha).resolve_left two_ne_zero
    · simp only [mul_assoc, hsw h10, hsw h20, hsw h30, hsw h21, hsw h31, hsw h32,
        ι_single_mul_self, mul_neg, neg_neg, mul_smul_comm, smul_smul, hε, one_smul,
        Algebra.algebraMap_eq_smul_one, mul_one]
    · exact fun h => one_ne_zero (α := ℝ) (by
        simpa using congrFun (ι_injective_of_invertible_two _ (h.trans (map_zero _).symm))
          ⟨0, by omega⟩)
    · simp only [mul_assoc, hsw h10, hsw h20, ι_single_mul_ι_single_of_ne h30, mul_neg, neg_neg]

/-- The Clifford algebra on one generator of square `-1` is `ℂ`, the generator going to `i`. -/
theorem exists_algEquiv_complex (hn : n = 1) (hε : ε = -1) :
    ∃ φ : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => ε) ≃ₐ[ℝ] ℂ,
      ∀ a : Fin n, φ (ι _ (Pi.single a 1)) = Complex.I := by
  subst hn hε
  have hI : ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (-1 : ℝ)) (Pi.single 0 1) *
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (-1 : ℝ)) (Pi.single 0 1) = -1 := by
    rw [ι_single_mul_self, map_neg, map_one]
  let f : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (-1 : ℝ)) →ₐ[ℝ] ℂ :=
    lift _ ⟨(LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).smulRight Complex.I, fun v => by
      rw [LinearMap.smulRight_apply, LinearMap.proj_apply, smul_mul_smul_comm, Complex.I_mul_I,
        QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, Algebra.algebraMap_eq_smul_one]
      simp⟩
  have hf : f (ι _ (Pi.single 0 1)) = Complex.I := by
    rw [lift_ι_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.single_eq_same,
      one_smul]
  have hl : Complex.lift ⟨_, hI⟩ Complex.I =
      ι (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (-1 : ℝ)) (Pi.single 0 1) :=
    Complex.liftAux_apply_I _ hI
  refine ⟨AlgEquiv.ofAlgHom f (Complex.lift ⟨_, hI⟩) ?_ ?_, fun a => ?_⟩
  · refine Complex.algHom_ext ?_
    rw [AlgHom.comp_apply, hl, hf, AlgHom.id_apply]
  · refine hom_ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
    obtain rfl : a = 0 := Subsingleton.elim _ _
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      LinearMap.single_apply, AlgHom.id_apply]
    rw [hf, hl]
  · obtain rfl : a = 0 := Subsingleton.elim _ _
    exact hf

end Weighted

end CliffordAlgebra
