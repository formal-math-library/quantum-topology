/-
Classes of the graded space of a weight filtration, as Laurent polynomials.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.WeightPiece
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The graded space of a weight filtration

A class of degree `n` of the associated graded of the weight filtration of `c` on `A / ann C` is
a Laurent polynomial `∑ x_y T ^ y` with `x_y` of weight at least `y`, modulo those with `x_y` of
weight at least `y + 1`.  The form of the graded space is the constant coefficient of the product.

* `HodgeRiemann.gradedClasses`, `HodgeRiemann.negligibleClasses`: the classes and those that
  vanish in the graded space.
* `HodgeRiemann.gradedDeg`: the form, with `HodgeRiemann.IsWeightDatum.mem_negligible` saying
  that it is perfect.
* `HodgeRiemann.IsGradedMultiplier`: Laurent polynomials that act on the graded space.
* `HodgeRiemann.IsGradedBasis`: finite families inducing a basis of the graded space.
-/

namespace HodgeRiemann

open AddMonoidAlgebra (single)

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The Laurent polynomials that represent classes of degree `n` of the graded space. -/
noncomputable def gradedClasses (L : LefschetzAlgebra A) (C c : A) (n : ℕ) :
    Submodule ℝ (AddMonoidAlgebra A ℤ) where
  carrier := {v | ∀ y, v.coeff y ∈ weightPiece L C c y n}
  zero_mem' y := by simp
  add_mem' hv hw y := by simpa using add_mem (hv y) (hw y)
  smul_mem' r v hv y := by simpa using Submodule.smul_mem _ r (hv y)

/-- The Laurent polynomials that represent zero in the graded space. -/
noncomputable def negligibleClasses (L : LefschetzAlgebra A) (C c : A) (n : ℕ) :
    Submodule ℝ (AddMonoidAlgebra A ℤ) where
  carrier := {v | ∀ y, v.coeff y ∈ weightPiece L C c (y + 1) n}
  zero_mem' y := by simp
  add_mem' hv hw y := by simpa using add_mem (hv y) (hw y)
  smul_mem' r v hv y := by simpa using Submodule.smul_mem _ r (hv y)

/-- The form of the graded space, on products. -/
noncomputable def gradedDeg (L : LefschetzAlgebra A) (C : A) :
    AddMonoidAlgebra A ℤ →ₗ[ℝ] ℝ where
  toFun P := L.deg (C * P.coeff 0)
  map_add' P Q := by simp [mul_add]
  map_smul' r P := by simp

/-- Multiplication by `M` keeps classes and negligible classes, raising the degree by `k`. -/
def IsGradedMultiplier (L : LefschetzAlgebra A) (C c : A) (k : ℕ) (M : AddMonoidAlgebra A ℤ) :
    Prop :=
  ∀ n v, (v ∈ gradedClasses L C c n → M * v ∈ gradedClasses L C c (k + n)) ∧
    (v ∈ negligibleClasses L C c n → M * v ∈ negligibleClasses L C c (k + n))

variable {L : LefschetzAlgebra A} {C c a x : A} {e k l n : ℕ} {i y : ℤ}
  {M N u v : AddMonoidAlgebra A ℤ}

@[simp]
theorem gradedDeg_apply (P : AddMonoidAlgebra A ℤ) :
    gradedDeg L C P = L.deg (C * P.coeff 0) :=
  rfl

omit [Algebra ℝ A] in
theorem coeff_single_mul' (i y : ℤ) (a : A) (v : AddMonoidAlgebra A ℤ) :
    (single i a * v).coeff y = a * v.coeff (y - i) := by
  rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

theorem single_mem_gradedClasses (hx : x ∈ weightPiece L C c y n) :
    single y x ∈ gradedClasses L C c n := fun y' => by
  by_cases h : y = y'
  · subst h
    simpa using hx
  · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' h]

theorem single_mem_negligibleClasses (hx : x ∈ weightPiece L C c (y + 1) n) :
    single y x ∈ negligibleClasses L C c n := fun y' => by
  by_cases h : y = y'
  · subst h
    simpa using hx
  · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne' h]

/-- A monomial that raises weights by its exponent acts on the graded space. -/
theorem single_isGradedMultiplier
    (h : ∀ n y, ∀ x ∈ weightPiece L C c y n, a * x ∈ weightPiece L C c (y + i) (k + n)) :
    IsGradedMultiplier L C c k (single i a) := fun n v => by
  refine ⟨fun hv y => ?_, fun hv y => ?_⟩
  · rw [coeff_single_mul']
    simpa using h n _ _ (hv (y - i))
  · rw [coeff_single_mul']
    simpa [show y - i + 1 + i = y + 1 by ring] using h n _ _ (hv (y - i))

/-- A monomial that raises weights by more than its exponent is zero on the graded space. -/
theorem single_mul_mem_negligibleClasses
    (h : ∀ y, ∀ x ∈ weightPiece L C c y n, a * x ∈ weightPiece L C c (y + i + 1) (k + n))
    (hv : v ∈ gradedClasses L C c n) : single i a * v ∈ negligibleClasses L C c (k + n) :=
  fun y => by
    rw [coeff_single_mul']
    simpa [show y - i + i + 1 = y + 1 by ring] using h _ _ (hv (y - i))

theorem single_zero_isGradedMultiplier (ha : a ∈ L.gr k) :
    IsGradedMultiplier L C c k (single 0 a) :=
  single_isGradedMultiplier fun _ _ x hx => by simpa using mul_mem_weightPiece ha hx

namespace IsGradedMultiplier

theorem add (hM : IsGradedMultiplier L C c k M) (hN : IsGradedMultiplier L C c k N) :
    IsGradedMultiplier L C c k (M + N) := fun n v => by
  constructor <;> intro hv <;> rw [add_mul]
  · exact add_mem ((hM n v).1 hv) ((hN n v).1 hv)
  · exact add_mem ((hM n v).2 hv) ((hN n v).2 hv)

theorem smul (r : ℝ) (hM : IsGradedMultiplier L C c k M) :
    IsGradedMultiplier L C c k (r • M) := fun n v => by
  constructor <;> intro hv <;> rw [smul_mul_assoc]
  · exact Submodule.smul_mem _ _ ((hM n v).1 hv)
  · exact Submodule.smul_mem _ _ ((hM n v).2 hv)

theorem mul (hM : IsGradedMultiplier L C c k M) (hN : IsGradedMultiplier L C c l N) :
    IsGradedMultiplier L C c (k + l) (M * N) := fun n v => by
  constructor <;> intro hv <;> rw [mul_assoc, Nat.add_assoc]
  · exact (hM _ _).1 ((hN n v).1 hv)
  · exact (hM _ _).2 ((hN n v).2 hv)

theorem pow (hM : IsGradedMultiplier L C c 1 M) :
    ∀ q, IsGradedMultiplier L C c q (M ^ q)
  | 0 => fun n v => by simp
  | q + 1 => by
    rw [pow_succ]
    exact (pow hM q).mul hM

theorem mul_mem (hM : IsGradedMultiplier L C c k M) (hv : v ∈ gradedClasses L C c n) :
    M * v ∈ gradedClasses L C c (k + n) :=
  (hM n v).1 hv

theorem mul_negligible (hM : IsGradedMultiplier L C c k M)
    (hv : v ∈ negligibleClasses L C c n) : M * v ∈ negligibleClasses L C c (k + n) :=
  (hM n v).2 hv

end IsGradedMultiplier

omit [Algebra ℝ A] in
theorem sum_single_coeff (v : AddMonoidAlgebra A ℤ) :
    ∑ y ∈ v.coeff.support, single y (v.coeff y) = v :=
  AddMonoidAlgebra.sum_coeff_single v

theorem coeff_mul_mem {p : Submodule ℝ A} (P : AddMonoidAlgebra A ℤ) (i : ℤ)
    (h : ∀ y, u.coeff y * P.coeff (i - y) ∈ p) : (u * P).coeff i ∈ p := by
  rw [← sum_single_coeff u, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine sum_mem fun y _ => ?_
  rw [coeff_single_mul']
  exact h y

/-- Products of classes have no degree in positive weights. -/
theorem deg_coeff_mul_eq_zero (hu : u ∈ gradedClasses L C c n) (hv : v ∈ gradedClasses L C c k)
    (hi : 0 < i) : L.deg (C * (u * v).coeff i) = 0 := by
  refine coeff_mul_mem (p := LinearMap.ker (L.deg ∘ₗ LinearMap.mulLeft ℝ C)) v i fun y => ?_
  simpa [← mul_assoc] using deg_mul_weightPiece_eq_zero (hu y) (hv (i - y)) (by omega)

theorem gradedDeg_mul_eq_zero (hu : u ∈ negligibleClasses L C c n)
    (hv : v ∈ gradedClasses L C c k) : gradedDeg L C (u * v) = 0 := by
  refine coeff_mul_mem (p := LinearMap.ker (L.deg ∘ₗ LinearMap.mulLeft ℝ C)) v 0 fun y => ?_
  simpa [← mul_assoc] using deg_mul_weightPiece_eq_zero (hu y) (hv (0 - y)) (by omega)

/-- A finite family inducing a basis of the graded space in degree `n`. -/
structure IsGradedBasis (L : LefschetzAlgebra A) (C c : A) (n : ℕ) {ι : Type*} [Fintype ι]
    (b : ι → AddMonoidAlgebra A ℤ) : Prop where
  mem : ∀ j, b j ∈ gradedClasses L C c n
  le_span : gradedClasses L C c n ≤ Submodule.span ℝ (Set.range b) ⊔ negligibleClasses L C c n
  indep : ∀ s : ι → ℝ, ∑ j, s j • b j ∈ negligibleClasses L C c n → s = 0

namespace IsWeightDatum

variable (hd : IsWeightDatum L C c e)

include hd

theorem single_two_isGradedMultiplier : IsGradedMultiplier L C c 1 (single 2 c) :=
  single_isGradedMultiplier fun _ _ _ hx => hd.class_mul_mem hx

/-- The form of the graded space is perfect. -/
theorem mem_negligible (hnk : n + k = e) (hu : u ∈ gradedClasses L C c n)
    (h : ∀ v ∈ gradedClasses L C c k, gradedDeg L C (u * v) = 0) :
    u ∈ negligibleClasses L C c n := fun y => by
  refine hd.mem_succ_of_deg hnk (hu y).1 fun w hw => ?_
  have := h _ (single_mem_gradedClasses hw)
  rw [gradedDeg_apply, mul_comm u, coeff_single_mul', zero_sub, neg_neg] at this
  rw [← this]
  congr 1
  ring

/-- Above degree `e` the graded space vanishes. -/
theorem mem_negligible_of_lt (hn : e < n) (hu : u ∈ gradedClasses L C c n) :
    u ∈ negligibleClasses L C c n := fun y =>
  mem_weightPiece_of_mul_eq_zero (hu y).1
    (L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem (hu y).1) (by have := hd.le_dim; omega))

/-- Every graded piece has a finite basis of monomials. -/
theorem exists_gradedBasis (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → AddMonoidAlgebra A ℤ), IsGradedBasis L C c n b ∧
      ∀ j, ∃ y x, b j = single y x := by
  have := L.finite
  let Q : ℤ → Type _ := fun y => weightPiece L C c y n ⧸
    (weightPiece L C c (y + 1) n).comap (weightPiece L C c y n).subtype
  choose z hz using fun (y : ℤ) (j : Fin (Module.finrank ℝ (Q y))) =>
    Submodule.Quotient.mk_surjective _ (Module.finBasis ℝ (Q y) j)
  let S : Finset ℤ := Finset.Icc (-(e : ℤ)) e
  let b : (Σ y : S, Fin (Module.finrank ℝ (Q y))) → AddMonoidAlgebra A ℤ :=
    fun j => single (j.1 : ℤ) (z j.1 j.2 : A)
  refine ⟨_, inferInstance, b, ⟨fun j => single_mem_gradedClasses (z j.1 j.2).2, ?_, ?_⟩,
    fun j => ⟨_, _, rfl⟩⟩
  · intro v hv
    rw [← sum_single_coeff v]
    refine sum_mem fun y _ => ?_
    by_cases hy : y ∈ S
    · let t : weightPiece L C c y n := ⟨v.coeff y, hv y⟩
      let r := (Module.finBasis ℝ (Q y)).repr (Submodule.Quotient.mk t)
      have hq : (Submodule.Quotient.mk (t - ∑ j, r j • z y j) : Q y) = 0 := by
        rw [Submodule.Quotient.mk_sub, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hz]
        rw [(Module.finBasis ℝ (Q y)).sum_repr, sub_self]
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
      have hsum : single y (v.coeff y) = (∑ j, r j • b ⟨⟨y, hy⟩, j⟩) +
          single y ((t - ∑ j, r j • z y j : weightPiece L C c y n) : A) := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun y' => ?_)
        by_cases h : y = y'
        · subst h
          simp [b, t, AddMonoidAlgebra.coeff_sum]
        · simp [b, AddMonoidAlgebra.coeff_sum, Finsupp.single_eq_of_ne' h]
      rw [hsum]
      exact Submodule.add_mem_sup
        (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
        (single_mem_negligibleClasses hq)
    · refine Submodule.mem_sup_right (single_mem_negligibleClasses ?_)
      rw [Finset.mem_Icc, not_and_or] at hy
      rcases hy with hy | hy
      · exact hd.mem_of_le (hv y).1 (by omega)
      · exact mem_weightPiece_of_mul_eq_zero (hv y).1 (hd.mul_eq_zero (hv y) (by omega))
  · intro s hs
    funext j
    obtain ⟨y, j⟩ := j
    have hy : (∑ j', s ⟨y, j'⟩ • (z y j' : A)) ∈ weightPiece L C c ((y : ℤ) + 1) n := by
      have := hs y
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Fintype.sum_sigma] at this
      rw [Finset.sum_eq_single y] at this
      · simpa [b] using this
      · intro y' _ hne
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [b, Finsupp.single_eq_of_ne' (Subtype.coe_injective.ne hne)]
      · simp
    have hq : ∑ j', s ⟨y, j'⟩ • Module.finBasis ℝ (Q y) j' = 0 := by
      simp only [← hz, ← Submodule.mkQ_apply, ← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      simpa using hy
    exact Fintype.linearIndependent_iff.1 (Module.finBasis ℝ (Q y)).linearIndependent _ hq j

end IsWeightDatum

end HodgeRiemann
