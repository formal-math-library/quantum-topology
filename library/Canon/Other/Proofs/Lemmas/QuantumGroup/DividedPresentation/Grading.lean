import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finsupp.Antidiagonal

/-!
# The weight grading of the algebra on divided powers

All relations of `DividedPresentation C R` are homogeneous for the grading by `I →₀ ℕ` in which
`x i n` has weight `n` times the `i`th basis vector.

## Main definitions

* `Canon.DividedPresentation.grade`: the coaction that records weights.
* `Canon.DividedPresentation.weightPiece`, `weightProj`: the weight spaces and their projections.

## Main statements

* `Canon.DividedPresentation.weightPiece_le`: what contains the generators and is multiplicative
  contains the weight pieces.
* `Canon.DividedPresentation.sum_weightProj`: every element is the sum of its projections.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} (C : GeneralizedCartanMatrix I) (R : Type*) [CommRing R]

namespace DividedPresentation

/-- The generators, each carrying its weight. -/
def gradedGenerator (i : I) (n : ℕ) : AddMonoidAlgebra (DividedPresentation C R) (I →₀ ℕ) :=
  AddMonoidAlgebra.single (Finsupp.single i n) (x i n)

lemma isDividedFamily_gradedGenerator : C.IsDividedFamily (gradedGenerator C R) where
  zero i := by
    simp only [gradedGenerator, Finsupp.single_zero, isDividedFamily_x.zero i]
    rfl
  mul i a b := by
    simp only [gradedGenerator, AddMonoidAlgebra.single_mul_single, isDividedFamily_x.mul i a b,
      ← Finsupp.single_add, AddMonoidAlgebra.smul_single]
  serre i j h n m hn hm := by
    have e : ∀ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 •
        (gradedGenerator C R i p.1 * gradedGenerator C R j n * gradedGenerator C R i p.2) =
        AddMonoidAlgebra.single (Finsupp.single i m + Finsupp.single j n)
          ((-1 : ℤ) ^ p.1 • (x i p.1 * x j n * x i p.2)) := fun p hp => by
      simp only [gradedGenerator, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single]
      congr 1
      rw [← mem_antidiagonal.1 hp, Finsupp.single_add]
      abel
    rw [GeneralizedCartanMatrix.higherSerre, sum_congr rfl e]
    exact (map_sum (AddMonoidAlgebra.singleAddHom _) _ _).symm.trans
      (by rw [show (∑ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 •
        (x i p.1 * x j n * x i p.2) : DividedPresentation C R) = 0 from
          isDividedFamily_x.serre h n m hn hm, map_zero])

/-- The coaction that records weights. -/
def grade : DividedPresentation C R →ₐ[R] AddMonoidAlgebra (DividedPresentation C R) (I →₀ ℕ) :=
  lift (gradedGenerator C R) (isDividedFamily_gradedGenerator C R)

/-- The elements of weight `ν`. -/
def weightPiece (ν : I →₀ ℕ) : Submodule R (DividedPresentation C R) where
  carrier := {u | grade C R u = AddMonoidAlgebra.single ν u}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, hu, hv, AddMonoidAlgebra.single_add]
  zero_mem' := by simp
  smul_mem' r u hu := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_smul, hu, AddMonoidAlgebra.smul_single]

/-- The projection to the weight `ν`. -/
def weightProj (ν : I →₀ ℕ) : DividedPresentation C R →ₗ[R] DividedPresentation C R where
  toFun u := (grade C R u).coeff ν
  map_add' u v := by simp
  map_smul' r u := by simp

variable {C R}

lemma mem_weightPiece_iff {ν : I →₀ ℕ} {u : DividedPresentation C R} :
    u ∈ weightPiece C R ν ↔ grade C R u = AddMonoidAlgebra.single ν u :=
  Iff.rfl

lemma x_mem_weightPiece (i : I) (n : ℕ) :
    (x i n : DividedPresentation C R) ∈ weightPiece C R (Finsupp.single i n) :=
  lift_x _ _ i n

lemma one_mem_weightPiece : (1 : DividedPresentation C R) ∈ weightPiece C R 0 :=
  mem_weightPiece_iff.2 (map_one _)

lemma mul_mem_weightPiece {μ ν : I →₀ ℕ} {u v : DividedPresentation C R}
    (hu : u ∈ weightPiece C R μ) (hv : v ∈ weightPiece C R ν) :
    u * v ∈ weightPiece C R (μ + ν) := by
  rw [mem_weightPiece_iff] at *
  rw [map_mul, hu, hv, AddMonoidAlgebra.single_mul_single]

/-- A property of all homogeneous elements closed under sums holds of every element. -/
theorem induction_weightPiece {p : DividedPresentation C R → Prop}
    (piece : ∀ ν, ∀ u ∈ weightPiece C R ν, p u) (add : ∀ u v, p u → p v → p (u + v))
    (u : DividedPresentation C R) : p u := by
  suffices u ∈ ⨆ ν, weightPiece C R ν from
    Submodule.iSup_induction _ (motive := p) this piece (piece 0 0 (zero_mem _)) add
  obtain ⟨a, rfl⟩ := mk_surjective C R u
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 one_mem_weightPiece)
  | grade1 q => exact Submodule.mem_iSup_of_mem _ (x_mem_weightPiece q.1 q.2)
  | mul a b ha hb =>
    rw [map_mul]
    refine Submodule.iSup_induction _ (motive := fun u => u * mk C R b ∈ _) ha
      (fun μ u hu => ?_) (by simp) fun u v hu hv => by rw [add_mul]; exact add_mem hu hv
    refine Submodule.iSup_induction _ (motive := fun v => u * v ∈ _) hb
      (fun ν v hv => ?_) (by simp) fun v w hv hw => by rw [mul_add]; exact add_mem hv hw
    exact Submodule.mem_iSup_of_mem _ (mul_mem_weightPiece hu hv)
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

lemma weightProj_of_mem {ν : I →₀ ℕ} {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) :
    weightProj C R ν u = u := by
  simp [weightProj, mem_weightPiece_iff.1 hu]

lemma weightProj_of_mem_of_ne {μ ν : I →₀ ℕ} {u : DividedPresentation C R}
    (hu : u ∈ weightPiece C R μ) (h : μ ≠ ν) : weightProj C R ν u = 0 := by
  simp [weightProj, mem_weightPiece_iff.1 hu, h]

lemma weightProj_mem (ν : I →₀ ℕ) (u : DividedPresentation C R) :
    weightProj C R ν u ∈ weightPiece C R ν := by
  induction u using induction_weightPiece with
  | piece μ u hu =>
    rcases eq_or_ne μ ν with rfl | h
    · rwa [weightProj_of_mem hu]
    · rw [weightProj_of_mem_of_ne hu h]; exact zero_mem _
  | add u v hu hv => rw [map_add]; exact add_mem hu hv

/-- A family of submodules with the unit, the generators and products contains the weight
pieces. -/
theorem weightPiece_le {W : (I →₀ ℕ) → Submodule R (DividedPresentation C R)} (one : 1 ∈ W 0)
    (generator : ∀ i n, x i n ∈ W (Finsupp.single i n))
    (mul : ∀ μ ν, ∀ u ∈ W μ, ∀ v ∈ W ν, u * v ∈ W (μ + ν)) (ν : I →₀ ℕ) :
    weightPiece C R ν ≤ W ν := fun u hu => by
  have h : ∀ a, mk C R a ∈ ⨆ μ, weightPiece C R μ ⊓ W μ := fun a => by
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 ⟨one_mem_weightPiece, one⟩)
    | grade1 q =>
      exact Submodule.mem_iSup_of_mem _ ⟨x_mem_weightPiece q.1 q.2, generator q.1 q.2⟩
    | mul a b ha hb =>
      rw [map_mul]
      refine Submodule.iSup_induction _ (motive := fun u => u * mk C R b ∈ _) ha
        (fun μ u hu => ?_) (by simp) fun u v hu hv => by rw [add_mul]; exact add_mem hu hv
      refine Submodule.iSup_induction _ (motive := fun v => u * v ∈ _) hb
        (fun ν v hv => ?_) (by simp) fun v w hv hw => by rw [mul_add]; exact add_mem hv hw
      exact Submodule.mem_iSup_of_mem _
        ⟨mul_mem_weightPiece hu.1 hv.1, mul _ _ u hu.2 v hv.2⟩
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  obtain ⟨a, rfl⟩ := mk_surjective C R u
  rw [← weightProj_of_mem hu]
  refine Submodule.iSup_induction _ (motive := fun u => weightProj C R ν u ∈ W ν) (h a)
    (fun μ v hv => ?_) (by simp) fun v w hv hw => by rw [map_add]; exact add_mem hv hw
  rcases eq_or_ne μ ν with rfl | hne
  · rw [weightProj_of_mem hv.1]; exact hv.2
  · rw [weightProj_of_mem_of_ne hv.1 hne]; exact zero_mem _

/-- Every element is the sum of its projections. -/
theorem sum_weightProj (u : DividedPresentation C R) :
    (grade C R u).coeff.sum (fun _ v => v) = u := by
  induction u using induction_weightPiece with
  | piece ν u hu => simp [mem_weightPiece_iff.1 hu]
  | add u v hu hv =>
    rw [map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hu, hv]

end DividedPresentation

end Canon

end
