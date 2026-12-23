/-
Local matrices over a metric space and signature functionals.
-/
import Canon.TopManifold.RhoInvariant
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Local matrices

The rows and columns of the matrices considered here sit at points of a metric space; a matrix is
`r`-local when its entries between points further apart than `r` vanish.  A cocycle on near pairs
of points with values in a group `Γ` twists a local complex matrix to one over `ℂ[Γ]`.

A signature functional is a real invariant of hermitian matrices over a star ring that is
unchanged by congruence and renumbering, additive on blocks and odd: the ordinary signature over
`ℂ` and the `L²`-signature over `ℂ[Γ]` are the examples in mind.

## Main definitions

* `TopologicalFour.LTwo.IsLocal`, `TopologicalFour.LTwo.locus`: local matrices, and the diagonal
  projection on the points in a set.
* `TopologicalFour.LTwo.IsLocalCocycle`, `TopologicalFour.LTwo.twist`: twisting of matrices.
* `TopologicalFour.LTwo.groupStarRing`: the conjugate-inverse involution of `ℂ[Γ]`.
* `TopologicalFour.LTwo.SignatureFunctional`: signature functionals.
-/

open Matrix

namespace TopologicalFour.LTwo

section Local

variable {X : Type*} [PseudoMetricSpace X] {R : Type*} [Ring R] {I J K : Type*}
  {p : I → X} {q : J → X} {u : K → X}

/-- The entries of `A` between points further apart than `r` vanish. -/
def IsLocal (p : I → X) (q : J → X) (r : ℝ) (A : Matrix I J R) : Prop :=
  ∀ i j, A i j ≠ 0 → dist (p i) (q j) ≤ r

/-- A local matrix is local for every larger radius. -/
theorem IsLocal.mono {r s : ℝ} {A : Matrix I J R} (h : IsLocal p q r A) (hrs : r ≤ s) :
    IsLocal p q s A := fun i j hij => (h i j hij).trans hrs

/-- The zero matrix is local. -/
theorem isLocal_zero (r : ℝ) : IsLocal p q r (0 : Matrix I J R) := fun _ _ h => (h rfl).elim

/-- Sums of local matrices are local. -/
theorem IsLocal.add {r : ℝ} {A B : Matrix I J R} (hA : IsLocal p q r A) (hB : IsLocal p q r B) :
    IsLocal p q r (A + B) := fun i j h => by
  by_cases hAij : A i j = 0
  · exact hB i j fun hBij => h (by simp [hAij, hBij])
  · exact hA i j hAij

/-- The negative of a local matrix is local. -/
theorem IsLocal.neg {r : ℝ} {A : Matrix I J R} (hA : IsLocal p q r A) : IsLocal p q r (-A) :=
  fun i j h => hA i j fun h' => h (by simp [h'])

/-- Differences of local matrices are local. -/
theorem IsLocal.sub {r : ℝ} {A B : Matrix I J R} (hA : IsLocal p q r A) (hB : IsLocal p q r B) :
    IsLocal p q r (A - B) := sub_eq_add_neg A B ▸ hA.add hB.neg

/-- Multiples of local matrices are local. -/
theorem IsLocal.smul {S : Type*} [SMulZeroClass S R] {r : ℝ} {A : Matrix I J R}
    (hA : IsLocal p q r A) (c : S) : IsLocal p q r (c • A) :=
  fun i j h => hA i j fun h' => h (by simp [h'])

/-- The radius of a product of local matrices is at most the sum of the radii. -/
theorem IsLocal.mul [Fintype J] {r s : ℝ} {A : Matrix I J R} {B : Matrix J K R}
    (hA : IsLocal p q r A) (hB : IsLocal q u s B) : IsLocal p u (r + s) (A * B) := fun i k h => by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply (M := A) ▸ h)
  exact (dist_triangle _ (q j) _).trans
    (add_le_add (hA i j fun h' => hj (by simp [h'])) (hB j k fun h' => hj (by simp [h'])))

/-- The adjoint of a local matrix is local. -/
theorem IsLocal.conjTranspose [StarRing R] {r : ℝ} {A : Matrix I J R} (hA : IsLocal p q r A) :
    IsLocal q p r Aᴴ := fun j i h => by
  rw [dist_comm]
  exact hA i j fun h' => h (by simp [h'])

open Classical in
/-- The diagonal projection on the rows that sit in the set `U`. -/
noncomputable def locus [DecidableEq I] (p : I → X) (U : Set X) : Matrix I I R :=
  Matrix.diagonal fun i => if p i ∈ U then 1 else 0

/-- A diagonal projection is local of radius zero. -/
theorem isLocal_locus [DecidableEq I] (U : Set X) : IsLocal p p 0 (locus p U : Matrix I I R) :=
  fun i j h => by
    by_cases hij : i = j
    · simp [hij]
    · exact (h (Matrix.diagonal_apply_ne _ hij)).elim

end Local

section Twist

variable {X : Type*} [PseudoMetricSpace X] {Γ : Type*} [Group Γ] {I J K : Type*}

/-- The function `c` is a cocycle on points closer than `ρ`. -/
def IsLocalCocycle (ρ : ℝ) (c : X → X → Γ) : Prop :=
  ∀ x y z, dist x y ≤ ρ → dist y z ≤ ρ → dist x z ≤ ρ → c x y * c y z = c x z

/-- The matrix over `ℂ[Γ]` whose entry at `(i, j)` is `A i j` times the group element
`c (p i) (q j)`. -/
noncomputable def twist (c : X → X → Γ) (p : I → X) (q : J → X) (A : Matrix I J ℂ) :
    Matrix I J (MonoidAlgebra ℂ Γ) :=
  Matrix.of fun i j => MonoidAlgebra.single (c (p i) (q j)) (A i j)

/-- Twisting is multiplicative on local matrices. -/
theorem twist_mul [Fintype J] {ρ r s : ℝ} {c : X → X → Γ} (hc : IsLocalCocycle ρ c) {p : I → X}
    {q : J → X} {u : K → X} {A : Matrix I J ℂ} {B : Matrix J K ℂ} (hA : IsLocal p q r A)
    (hB : IsLocal q u s B) (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : r + s ≤ ρ) :
    twist c p u (A * B) = twist c p q A * twist c q u B := by
  refine Matrix.ext fun i k => ?_
  simp only [twist, Matrix.of_apply, Matrix.mul_apply]
  have hsum : ∀ (g : Γ) (f : J → ℂ), MonoidAlgebra.single g (∑ j, f j) =
      ∑ j, MonoidAlgebra.single g (f j) := fun g f => by
    classical
    refine Finset.induction_on (Finset.univ : Finset J) (by simp) fun a t ha ih => ?_
    simp [Finset.sum_insert ha, ← ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MonoidAlgebra.single_mul_single]
  rcases eq_or_ne (A i j) 0 with h | h
  · simp [h]
  rcases eq_or_ne (B j k) 0 with h' | h'
  · simp [h']
  have h1 := hA i j h
  have h2 := hB j k h'
  rw [hc _ _ _ (h1.trans (by linarith)) (h2.trans (by linarith))
    ((dist_triangle _ _ _).trans (by linarith))]

end Twist

section Star

variable (Γ : Type*) [Group Γ]

/-- The involution of the group algebra: conjugate the coefficients and invert the elements. -/
noncomputable abbrev groupStarRing : StarRing (MonoidAlgebra ℂ Γ) where
  star := GroupRing.adjointElement
  star_involutive r := by
    have hadd : ∀ x y : MonoidAlgebra ℂ Γ, GroupRing.adjointElement (x + y) =
        GroupRing.adjointElement x + GroupRing.adjointElement y := fun x y =>
      Finsupp.sum_add_index' (by simp) (by simp)
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp [GroupRing.adjointElement]
    | add a b ha hb => rw [hadd, hadd, ha, hb]
    | single g c => simp [GroupRing.adjointElement]
  star_mul a b := by
    have hadd : ∀ x y : MonoidAlgebra ℂ Γ, GroupRing.adjointElement (x + y) =
        GroupRing.adjointElement x + GroupRing.adjointElement y := fun x y =>
      Finsupp.sum_add_index' (by simp) (by simp)
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp [GroupRing.adjointElement]
    | add x y hx hy => rw [add_mul, hadd, hadd, hx, hy, mul_add]
    | single g c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp [GroupRing.adjointElement]
      | add x y hx hy => rw [mul_add, hadd, hadd, hx, hy, add_mul]
      | single h d => simp [GroupRing.adjointElement, mul_comm]
  star_add _ _ := Finsupp.sum_add_index' (by simp) (by simp)

end Star

/-- A real invariant of hermitian matrices over the star ring `R` which is unchanged by
congruence and renumbering, additive on blocks, and odd. -/
structure SignatureFunctional (R : Type*) [Ring R] [StarRing R] where
  /-- The signature of a matrix. -/
  sig : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Matrix ι ι R → ℝ
  /-- Congruence by an invertible matrix does not change the signature. -/
  congr : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A G : Matrix ι ι R),
    A.IsHermitian → IsUnit G → sig (Gᴴ * A * G) = sig A
  /-- Renumbering does not change the signature. -/
  reindex : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Matrix ι ι R), A.IsHermitian → sig (A.submatrix e.symm e.symm) = sig A
  /-- The signature is additive on blocks. -/
  fromBlocks : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι R) (D : Matrix κ κ R), A.IsHermitian → D.IsHermitian →
    sig (Matrix.fromBlocks A 0 0 D) = sig A + sig D
  /-- The signature is odd. -/
  neg : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R),
    A.IsHermitian → sig (-A) = -sig A

namespace SignatureFunctional

variable {R : Type*} [Ring R] [StarRing R] (F : SignatureFunctional R) {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- The zero matrix has signature zero. -/
theorem sig_zero : F.sig (0 : Matrix ι ι R) = 0 := by
  have h := F.neg (0 : Matrix ι ι R) Matrix.isHermitian_zero
  rw [neg_zero] at h
  linarith

/-- An idempotent that is self-adjoint for `A` splits the signature of `A`. -/
theorem sig_eq_add_of_idempotent {A P : Matrix ι ι R} (hA : A.IsHermitian) (hP : P * P = P)
    (hAP : Pᴴ * A = A * P) : F.sig A = F.sig (A * P) + F.sig (A * (1 - P)) := by
  have hP' : (1 - P) * (1 - P) = 1 - P := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hP, sub_self, sub_zero]
  have hAP' : (1 - P)ᴴ * A = A * (1 - P) := by
    simp only [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, mul_sub, mul_one, hAP]
  have hh : (A * P).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, hA.eq, hAP]
  have hh' : (A * (1 - P)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, hA.eq, hAP']
  let G : Matrix (ι ⊕ ι) (ι ⊕ ι) R := Matrix.fromBlocks P (1 - P) (1 - P) P
  have hPP' : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hP'P : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hG : G * G = 1 := by
    simp only [G, fromBlocks_multiply, hP, hP', hPP', hP'P, add_zero, add_sub_cancel,
      sub_add_cancel, fromBlocks_one]
  have hu : IsUnit G := ⟨⟨G, G, hG, hG⟩, rfl⟩
  have hH : (Matrix.fromBlocks A 0 0 (0 : Matrix ι ι R)).IsHermitian :=
    hA.fromBlocks (conjTranspose_zero) Matrix.isHermitian_zero
  have key : Gᴴ * Matrix.fromBlocks A 0 0 0 * G =
      Matrix.fromBlocks (A * P) 0 0 (A * (1 - P)) := by
    simp only [G, fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_zero, add_zero,
      Matrix.zero_mul, hAP, hAP', mul_assoc, hP, hP', hPP', hP'P]
  have h := F.congr _ G hH hu
  rw [key, F.fromBlocks _ _ hh hh', F.fromBlocks _ _ hA Matrix.isHermitian_zero, F.sig_zero,
    add_zero] at h
  exact h.symm

/-- A hermitian matrix congruent to its negative has signature zero. -/
theorem sig_eq_zero_of_congr_neg {A G : Matrix ι ι R} (hA : A.IsHermitian) (hG : IsUnit G)
    (h : Gᴴ * A * G = -A) : F.sig A = 0 := by
  have h' := F.congr A G hA hG
  rw [h, F.neg A hA] at h'
  linarith

end SignatureFunctional

end TopologicalFour.LTwo
