/-
Integral matrices twisted by transition matrices.
-/
import Canon.Lemmas.Torsion.ExpansionMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Twisted integral matrices

Given labels of rows and columns and transition matrices `u a b` between labels, an integral
matrix `A` gives the matrix of blocks `A x y • (u (p x) (p' y))ᵀ`.  Products of matrices are
respected when the transition matrices compose along the entries, and a matrix that is triangular
for the labels, with blocks of unit determinant on the diagonal, has determinant of square `1`.

* `Torsion.twist`: the twisted matrix; `Torsion.twist_mul`: products.
* `Torsion.det_twist_mul_self_eq_one`: the determinant.
* `Torsion.abs_acyclicTorsion_twist_eq`: an integral expansion with unimodular diagonal blocks
  keeps the torsion after twisting.
-/

open CategoryTheory Matrix

namespace Torsion

universe u

variable {R : Type*} [CommRing R] {L : Type*} {k : Type*} {m m' m'' : Type*}

/-- The integral matrix `A` twisted by the transition matrices `u` along the labels `p` of the
rows and `p'` of the columns. -/
def twist (u : L → L → Matrix k k R) (p : m → L) (p' : m' → L) (A : Matrix m m' ℤ) :
    Matrix (m × k) (m' × k) R :=
  of fun a b => (A a.1 b.1 : R) * u (p a.1) (p' b.1) b.2 a.2

/-- The twist of zero is zero. -/
@[simp] theorem twist_zero (u : L → L → Matrix k k R) (p : m → L) (p' : m' → L) :
    twist u p p' (0 : Matrix m m' ℤ) = 0 := by
  ext a b
  simp [twist]

/-- Twisting respects the products along which the transition matrices compose. -/
theorem twist_mul [Fintype m'] [Fintype k] (u : L → L → Matrix k k R) (p : m → L) (p' : m' → L)
    (p'' : m'' → L) (A : Matrix m m' ℤ) (B : Matrix m' m'' ℤ)
    (hu : ∀ x y z, A x y ≠ 0 → B y z ≠ 0 → u (p' y) (p'' z) * u (p x) (p' y) = u (p x) (p'' z)) :
    twist u p p' A * twist u p' p'' B = twist u p p'' (A * B) := by
  ext a c
  simp only [twist, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : A a.1 y = 0
  · simp [h]
  by_cases h' : B y c.1 = 0
  · simp [h']
  rw [← hu _ _ _ h h', Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The determinant of a twisted triangular matrix.**  If the entries of `A` lie only in rows
whose labels are at most those of their columns, the transition matrix of every label to itself
is `1` and every diagonal block of `A` has a determinant of square `1`, so does the twist. -/
theorem det_twist_mul_self_eq_one [LinearOrder L] [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (u : L → L → Matrix k k R) (p : m → L) (A : Matrix m m ℤ)
    (hsupp : ∀ y x, A y x ≠ 0 → p y ≤ p x) (hu : ∀ x, u (p x) (p x) = 1)
    (hblock : ∀ l, (A.toSquareBlock p l).det * (A.toSquareBlock p l).det = 1) :
    (twist u p p A).det * (twist u p p A).det = 1 := by
  classical
  have htri : (twist u p p A).BlockTriangular fun a => p a.1 := by
    intro a b hab
    have h : A a.1 b.1 = 0 := by_contra fun h => not_le.2 hab (hsupp _ _ h)
    simp [twist, h]
  rw [htri.det, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun l _ => ?_
  let e : {x // p x = l} × k ≃ {a : m × k // p a.1 = l} :=
    { toFun := fun x => ⟨(x.1.1, x.2), x.1.2⟩
      invFun := fun a => (⟨a.1.1, a.2⟩, a.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hK : ((twist u p p A).toSquareBlock (fun a => p a.1) l).submatrix e e =
      kroneckerMap (· * ·) ((A.toSquareBlock p l).map (Int.castRingHom R)) (1 : Matrix k k R) := by
    ext ⟨⟨x, hx⟩, i⟩ ⟨⟨y, hy⟩, j⟩
    have hxx : u (p x) (p y) = 1 := by rw [hx, ← hy, hu]
    simp [e, twist, toSquareBlock_def, hxx, Matrix.one_apply, eq_comm (a := j)]
  have hdet : ((twist u p p A).toSquareBlock (fun a => p a.1) l).det =
      ((A.toSquareBlock p l).det : R) ^ Fintype.card k := by
    rw [← Matrix.det_submatrix_equiv_self e, hK, Matrix.det_kronecker, Matrix.det_one, one_pow,
      mul_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [hdet, ← mul_pow, ← Int.cast_mul, hblock, Int.cast_one, one_pow]

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {k : Type}
  [Fintype k] [DecidableEq k] [LinearOrder L]
  {ι ι' τ : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)]
  [∀ n, DecidableEq (ι' n)] [∀ n, Fintype (τ n)] [IsEmpty (τ 0)]

/-- **Twisted integral expansions.**  Let `P` be a chain map of integral complexes and `S`
columns such that the square matrix of `P`, the boundaries of `S` and `S` is triangular for the
labels, with diagonal blocks of unit determinant.  Twisted by transition matrices that compose
along the labels, the complexes are acyclic together and have the same absolute torsion. -/
theorem abs_acyclicTorsion_twist_eq (u : L → L → Matrix k k F) (hu : ∀ a, u a a = 1)
    (p : ∀ n, ι n → L) (p' : ∀ n, ι' n → L)
    (D : ∀ n, Matrix (ι n) (ι (n + 1)) ℤ) (D' : ∀ n, Matrix (ι' n) (ι' (n + 1)) ℤ)
    (P : ∀ n, Matrix (ι' n) (ι n) ℤ) (hP : ∀ n, D' n * P (n + 1) = P n * D n)
    (hPu : ∀ n x y z, D' n x y ≠ 0 → P (n + 1) y z ≠ 0 →
      u (p' (n + 1) y) (p (n + 1) z) * u (p' n x) (p' (n + 1) y) = u (p' n x) (p (n + 1) z))
    (hPu' : ∀ n x y z, P n x y ≠ 0 → D n y z ≠ 0 →
      u (p n y) (p (n + 1) z) * u (p' n x) (p n y) = u (p' n x) (p (n + 1) z))
    (S : ∀ n, Matrix (ι' n) (τ n) ℤ) (E : ∀ n, ι n ⊕ (τ (n + 1) ⊕ τ n) ≃ ι' n)
    (hEc : ∀ n i, p' n (E n (Sum.inl i)) = p n i)
    (hS : ∀ n x a, S n x a ≠ 0 → p' n x = p' n (E n (Sum.inr (Sum.inr a))))
    (hlow : ∀ n a, p' n (E n (Sum.inr (Sum.inl a))) = p' (n + 1) (E (n + 1) (Sum.inr (Sum.inr a))))
    (hsupp : ∀ n y x, (fromCols (P n) (fromCols (D' n * S (n + 1)) (S n))) y ((E n).symm x) ≠ 0 →
      p' n y ≤ p' n x)
    (hblock : ∀ n l, (((fromCols (P n) (fromCols (D' n * S (n + 1)) (S n))).submatrix id
      (E n).symm).toSquareBlock (p' n) l).det.natAbs = 1)
    (hM : ∀ n, twist u (p n) (p (n + 1)) (D n) * twist u (p (n + 1)) (p (n + 2)) (D (n + 1)) = 0)
    (hM' : ∀ n, twist u (p' n) (p' (n + 1)) (D' n) *
      twist u (p' (n + 1)) (p' (n + 2)) (D' (n + 1)) = 0)
    {N N' : ℕ → ℕ} (e : ∀ n, ι n × k ≃ Fin (N n)) (e' : ∀ n, ι' n × k ≃ Fin (N' n)) (b : ℕ)
    (hb : ∀ i, b < i → N' i = 0) :
    ((matrixComplex (fun n => twist u (p' n) (p' (n + 1)) (D' n)) hM').Acyclic ↔
        (matrixComplex (fun n => twist u (p n) (p (n + 1)) (D n)) hM).Acyclic) ∧
      ((matrixComplex (fun n => twist u (p n) (p (n + 1)) (D n)) hM).Acyclic →
        |acyclicTorsion (matrixComplex (fun n => twist u (p' n) (p' (n + 1)) (D' n)) hM')
            (matrixBasis (fun n => twist u (p' n) (p' (n + 1)) (D' n)) hM' e')| =
          |acyclicTorsion (matrixComplex (fun n => twist u (p n) (p (n + 1)) (D n)) hM)
            (matrixBasis (fun n => twist u (p n) (p (n + 1)) (D n)) hM e)|) := by
  classical
  let pu : ∀ n, τ n → L := fun n a => p' n (E n (Sum.inr (Sum.inr a)))
  let E' : ∀ n, ι n × k ⊕ (τ (n + 1) × k ⊕ τ n × k) ≃ ι' n × k := fun n =>
    (((Equiv.refl (ι n × k)).sumCongr (Equiv.sumProdDistrib _ _ k).symm).trans
      (Equiv.sumProdDistrib _ _ k).symm).trans ((E n).prodCongr (Equiv.refl k))
  refine abs_acyclicTorsion_eq_of_expansion_matrix (τ := fun n => τ n × k) _ hM _ hM'
    (fun n => twist u (p' n) (p n) (P n))
    (fun n => by rw [twist_mul u _ _ _ _ _ (hPu n), twist_mul u _ _ _ _ _ (hPu' n), hP])
    (fun n => twist u (p' n) (pu n) (S n)) E' (fun n => ?_) e e' b hb
  set A := fromCols (P n) (fromCols (D' n * S (n + 1)) (S n))
  have hDS : twist u (p' n) (p' (n + 1)) (D' n) * twist u (p' (n + 1)) (pu (n + 1)) (S (n + 1)) =
      twist u (p' n) (pu (n + 1)) (D' n * S (n + 1)) := by
    refine twist_mul u _ _ _ _ _ fun x y z _ hz => ?_
    rw [show pu (n + 1) z = p' (n + 1) y from (hS _ y z hz).symm, hu, one_mul]
  have hA : (fromCols (twist u (p' n) (p n) (P n)) (fromCols
      (twist u (p' n) (p' (n + 1)) (D' n) * twist u (p' (n + 1)) (pu (n + 1)) (S (n + 1)))
      (twist u (p' n) (pu n) (S n)))).submatrix id (E' n).symm =
      twist u (p' n) (p' n) (A.submatrix id (E n).symm) := by
    rw [hDS]
    ext a ⟨x, j⟩
    obtain ⟨x, rfl⟩ := (E n).surjective x
    rcases x with i | i | i <;>
      simp [E', A, twist, pu, hEc, hlow]
  rw [hA]
  refine det_twist_mul_self_eq_one u (p' n) _ (fun y x h => hsupp n y x h) (fun x => hu _)
    fun l => ?_
  rcases Int.natAbs_eq_iff.1 (hblock n l) with h | h <;> rw [h] <;> simp

end Torsion
