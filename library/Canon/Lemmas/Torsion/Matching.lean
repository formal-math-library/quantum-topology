/-
Torsion of complexes of matrices with a matching of their cells.
-/
import Canon.Lemmas.Torsion.ExpansionMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Matchings in complexes of matrices

Let the indices of a complex of matrices be split in every degree into critical ones, lower ones
and upper ones, the upper ones of degree `n + 1` matched with the lower ones of degree `n` by a
square block of the boundary with determinant of square `1`.  The critical indices carry a
reduced complex with the same torsion up to sign.

* `Torsion.exists_reduced_of_matching`: the reduced complex.
* `Torsion.abs_acyclicTorsion_eq_of_matching`: a chain map to a complex on the critical indices
  that kills the upper indices and is unimodular on the critical ones keeps the torsion up to
  sign.
* `Torsion.det_twisted_mul_self_eq_one`: a twisted incidence matrix that is triangular for a
  rank, with signs on the diagonal, has determinant of square `1`.
-/

open CategoryTheory Matrix

namespace Torsion

universe u

section Twisted

variable {R : Type*} [CommRing R] {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
  [DecidableEq k]

/-- A matrix of blocks `ε y x • g y x` whose blocks off the diagonal lie only in rows of higher
rank than their columns, with `ε x x` and the determinant of `g x x` of square `1`, has a
determinant of square `1`. -/
theorem det_twisted_mul_self_eq_one (ε : m → m → R) (g : m → m → Matrix k k R) (b : m → ℕ)
    (h : ∀ y x, y ≠ x → ε y x ≠ 0 → b x < b y) (hε : ∀ x, ε x x * ε x x = 1)
    (hg : ∀ x, (g x x).det * (g x x).det = 1) :
    (Matrix.of fun a c : m × k => ε a.1 c.1 * g a.1 c.1 a.2 c.2).det *
      (Matrix.of fun a c : m × k => ε a.1 c.1 * g a.1 c.1 a.2 c.2).det = 1 := by
  classical
  set A := Matrix.of fun a c : m × k => ε a.1 c.1 * g a.1 c.1 a.2 c.2 with hA
  let f : m → ℕ := fun x => b x * Fintype.card m + Fintype.equivFin m x
  have hlt : ∀ {x y : m}, b x < b y → f x < f y := by
    intro x y hxy
    have h1 : ((Fintype.equivFin m x : Fin _) : ℕ) < Fintype.card m := Fin.is_lt _
    have h2 : (b x + 1) * Fintype.card m ≤ b y * Fintype.card m :=
      Nat.mul_le_mul_right _ hxy
    rw [add_mul, one_mul] at h2
    simp only [f]
    omega
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases lt_trichotomy (b x) (b y) with h' | h' | h'
    · exact absurd hxy (hlt h').ne
    · refine (Fintype.equivFin m).injective (Fin.ext ?_)
      simp only [f, h'] at hxy
      omega
    · exact absurd hxy.symm (hlt h').ne
  let c : m × k → ℕᵒᵈ := fun a => OrderDual.toDual (f a.1)
  have htri : A.BlockTriangular c := by
    intro a a' ha
    have hlt' : f a.1 < f a'.1 := ha
    have hne : a.1 ≠ a'.1 := fun e => by rw [e] at hlt'; exact lt_irrefl _ hlt'
    show ε a.1 a'.1 * g a.1 a'.1 a.2 a'.2 = 0
    by_cases hz : ε a.1 a'.1 = 0
    · rw [hz, zero_mul]
    · exact absurd (hlt (h _ _ hne hz)) (not_lt.2 hlt'.le)
  rw [htri.det, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r hr => ?_
  obtain ⟨⟨x, i⟩, -, rfl⟩ := Finset.mem_image.1 hr
  let e : k ≃ {a : m × k // c a = c (x, i)} :=
    { toFun := fun j => ⟨(x, j), rfl⟩
      invFun := fun a => a.1.2
      left_inv := fun _ => rfl
      right_inv := fun a => Subtype.ext (Prod.ext (hinj a.2).symm rfl) }
  have hblock : (A.toSquareBlock c (c (x, i))).det = ε x x ^ Fintype.card k * (g x x).det := by
    rw [← Matrix.det_smul, ← Matrix.det_submatrix_equiv_self e (A.toSquareBlock c (c (x, i)))]
    rfl
  rw [hblock, mul_mul_mul_comm, hg, mul_one, ← mul_pow, hε, one_pow]

end Twisted

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {ι ι' τ : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)]
  [∀ n, DecidableEq (ι' n)] [∀ n, Fintype (τ n)] [∀ n, DecidableEq (τ n)] [IsEmpty (τ 0)]

/-- The block of the boundary from the upper indices of degree `n + 1` to the lower indices of
degree `n`. -/
def matchingBlock (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
    (E : ∀ n, ι n ⊕ (τ (n + 1) ⊕ τ n) ≃ ι' n) (n : ℕ) : Matrix (τ (n + 1)) (τ (n + 1)) F :=
  (M' n).submatrix (fun a => E n (Sum.inr (Sum.inl a))) fun b => E (n + 1) (Sum.inr (Sum.inr b))

/-- **Reduction along a matching.**  There are a complex `M` on the critical indices and a chain
map `P` into `M'` that is the identity on the critical rows and zero on the lower rows; it keeps
the acyclicity and the absolute value of the torsion. -/
theorem exists_reduced_of_matching (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
    (hM' : ∀ n, M' n * M' (n + 1) = 0) (E : ∀ n, ι n ⊕ (τ (n + 1) ⊕ τ n) ≃ ι' n)
    (hL : ∀ n, (matchingBlock M' E n).det * (matchingBlock M' E n).det = 1) :
    ∃ (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
      (P : ∀ n, Matrix (ι' n) (ι n) F),
      (∀ n, M' n * P (n + 1) = P n * M n) ∧
      (∀ n, (P n).submatrix (fun i => E n (Sum.inl i)) id = 1) ∧
      (∀ n, (P n).submatrix (fun a => E n (Sum.inr (Sum.inl a))) id = 0) ∧
      ∀ {N N' : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (e' : ∀ n, ι' n ≃ Fin (N' n)) (m : ℕ),
        (∀ i, m < i → N' i = 0) →
        ((matrixComplex M' hM').Acyclic ↔ (matrixComplex M hM).Acyclic) ∧
          ((matrixComplex M hM).Acyclic →
            |acyclicTorsion (matrixComplex M' hM') (matrixBasis M' hM' e')| =
              |acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e)|) := by
  classical
  let rc : ∀ n, ι n → ι' n := fun n i => E n (Sum.inl i)
  let rl : ∀ n, τ (n + 1) → ι' n := fun n a => E n (Sum.inr (Sum.inl a))
  let ru : ∀ n, τ n → ι' n := fun n a => E n (Sum.inr (Sum.inr a))
  have hu : ∀ n, IsUnit (matchingBlock M' E n).det := fun n =>
    IsUnit.of_mul_eq_one _ (hL n)
  let X : ∀ n, Matrix (τ n) (ι n) F := fun n => match n with
    | 0 => 0
    | n + 1 => -((matchingBlock M' E n)⁻¹ * (M' n).submatrix (rl n) (rc (n + 1)))
  let P : ∀ n, Matrix (ι' n) (ι n) F := fun n =>
    (fromRows 1 (fromRows (0 : Matrix (τ (n + 1)) (ι n) F) (X n))).submatrix (E n).symm id
  have hc : ∀ n, (P n).submatrix (rc n) id = 1 := fun n => by
    ext i j
    simp [P, rc]
  have hl : ∀ n, (P n).submatrix (rl n) id = 0 := fun n => by
    ext i j
    simp [P, rl]
  -- a product with the matrix `P` splits along the critical and the upper indices
  have hsplit : ∀ {α : Type} (n : ℕ) (A : Matrix α (ι' n) F),
      A * P n = A.submatrix id (rc n) + A.submatrix id (ru n) * X n := by
    intro α n A
    ext x j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq]
    rw [← Equiv.sum_comp (E n), Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [P, rc, ru, Matrix.one_apply]
  let M : ∀ n, Matrix (ι n) (ι (n + 1)) F := fun n => (M' n * P (n + 1)).submatrix (rc n) id
  have hlow : ∀ n, (M' n * P (n + 1)).submatrix (rl n) id = 0 := by
    intro n
    rw [hsplit]
    ext a j
    have h1 : ((M' n).submatrix (rl n) (ru (n + 1)) * X (n + 1)) a j =
        -((M' n).submatrix (rl n) (rc (n + 1))) a j := by
      have : (M' n).submatrix (rl n) (ru (n + 1)) = matchingBlock M' E n := rfl
      rw [this]
      simp only [X, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu n),
        Matrix.one_mul, Matrix.neg_apply]
    simp only [Matrix.submatrix_apply, Matrix.add_apply, id_eq, Matrix.zero_apply]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] at h1 ⊢
    rw [h1]
    simp
  have hcE : ∀ n i k, P n (rc n i) k = (1 : Matrix (ι n) (ι n) F) i k := fun n i k =>
    congrFun (congrFun (hc n) i) k
  have hlE : ∀ n a k, P n (rl n a) k = 0 := fun n a k => congrFun (congrFun (hl n) a) k
  have hlowE : ∀ n a k, (M' n * P (n + 1)) (rl n a) k = 0 := fun n a k =>
    congrFun (congrFun (hlow n) a) k
  have hcomm : ∀ n, M' n * P (n + 1) = P n * M n := by
    intro n
    set Z := M' n * P (n + 1) - P n * M n with hZ
    have hZc : Z.submatrix (rc n) id = 0 := by
      ext i j
      simp [hZ, Matrix.mul_apply (M := P n), hcE, Matrix.one_apply, M]
    have hZl : Z.submatrix (rl n) id = 0 := by
      ext i j
      simp [hZ, Matrix.mul_apply (M := P n), hlE, hlowE]
    have hZu : Z.submatrix (ru n) id = 0 := by
      cases n with
      | zero => exact Matrix.ext fun a => isEmptyElim a
      | succ n =>
        have h0 : (M' n * Z).submatrix (rl n) id = 0 := by
          rw [hZ, Matrix.mul_sub, ← Matrix.mul_assoc, hM', Matrix.zero_mul, zero_sub,
            ← Matrix.mul_assoc]
          ext a j
          simp [Matrix.mul_apply (N := M (n + 1)), hlowE]
        have h1 : matchingBlock M' E n * Z.submatrix (ru (n + 1)) id = 0 := by
          ext a j
          have h2 := congrFun (congrFun h0 a) j
          simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq] at h2
          rw [← Equiv.sum_comp (E (n + 1)), Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
          have h3 : ∀ i, Z (E (n + 1) (Sum.inl i)) j = 0 := fun i =>
            congrFun (congrFun hZc i) j
          have h4 : ∀ i, Z (E (n + 1) (Sum.inr (Sum.inl i))) j = 0 := fun i =>
            congrFun (congrFun hZl i) j
          simpa [h3, h4, Matrix.mul_apply, matchingBlock, rl, ru] using h2
        have h2 := congrArg (fun B => (matchingBlock M' E n)⁻¹ * B) h1
        simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hu n)] using h2
    refine sub_eq_zero.1 (Matrix.ext fun y j => ?_)
    obtain ⟨y, rfl⟩ := (E n).surjective y
    rcases y with i | i | i
    · exact congrFun (congrFun hZc i) j
    · exact congrFun (congrFun hZl i) j
    · exact congrFun (congrFun hZu i) j
  have hM : ∀ n, M n * M (n + 1) = 0 := by
    intro n
    ext i j
    have h : M' n * P (n + 1) * M (n + 1) = 0 := by
      rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hM', Matrix.zero_mul]
    have h' := congrFun (congrFun h (rc n i)) j
    simpa [M, Matrix.mul_apply] using h'
  refine ⟨M, hM, P, hcomm, hc, hl, fun e e' m hm => ?_⟩
  refine abs_acyclicTorsion_eq_of_expansion_matrix M hM M' hM' P hcomm
    (fun n => (1 : Matrix (ι' n) (ι' n) F).submatrix id (ru n)) E (fun n => ?_) e e' m hm
  set A := (fromCols (P n) (fromCols (M' n * (1 : Matrix (ι' (n + 1)) (ι' (n + 1)) F).submatrix id
    (ru (n + 1))) ((1 : Matrix (ι' n) (ι' n) F).submatrix id (ru n)))).submatrix id (E n).symm
  have hA : A.submatrix (E n) (E n) = fromBlocks 1
      (fromCols ((M' n).submatrix (rc n) (ru (n + 1))) (0 : Matrix (ι n) (τ n) F))
      (fromRows (0 : Matrix (τ (n + 1)) (ι n) F) (X n))
      (fromBlocks (matchingBlock M' E n) (0 : Matrix (τ (n + 1)) (τ n) F)
        ((M' n).submatrix (ru n) (ru (n + 1))) 1) := by
    ext (i | i | i) (j | j | j) <;>
      simp [A, P, rc, ru, matchingBlock, Matrix.mul_apply, Matrix.one_apply]
  have hdet : A.det = (matchingBlock M' E n).det := by
    rw [← Matrix.det_submatrix_equiv_self (E n) A, hA, Matrix.det_fromBlocks_one₁₁,
      fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp only [Matrix.zero_mul, Matrix.mul_zero, neg_zero, add_zero]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [hdet]
  exact hL n

/-- **Torsion along a matching.**  A chain map `Φ` from `M'` to a complex `M₀` on the critical
indices that kills the upper indices, and whose block on the critical ones has determinant of
square `1`, keeps the acyclicity and the absolute value of the torsion. -/
theorem abs_acyclicTorsion_eq_of_matching (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F)
    (hM' : ∀ n, M' n * M' (n + 1) = 0) (E : ∀ n, ι n ⊕ (τ (n + 1) ⊕ τ n) ≃ ι' n)
    (hL : ∀ n, (matchingBlock M' E n).det * (matchingBlock M' E n).det = 1)
    (M₀ : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM₀ : ∀ n, M₀ n * M₀ (n + 1) = 0)
    (Φ : ∀ n, Matrix (ι n) (ι' n) F) (hΦ : ∀ n, Φ n * M' n = M₀ n * Φ (n + 1))
    (hup : ∀ n (i : ι n) (a : τ n), Φ n i (E n (Sum.inr (Sum.inr a))) = 0)
    (hcrit : ∀ n, ((Φ n).submatrix id fun i => E n (Sum.inl i)).det *
      ((Φ n).submatrix id fun i => E n (Sum.inl i)).det = 1)
    {N N' : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (e' : ∀ n, ι' n ≃ Fin (N' n)) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ((matrixComplex M' hM').Acyclic ↔ (matrixComplex M₀ hM₀).Acyclic) ∧
      ((matrixComplex M₀ hM₀).Acyclic →
        |acyclicTorsion (matrixComplex M' hM') (matrixBasis M' hM' e')| =
          |acyclicTorsion (matrixComplex M₀ hM₀) (matrixBasis M₀ hM₀ e)|) := by
  classical
  obtain ⟨M, hM, P, hP, hc, hl, hT⟩ := exists_reduced_of_matching M' hM' E hL
  obtain ⟨h1, h2⟩ := hT e e' m hm'
  have hQ : ∀ n, Φ n * P n = (Φ n).submatrix id fun i => E n (Sum.inl i) := by
    intro n
    ext x j
    rw [Matrix.mul_apply, ← Equiv.sum_comp (E n), Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hcj : ∀ i, P n (E n (Sum.inl i)) j = (1 : Matrix (ι n) (ι n) F) i j := fun i =>
      congrFun (congrFun (hc n) i) j
    have hlj : ∀ i, P n (E n (Sum.inr (Sum.inl i))) j = 0 := fun i =>
      congrFun (congrFun (hl n) i) j
    simp [hcj, hlj, hup, Matrix.one_apply]
  have hcomm : ∀ n, M₀ n * (Φ (n + 1) * P (n + 1)) = Φ n * P n * M n := fun n => by
    rw [← Matrix.mul_assoc, ← hΦ, Matrix.mul_assoc, hP, Matrix.mul_assoc]
  have h := abs_acyclicTorsion_eq_of_expansion_matrix (τ := fun _ => Empty) M hM M₀ hM₀
    (fun n => Φ n * P n) hcomm (fun _ => 0)
    (fun n => (Equiv.sumCongr (Equiv.refl (ι n)) (Equiv.sumEmpty Empty Empty)).trans
      (Equiv.sumEmpty (ι n) Empty))
    (fun n => by
      have : (fromCols (Φ n * P n) (fromCols (M₀ n * (0 : Matrix (ι (n + 1)) Empty F))
          (0 : Matrix (ι n) Empty F))).submatrix id
          ((Equiv.sumCongr (Equiv.refl (ι n)) (Equiv.sumEmpty Empty Empty)).trans
            (Equiv.sumEmpty (ι n) Empty)).symm =
          (Φ n).submatrix id fun i => E n (Sum.inl i) := by
        rw [← hQ]
        ext i j
        simp
      rw [this]
      exact hcrit n) e e m hm
  refine ⟨h1.trans h.1.symm, fun hac => ?_⟩
  have hac' := h.1.1 hac
  rw [h2 hac', h.2 hac']

end Torsion
