import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Intertwiner
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLPair
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.KronFin
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.WordPower

/-!
# Intertwiners of tensor powers, and models of a cup datum

A model of a cup datum `D` is a unitary `u` whose
intertwiners between tensor powers are exactly the Temperley–Lieb operators of `D`.
-/

namespace FreeOrth

open Matrix
open scoped Kronecker

variable {A : Type*} [Ring A] {n k k' l l' m m' : ℕ}

variable [Algebra ℂ A]

/-- Tensor products of intertwiners between powers intertwine the powers. -/
theorem tens_mem_intertwiners {u : Matrix (Fin n) (Fin n) A} {x : TMat n k l} {y : TMat n k' l'}
    (hx : x ∈ intertwiners (wordPow u k) (wordPow u l))
    (hy : y ∈ intertwiners (wordPow u k') (wordPow u l')) :
    tens x y ∈ intertwiners (wordPow u (k + k')) (wordPow u (l + l')) := by
  have h := submatrix_mem_intertwiners (Fin.appendEquiv k k' (α := Fin n)).symm
    (Fin.appendEquiv l l' (α := Fin n)).symm (kronecker_mem_intertwiners hx hy)
  rw [← wordPow_add, ← wordPow_add] at h
  convert h using 1
  refine ext_append fun I I' J J' => ?_
  simp [Fin.appendEquiv]

/-- Transport respects intertwiners between powers. -/
theorem castM_mem_intertwiners (h : k = k') (h' : l = l') {u : Matrix (Fin n) (Fin n) A}
    {x : TMat n k l} (hx : x ∈ intertwiners (wordPow u k) (wordPow u l)) :
    castM h h' x ∈ intertwiners (wordPow u k') (wordPow u l') := by
  subst h h'
  exact hx

omit [Algebra ℂ A] in
/-- Entries of a power with two factors. -/
theorem wordPow_two_apply (u : Matrix (Fin n) (Fin n) A) (I J : Fin 2 → Fin n) :
    wordPow u 2 I J = u (I 0) (J 0) * u (I 1) (J 1) := by
  simp [wordPow_apply, List.ofFn_succ]

/-- The cup vector intertwines when `u mat uᵀ = mat`. -/
theorem cupVec_mem_intertwiners (D : CupData n) {u : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, ∑ a, ∑ b, D.mat a b • (u i a * u j b) = algebraMap ℂ A (D.mat i j)) :
    D.cupVec ∈ intertwiners (wordPow u 0) (wordPow u 2) := by
  rw [mem_intertwiners, wordPow_zero, Matrix.mul_one]
  ext I J
  rw [Matrix.mul_apply, scalarMat_apply, sum_append (k := 1) (k' := 1)]
  simp only [CupData.cupVec, Matrix.of_apply]
  rw [← h (I 0) (I 1)]
  refine ((Equiv.funUnique (Fin 1) (Fin n)).sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine ((Equiv.funUnique (Fin 1) (Fin n)).sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wordPow_two_apply, scalarMat_apply, ← Algebra.commutes, ← Algebra.smul_def]
  rfl

section Star

variable [StarRing A]

variable [StarModule ℂ A]

/-- Temperley–Lieb operators intertwine the powers of a unitary fixing the cup vector. -/
theorem TL_le_intertwiners {D : CupData n} {u : Matrix (Fin n) (Fin n) A}
    (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hcup : D.cupVec ∈ intertwiners (wordPow u 0) (wordPow u 2)) (k l : ℕ) :
    TL D k l ≤ intertwiners (wordPow u k) (wordPow u l) := by
  intro x hx
  change TLPair D D x x at hx
  suffices H : ∀ {k l : ℕ} {x y : TMat n k l}, TLPair D D x y →
      x ∈ intertwiners (wordPow u k) (wordPow u l) from H hx
  intro k l x y h
  induction h with
  | one k => exact one_mem_intertwiners _
  | cup => exact hcup
  | adjoint _ ih =>
    exact conjTranspose_mem_intertwiners (wordPow_mem_unitary _ hu _) (wordPow_mem_unitary _ hu _)
      ih
  | comp _ _ ih ih' => exact mul_mem_intertwiners ih ih'
  | tensor _ _ ih ih' => exact tens_mem_intertwiners ih ih'
  | cast h h' _ ih => exact castM_mem_intertwiners h h' ih
  | zero k l => exact zero_mem _
  | add _ _ ih ih' => exact add_mem ih ih'
  | smul z _ ih => exact Submodule.smul_mem _ z ih

/-- A unitary `u` whose intertwiners between tensor powers are exactly the Temperley–Lieb
operators of `D`. -/
structure IsTLModel (D : CupData n) (u : Matrix (Fin n) (Fin n) A) : Prop where
  unitary : u ∈ _root_.unitary (Matrix (Fin n) (Fin n) A)
  le_intertwiners : ∀ k l, TL D k l ≤ intertwiners (wordPow u k) (wordPow u l)
  intertwiners_le : ∀ k l, intertwiners (wordPow u k) (wordPow u l) ≤ TL D k l

end Star

/-- Tensor products of frames intertwine numbered Kronecker products with powers. -/
theorem kronM_mem_intertwiners {u : Matrix (Fin n) (Fin n) A} {v : Matrix (Fin m) (Fin m) A}
    {w : Matrix (Fin m') (Fin m') A} {X : Matrix (Fin k → Fin n) (Fin m) ℂ}
    {Y : Matrix (Fin k' → Fin n) (Fin m') ℂ} (hX : X ∈ intertwiners v (wordPow u k))
    (hY : Y ∈ intertwiners w (wordPow u k')) :
    kronM X Y ∈ intertwiners (finKron v w) (wordPow u (k + k')) := by
  have h := submatrix_mem_intertwiners finProdFinEquiv.symm
    (Fin.appendEquiv k k' (α := Fin n)).symm (kronecker_mem_intertwiners hX hY)
  rw [← wordPow_add] at h
  exact h

end FreeOrth
