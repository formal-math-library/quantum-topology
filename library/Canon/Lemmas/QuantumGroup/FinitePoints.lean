import Canon.Analysis.CStarAlgebra.MinTensor
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Subalgebra

/-!
# Functions on finitely many points with a binary operation

For an operation on a finite set `M` the `*`-homomorphism `f ↦ ∑ f (x y) • e_x ⊗ e_y` is a
comultiplication on the functions on `M`.  Groups give compact quantum groups; other operations
give examples that break one axiom at a time.
-/

noncomputable section

open scoped TensorProduct

namespace FinitePoints

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The indicator function of a point. -/
def e (x : M) : M → ℂ := Pi.single x 1

omit [Fintype M] in
/-- The indicators of points are orthogonal idempotents. -/
theorem e_mul_e (x y : M) : e x * e y = if x = y then e x else 0 := by
  split_ifs with h
  · subst h
    ext z
    by_cases hz : z = x <;> simp [e, hz]
  · ext z
    by_cases hz : z = x
    · subst hz
      simp [e, Pi.single_eq_of_ne h]
    · simp [e, Pi.single_eq_of_ne hz]

omit [Fintype M] in
/-- The indicator of a point is self-adjoint. -/
theorem star_e (x : M) : star (e x) = e x := by
  ext z
  by_cases hz : z = x <;> simp [e, hz]

/-- The indicators of all points sum to one. -/
theorem sum_e : ∑ x : M, e x = 1 := by
  ext z
  simp [e, Finset.sum_apply, Pi.single_apply]

/-- A function is the combination of the indicators with its values as coefficients. -/
theorem eq_sum_smul_e (f : M → ℂ) : f = ∑ x, f x • e x := by
  ext z
  simp [e, Finset.sum_apply, Pi.single_apply]

variable {B : Type} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

/-- A family of orthogonal projections with sum one, indexed by the pairs of points. -/
structure IsPartition (E : M → M → B) : Prop where
  mul_eq : ∀ x y x' y', E x y * E x' y' = if x = x' ∧ y = y' then E x y else 0
  star_eq : ∀ x y, star (E x y) = E x y
  sum_eq : ∑ x, ∑ y, E x y = 1

/-- The homomorphism `f ↦ ∑ f (x y) • E x y` of an operation and a partition. -/
def pointHom (op : M → M → M) (E : M → M → B) (hE : IsPartition E) : (M → ℂ) →⋆ₐ[ℂ] B where
  toFun f := ∑ x, ∑ y, f (op x y) • E x y
  map_one' := by simp [hE.sum_eq]
  map_zero' := by simp
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    simp only [Pi.mul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · rw [hE.mul_eq, if_pos ⟨rfl, rfl⟩]
    · intro y' _ hy
      simp [hE.mul_eq, hy]
    · simp
    · intro x' _ hx
      exact Finset.sum_eq_zero fun y' _ => by simp [hE.mul_eq, hx]
    · simp
  commutes' c := by
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, ← Finset.smul_sum,
      hE.sum_eq, Algebra.algebraMap_eq_smul_one]
  map_star' f := by simp [star_sum, star_smul, hE.star_eq]

/-- The homomorphism of an operation and a partition is the sum of `f (x y) • E x y`. -/
theorem pointHom_apply (op : M → M → M) (E : M → M → B) (hE : IsPartition E) (f : M → ℂ) :
    pointHom op E hE f = ∑ x, ∑ y, f (op x y) • E x y := rfl

/-- The elementary tensors of two points. -/
def pairTensor (x y : M) : CStarMinTensor (M → ℂ) (M → ℂ) := CStarMinTensor.tmul (e x) (e y)

/-- The elementary tensors of pairs of points form a partition. -/
theorem isPartition_pairTensor : IsPartition (pairTensor (M := M)) where
  mul_eq x y x' y' := by
    rw [pairTensor, pairTensor, CStarMinTensor.tmul_mul_tmul, e_mul_e, e_mul_e]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;>
      simp [hx, hy, CStarMinTensor.tmul, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero]
  star_eq x y := by rw [pairTensor, CStarMinTensor.star_tmul, star_e, star_e]
  sum_eq := by
    simp only [pairTensor, CStarMinTensor.tmul, ← map_sum, ← TensorProduct.tmul_sum,
      ← TensorProduct.sum_tmul, sum_e]
    exact map_one _

/-- The comultiplication of an operation, with values in the minimal tensor product. -/
def comul (op : M → M → M) : (M → ℂ) →⋆ₐ[ℂ] CStarMinTensor (M → ℂ) (M → ℂ) :=
  pointHom op pairTensor isPartition_pairTensor

/-- The indicator of a point in the whole algebra, seen as a `*`-subalgebra. -/
def eTop (x : M) : (⊤ : StarSubalgebra ℂ (M → ℂ)) := ⟨e x, StarSubalgebra.mem_top⟩

/-- The algebraic tensors of pairs of indicators form a partition. -/
theorem isPartition_eTop : IsPartition fun x y : M => eTop x ⊗ₜ[ℂ] eTop y where
  mul_eq x y x' y' := by
    have h : ∀ a b : M, eTop a * eTop b = if a = b then eTop a else 0 := fun a b => by
      refine Subtype.ext ((e_mul_e a b).trans ?_)
      split_ifs <;> rfl
    rw [Algebra.TensorProduct.tmul_mul_tmul, h, h]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy]
  star_eq x y := by
    rw [TensorProduct.star_tmul, show star (eTop x) = eTop x from Subtype.ext (star_e x),
      show star (eTop y) = eTop y from Subtype.ext (star_e y)]
  sum_eq := by
    have h : ∑ x : M, eTop x = 1 := Subtype.ext (by simpa [eTop] using sum_e)
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, h]
    rfl

/-- The comultiplication of an operation, with values in the algebraic tensor square. -/
def algComul (op : M → M → M) : (⊤ : StarSubalgebra ℂ (M → ℂ)) →⋆ₐ[ℂ]
    (⊤ : StarSubalgebra ℂ (M → ℂ)) ⊗[ℂ] (⊤ : StarSubalgebra ℂ (M → ℂ)) :=
  (pointHom op _ isPartition_eTop).comp (⊤ : StarSubalgebra ℂ (M → ℂ)).subtype

/-- The algebraic comultiplication sends `f` to the sum of `f (x y) • e_x ⊗ e_y`. -/
theorem algComul_apply (op : M → M → M) (f : (⊤ : StarSubalgebra ℂ (M → ℂ))) :
    algComul op f = ∑ x, ∑ y, (f : M → ℂ) (op x y) • (eTop x ⊗ₜ[ℂ] eTop y) := rfl

/-- The algebraic comultiplication of an indicator function. -/
theorem algComul_eTop (op : M → M → M) (z : M) :
    algComul op (eTop z) = ∑ x, ∑ y, if op x y = z then eTop x ⊗ₜ[ℂ] eTop y else 0 := by
  refine (algComul_apply op _).trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl
    fun y _ => ?_)
  split_ifs with h <;> simp [eTop, e, h]

/-- The algebraic comultiplication agrees with the one into the minimal tensor product. -/
theorem ofAlgTensor_algComul (op : M → M → M) (f : (⊤ : StarSubalgebra ℂ (M → ℂ))) :
    CStarMinTensor.ofAlgTensor (M → ℂ) (M → ℂ)
      (TensorProduct.map (⊤ : StarSubalgebra ℂ (M → ℂ)).subtype.toAlgHom.toLinearMap
        (⊤ : StarSubalgebra ℂ (M → ℂ)).subtype.toAlgHom.toLinearMap (algComul op f)) =
      comul op f := by
  simp only [algComul_apply, map_sum, map_smul, TensorProduct.map_tmul]
  rfl

/-- Evaluation at a point, on the whole algebra seen as a `*`-subalgebra. -/
def evalTop (x : M) : (⊤ : StarSubalgebra ℂ (M → ℂ)) →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : M => ℂ) x).comp (⊤ : StarSubalgebra ℂ (M → ℂ)).subtype.toAlgHom

end FinitePoints

end
