/-
The braiding of the vector representation of quantum gl(N) in the basis of words.
-/
import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.QuantumGroup.JimboRMatrix
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The braiding of the vector representation in the basis of words

The tensor power `V^{⊗k}` of `V = R^N` has a basis indexed by the words of length `k` in the letters
`0, …, N - 1`, over any commutative ring `R`.

* `Published3.WordCoordinates.wordBasis`: this basis.
* `Published3.WordCoordinates.adjacentOperator_wordBasis`,
  `Published3.WordCoordinates.repr_adjacentOperator`: Jimbo's R-matrix at two neighbouring factors,
  on the basis and on the coordinates.
-/

open scoped TensorProduct

namespace Published3.WordCoordinates

variable {R : Type*} [CommRing R] {N k : ℕ}

/-- The basis of the tensor power of `R^N` given by the words with letters below `N`. -/
noncomputable def wordBasis (R : Type*) [CommRing R] (N k : ℕ) :
    Module.Basis (Fin k → Fin N) R (⨂[R]^k (Fin N → R)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun R (Fin N)

/-- The first of two neighbouring factors. -/
def left (i : Fin (k - 1)) : Fin k := ⟨i, by omega⟩

/-- The second of two neighbouring factors. -/
def right (i : Fin (k - 1)) : Fin k := ⟨i + 1, by omega⟩

/-- Jimbo's R-matrix on two basis vectors. -/
theorem jimboRMatrix_basis (q : Rˣ) (a b : Fin N) :
    QuantumGroup.jimboRMatrix q N (Pi.basisFun R (Fin N) a ⊗ₜ[R] Pi.basisFun R (Fin N) b) =
      if a = b then (q : R) • (Pi.basisFun R (Fin N) a ⊗ₜ[R] Pi.basisFun R (Fin N) b)
      else Pi.basisFun R (Fin N) b ⊗ₜ[R] Pi.basisFun R (Fin N) a +
        if b < a then ((q : R) - ((q⁻¹ : Rˣ) : R)) •
          (Pi.basisFun R (Fin N) a ⊗ₜ[R] Pi.basisFun R (Fin N) b) else 0 := by
  rw [← Module.Basis.tensorProduct_apply, QuantumGroup.jimboRMatrix, Module.Basis.constr_basis]
  simp [Module.Basis.tensorProduct_apply]

/-- The braiding of two neighbouring factors on the tensor of a word. -/
theorem adjacentOperator_wordBasis (q : Rˣ) (i : Fin (k - 1)) (f : Fin k → Fin N) :
    TensorPower.adjacentOperator R (Fin N → R) k i (QuantumGroup.jimboRMatrix q N)
        (wordBasis R N k f) =
      if f (left i) = f (right i) then (q : R) • wordBasis R N k f
      else wordBasis R N k (f ∘ Equiv.swap (left i) (right i)) +
        if f (right i) < f (left i) then ((q : R) - ((q⁻¹ : Rˣ) : R)) • wordBasis R N k f
        else 0 := by
  have hne : left i ≠ right i := Fin.ne_of_val_ne (by simp [left, right])
  have hput : ∀ x y : Fin N, TensorPower.insertTwo hne (fun j => Pi.basisFun R (Fin N) (f j))
      (Pi.basisFun R (Fin N) x ⊗ₜ[R] Pi.basisFun R (Fin N) y) =
      wordBasis R N k (Function.update (Function.update f (left i) x) (right i) y) := by
    intro x y
    rw [TensorPower.insertTwo_tmul, wordBasis, Basis.piTensorProduct_apply]
    congr 1
    funext j
    rw [← Function.comp_def (Pi.basisFun R (Fin N)) f, ← Function.comp_update,
      ← Function.comp_update, Function.comp_apply]
  have hself : Function.update (Function.update f (left i) (f (left i))) (right i) (f (right i)) =
      f := by simp
  have hswap : Function.update (Function.update f (left i) (f (right i))) (right i) (f (left i)) =
      f ∘ Equiv.swap (left i) (right i) := by
    funext j
    simp only [Function.update_apply, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2 h2 <;> simp_all
  conv_lhs => rw [wordBasis, Basis.piTensorProduct_apply]
  rw [TensorPower.adjacentOperator_tprod i hne rfl rfl, jimboRMatrix_basis]
  split_ifs with h h' <;> simp only [map_smul, map_add, map_zero, hput, hself, hswap]

/-- The exchange of two neighbouring letters is an involution. -/
theorem comp_swap_swap (w : Fin k → Fin N) (a b : Fin k) :
    (w ∘ Equiv.swap a b) ∘ Equiv.swap a b = w := by
  funext j
  simp

/-- The braiding of two neighbouring factors on the coordinates of a tensor. -/
theorem repr_adjacentOperator (q : Rˣ) (i : Fin (k - 1)) (t : ⨂[R]^k (Fin N → R))
    (w : Fin k → Fin N) :
    (wordBasis R N k).repr
        (TensorPower.adjacentOperator R (Fin N → R) k i (QuantumGroup.jimboRMatrix q N) t) w =
      if w (left i) = w (right i) then (q : R) * (wordBasis R N k).repr t w
      else (wordBasis R N k).repr t (w ∘ Equiv.swap (left i) (right i)) +
        if w (right i) < w (left i) then
          ((q : R) - ((q⁻¹ : Rˣ) : R)) * (wordBasis R N k).repr t w
        else 0 := by
  classical
  let c := fun w => (wordBasis R N k).coord w
  have key : (c w).comp
      (TensorPower.adjacentOperator R (Fin N → R) k i (QuantumGroup.jimboRMatrix q N)) =
      if w (left i) = w (right i) then (q : R) • c w
      else c (w ∘ Equiv.swap (left i) (right i)) +
        if w (right i) < w (left i) then ((q : R) - ((q⁻¹ : Rˣ) : R)) • c w else 0 := by
    refine (wordBasis R N k).ext fun f => ?_
    have hf : f ∘ Equiv.swap (left i) (right i) = w ↔ f = w ∘ Equiv.swap (left i) (right i) :=
      ⟨fun h => by rw [← h, comp_swap_swap], fun h => by rw [h, comp_swap_swap]⟩
    rw [LinearMap.comp_apply, adjacentOperator_wordBasis]
    by_cases h1 : f = w
    · subst h1
      split_ifs <;> simp [c, Finsupp.single_apply, hf]
    · have hcw : c w (wordBasis R N k f) = 0 := by simp [c, h1]
      by_cases h2 : f = w ∘ Equiv.swap (left i) (right i)
      · have hne : w (left i) ≠ w (right i) := fun h => h1 (h2.trans (funext fun j => by
          simp only [Function.comp_apply, Equiv.swap_apply_def]
          split_ifs with h3 h4
          · rw [h3, h]
          · rw [h4, h]
          · rfl))
        have hne' : f (left i) ≠ f (right i) := by simpa [h2] using hne.symm
        rw [if_neg hne, if_neg hne', map_add, hf.2 h2]
        split_ifs <;> simp [c, h1, ← h2]
      · have hcs : c w (wordBasis R N k (f ∘ Equiv.swap (left i) (right i))) = 0 := by
          simp [c, hf, h2]
        have hcs' : c (w ∘ Equiv.swap (left i) (right i)) (wordBasis R N k f) = 0 := by
          simp [c, h2]
        split_ifs <;> simp [hcw, hcs, hcs']
  have := LinearMap.congr_fun key t
  split_ifs at this ⊢ <;> simpa [c] using this

end Published3.WordCoordinates
