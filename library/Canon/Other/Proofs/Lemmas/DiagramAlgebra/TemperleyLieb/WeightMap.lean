import Canon.Other.Proofs.Lemmas.DiagramAlgebra.MatchingWeight
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor

/-!
# The representation of the Temperley–Lieb category by a snake pair

Two forms that straighten each other send each morphism of the Temperley–Lieb category, with their
contraction as loop value, to a matrix, stacking to the product and juxtaposition to the Kronecker
product.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory PlanarMatching

variable {n m k n' m' : ℕ} {R : Type*} [CommRing R] {L : Type*} [Fintype L] [DecidableEq L]
  (c d : L → L → R)

/-- The matrix of a morphism: on each diagram the matrix of its matching. -/
def weightMap :
    (TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m) →ₗ[R]
      Matrix (Fin n → L) (Fin m → L) R :=
  (basis (loopValue c d) n m).constr R (weightMatrix c d)

@[simp] theorem weightMap_diagram (D : PlanarMatching n m) :
    weightMap c d (diagram (loopValue c d) D) = weightMatrix c d D := by
  rw [← basis_apply, weightMap, Module.Basis.constr_basis]

variable {c d}

/-- Stacking goes to the product of matrices. -/
theorem weightMap_comp (h : IsSnakePair c d)
    (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m)
    (g : TLCat.of (loopValue c d) m ⟶ TLCat.of (loopValue c d) k) :
    weightMap c d (f ≫ g) = weightMap c d f * weightMap c d g := by
  induction f using hom_induction with
  | h0 => simp
  | hadd f f' hf hf' => simp [Preadditive.add_comp, hf, hf', Matrix.add_mul]
  | hsingle D a =>
    induction g using hom_induction with
    | h0 => simp
    | hadd g g' hg hg' =>
      rw [Preadditive.comp_add, map_add, map_add, hg, hg', Matrix.mul_add]
    | hsingle E b =>
      rw [Linear.smul_comp, Linear.comp_smul, diagram_comp]
      simp [weightMatrix_comp h, smul_smul, mul_left_comm]

/-- Juxtaposition goes to the Kronecker product of matrices. -/
theorem weightMap_tensorHom (f : TLCat.of (loopValue c d) n ⟶ TLCat.of (loopValue c d) m)
    (g : TLCat.of (loopValue c d) n' ⟶ TLCat.of (loopValue c d) m') (s : Fin n → L)
    (s' : Fin n' → L) (t : Fin m → L) (t' : Fin m' → L) :
    weightMap c d (tensorHom (loopValue c d) f g) (Fin.append s s') (Fin.append t t') =
      weightMap c d f s t * weightMap c d g s' t' := by
  rw [tensorHom_eq]
  induction f using hom_induction with
  | h0 => simp
  | hadd f f' hf hf' => simp [hf, hf', add_mul]
  | hsingle D a =>
    induction g using hom_induction with
    | h0 => simp
    | hadd g g' hg hg' =>
      rw [map_add, map_add, Matrix.add_apply, hg, hg', map_add, Matrix.add_apply, mul_add]
    | hsingle E b =>
      simp [tensorHomBilin_diagram, weightMatrix_tensor]
      ring

end Canon.TL
