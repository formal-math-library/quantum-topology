import Canon.Lemmas.Links3.Proofs.QuantumGroup.DeterminantVector
import Canon.Lemmas.Links3.QuantumGroup.VectorExchange

/-!
# The Hecke algebra on words and on tensor powers

The Hecke algebra acts on the comodule of words over the quantised coordinate ring of `SL_n` and on
the tensor power of the vector comodule. The isomorphism of the two comodules carries one action to
the other.

## Main result

* `Published3.Links.WordComodule.heckeEnd_comp_tensorPowIso`: the two actions agree.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.OqSL HeckeAlgebraB.TensorRep

universe u

namespace Published3.Links.WordComodule

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- The two actions agree on the generators of the Hecke algebra. -/
private theorem heckeEnd_T_comp (m : ℕ) (i : Fin (m - 1)) :
    QuantumGroup.OqSL.heckeEnd q n m (HeckeAlgebraB.T _ _ i) ≫ (tensorPowIso q n m).hom =
      (tensorPowIso q n m).hom ≫ VectorComodule.heckeEnd q n m (HeckeAlgebraB.T _ _ i) := by
  rw [VectorComodule.heckeEnd, KazhdanWenzl.heckeRep, HeckeAlgebraB.lift_T]
  refine FDComod.hom_ext (hom_ext_bas fun J => ?_)
  change FDComod.Hom.toLinearMap (tensorPowIso q n m).hom
      (wordRep q n m (HeckeAlgebraB.T _ _ i) (bas J)) =
    FDComod.Hom.toLinearMap (KazhdanWenzl.adjacent (VectorComodule.exchange q n) m i)
      (FDComod.Hom.toLinearMap (tensorPowIso q n m).hom (Finsupp.single J 1))
  rw [rep_T, op_bas, tensorPowIso_single,
    VectorComodule.adjacent_word q m i J (posL i) (posR i) rfl rfl, map_add, map_smul, map_smul,
    bas, bas, tensorPowIso_single, tensorPowIso_single, smul_add, smul_smul, smul_smul]
  congr 2
  · rcases lt_trichotomy (J (posL i)) (J (posR i)) with h | h | h
    · simp [alpha, VectorRMatrix.diagCoeff, h, h.ne, h.not_gt]
    · simp [alpha, VectorRMatrix.diagCoeff, h, sq]
    · simp [alpha, VectorRMatrix.diagCoeff, h, h.ne', h.not_gt, sq, mul_sub]
  · simp [beta, VectorRMatrix.flipCoeff]

/-- **The two actions of the Hecke algebra agree**: the isomorphism of the comodule of words with
the tensor power of the vector comodule carries the action on words to the action on the tensor
power. -/
theorem heckeEnd_comp_tensorPowIso (m : ℕ)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    QuantumGroup.OqSL.heckeEnd q n m h ≫ (tensorPowIso q n m).hom =
      (tensorPowIso q n m).hom ≫ VectorComodule.heckeEnd q n m h := by
  induction h using HeckeAlgebraB.Induced.induction_left with
  | h1 =>
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  | hadd x y hx hy => rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, Linear.smul_comp, Linear.comp_smul, hx]
  | hmul i x hx =>
    rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, heckeEnd_T_comp,
      ← Category.assoc, hx, Category.assoc]

end Published3.Links.WordComodule
