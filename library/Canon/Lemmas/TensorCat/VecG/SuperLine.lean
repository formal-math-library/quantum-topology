import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# The odd line of the pointed model of super vector spaces

In the category of `ℤ/2`-graded vector spaces with the Koszul sign, in the matrix model, the
braiding of the odd line with itself is `-𝟙`, and there are two classes of simple objects.
-/

universe u

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

namespace VecG

variable (k : Type u) [CommRing k]

/-- The braiding of the odd line of the model of super vector spaces with itself is `-𝟙`. -/
theorem braiding_single_sVec :
    (β_ (single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1))
      (single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1))).hom =
      -𝟙 _ := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  rw [mat_neg_apply]
  refine (mat_braiding_hom_swap (ζ := sVecCocycle k)
    (single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1))
    (single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1))
    PUnit.unit PUnit.unit).trans ?_
  rw [sVecCocycle_braid]
  have h : zsign k ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))) *
      (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)))) = -1 := zsign_one k
  refine (congrArg Units.val h).trans ?_
  rw [Units.val_neg, Units.val_one]
  exact (congrArg Neg.neg (mat_id_apply_self _ _)).symm

/-- The model of super vector spaces has two classes of simple objects. -/
theorem rank_sVec (k : Type u) [Field k] :
    rank (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) = 2 := by
  rw [rank_eq, Nat.card_eq_fintype_card]
  rfl

end VecG

end TensorCat
