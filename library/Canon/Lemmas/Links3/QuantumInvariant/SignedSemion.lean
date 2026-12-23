/-
Sums over the colours of an unknot for the semion category with a dimension `-1`.
-/
import Canon.Lemmas.DefectTQFT.AGS.ClassMonodromy
import Canon.Lemmas.Links3.Tangle.KnotValue

/-!
# The semion category with the dimension `-1`

In the semion category with the twist `-i` the two classes of simple objects have the dimensions `1`
and `-1`.  Sums over these two colours of a circle with a curl are computed here.

## Main results

* `Published3.SignedSemion.premodularDim_eq`, `Published3.SignedSemion.gaussSum_eq`: the dimension
  and the Gauss sums.
* `Published3.SignedSemion.finsum_curledCircle`: the values of a circle with a curl, summed with
  weights that depend on the dimensions of the colours.
-/

namespace Published3.SignedSemion

open CategoryTheory MonoidalCategory TensorCat SlicedTangle DefectTQFT groupCohomology

/-- The twist and the dimension of the two classes, in a sum. -/
theorem finsum_eq (F : ℂ → ℂ → ℂ) :
    ∑ᶠ a : VecG.SemionClass, F (twistScalar ℂ signedTwist a.out)
      (ribbonScalarDim ℂ signedTwist a.out) = F 1 1 + F (-Complex.I) (-1) := by
  rw [VecG.finsum_simpleClass_twist_trans_charAut]
  have h : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  rw [h, Finset.sum_pair VecG.one_ne_genTwo]
  simp [signTwo, VecG.semion_braid, VecG.one_ne_genTwo, VecG.imagUnit]

theorem premodularDim_eq : premodularDim ℂ signedTwist = 2 := by
  rw [isModular_signedSemion.1.premodularDim_eq, premodularDimAux]
  refine (finsum_eq fun _ d => d ^ 2).trans ?_
  norm_num

theorem gaussSum_eq (ε : ℤˣ) :
    TensorCat.gaussSum ℂ signedTwist ε = 1 + (-Complex.I) ^ (ε : ℤ) := by
  rw [isModular_signedSemion.1.gaussSum_eq, gaussSumAux]
  refine (finsum_eq fun t d => t ^ (ε : ℤ) * d ^ 2).trans ?_
  simp

/-- The values of a circle with a curl, summed over its two colours. -/
theorem finsum_curledCircle (positive : Bool) (F : ℂ → ℂ) :
    ∑ᶠ col : Unit → VecG.SemionClass, F (∏ c, ribbonScalarDim ℂ signedTwist (col c).out) *
        endScalar ℂ (X := 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
          ((curledCircle ((), true) positive : SlicedTangle (K := Empty) Empty.elim Empty.elim [] []
            ).evaluation signedTwist (fun c => (col c).out) isEmptyElim) =
      F 1 - F (-1) * (-Complex.I) ^ (if positive then 1 else -1 : ℤ) := by
  refine Eq.trans ?_ ((finsum_eq fun t d =>
    F d * (t ^ (if positive then 1 else -1 : ℤ) * d)).trans ?_)
  · rw [← finsum_comp_equiv (Equiv.funUnique Unit VecG.SemionClass)]
    congr 1
    funext col
    rw [Fintype.prod_unique]
    exact congrArg _ (KnotValue.endScalar_curledCircle (bot := (Empty.elim : Empty → _))
      (top := Empty.elim) (fun c => (col c).out) isEmptyElim isModular_signedSemion.1 () positive)
  · simp [sub_eq_add_neg]

end Published3.SignedSemion
