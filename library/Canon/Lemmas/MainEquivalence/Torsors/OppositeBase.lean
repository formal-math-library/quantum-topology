import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.PositiveSystem
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive

/-!
# The opposite base

## Main results

* `RootPairing.Base.exists_isPos_iff_not`: the negative roots are the positive ones of a base.
* `RootPairing.Base.height_eq_neg`: heights change their sign.
-/

namespace RootPairing.Base

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}

/-- **Heights for the opposite base.** -/
theorem height_eq_neg {b b' : P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i) (i : ι) :
    b'.height i = -b.height i := by
  let := P.indexNeg
  have h : ∑ᶠ (j) (_ : b'.IsPos j), P.coroot j = -∑ᶠ (j) (_ : b.IsPos j), P.coroot j := by
    rw [← finsum_neg_distrib]
    refine (finsum_comp_equiv (Equiv.neg ι)).symm.trans (finsum_congr fun j => ?_)
    simp only [Equiv.neg_apply, hb', IsPos.neg_iff_not, not_not]
    by_cases hj : b.IsPos j
    · simp [hj]
    · simp [hj]
  have h1 := b'.toLinearMap_root_sum_posCoroot i
  rw [h, map_neg, b.toLinearMap_root_sum_posCoroot] at h1
  omega

/-- **The opposite base.** -/
theorem exists_isPos_iff_not [P.IsReduced] (b : P.Base) :
    ∃ b' : P.Base, ∀ i, b'.IsPos i ↔ ¬ b.IsPos i := by
  let := P.indexNeg
  refine exists_base_isPos_iff (S := {i | ¬ b.IsPos i}) (fun i hi j hj m hm hpos => ?_) fun i => ?_
  · have := b.height_add hm
    simp only [Set.mem_ofPred_eq, isPos_iff] at hi hj hpos
    omega
  · change ¬b.IsPos i ↔ ¬¬b.IsPos (-i)
    rw [not_not]
    exact (IsPos.neg_iff_not b i).symm

end RootPairing.Base
