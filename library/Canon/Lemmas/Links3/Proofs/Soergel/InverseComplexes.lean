import Canon.Lemmas.Soergel.Cartan.Inverse
import Canon.Published3.Soergel.InverseComplexes

/-!
# The Rouquier complexes of a simple reflection are inverse to each other

The proofs give two explicit homotopy equivalences, `Soergel.BimoduleComplex.cfpCfmData` and
`cfmCfpData`, between models of `F_s ⊗ F_s⁻¹` and `F_s⁻¹ ⊗ F_s` and the bimodule `R`.

## Main results

* `Published3.Links.InverseComplexes.areInverse_iff`: such equivalences exist if and only if `F_s`
  and `F_s⁻¹` are inverse to each other in the official sense.
* `Published3.Links.InverseComplexes.areInverse_cartan`: the two data are retractions onto `R`, and
  the complexes are inverse to each other.
-/

namespace Published3.Links.InverseComplexes

open Soergel BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n)

/-- The model of `F_s ⊗ F_s⁻¹`. -/
theorem positive_tensor_negative :
    HtpyEquiv ((cartanPositive k (C.rootRealization k) i).tensor
      (cartanNegative k (C.rootRealization k) i)) (CFp C i (CFm C i (regular k n))) :=
  ((HtpyEquiv.refl _).tensor ((HtpyEquiv.rightUnit _).symm.trans
    (cartanNegative_tensor k C i (regular k n)))).trans (cartanPositive_tensor k C i _)

/-- The model of `F_s⁻¹ ⊗ F_s`. -/
theorem negative_tensor_positive :
    HtpyEquiv ((cartanNegative k (C.rootRealization k) i).tensor
      (cartanPositive k (C.rootRealization k) i)) (CFm C i (CFp C i (regular k n))) :=
  ((HtpyEquiv.refl _).tensor ((HtpyEquiv.rightUnit _).symm.trans
    (cartanPositive_tensor k C i (regular k n)))).trans (cartanNegative_tensor k C i _)

/-- **Inverse complexes.** The complexes `F_s` and `F_s⁻¹` are inverse to each other if and only if
there are homotopy equivalences between the models of their two products and `R`. -/
theorem areInverse_iff :
    Published3.InverseComplexes.AreInverse (cartanPositive k (C.rootRealization k) i)
        (cartanNegative k (C.rootRealization k) i) ↔
      Nonempty (HtpyData (CFp C i (CFm C i (regular k n))) (regular k n)) ∧
        Nonempty (HtpyData (CFm C i (CFp C i (regular k n))) (regular k n)) := by
  rw [Published3.InverseComplexes.AreInverse, ← htpyEquiv_iff_homotopyEquivalent,
    ← htpyEquiv_iff_homotopyEquivalent]
  exact and_congr
    ⟨(positive_tensor_negative C i).symm.trans, (positive_tensor_negative C i).trans⟩
    ⟨(negative_tensor_positive C i).symm.trans, (negative_tensor_positive C i).trans⟩

/-- **The data of the proofs.** They retract the models of `F_s ⊗ F_s⁻¹` and `F_s⁻¹ ⊗ F_s` onto `R`,
up to homotopy, so the complexes `F_s` and `F_s⁻¹` are inverse to each other. -/
theorem areInverse_cartan :
    Published3.InverseComplexes.AreInverse (cartanPositive k (C.rootRealization k) i)
        (cartanNegative k (C.rootRealization k) i) ∧
      (cfpCfmData (k := k) C i).f ∘ₗ (cfpCfmData C i).g = LinearMap.id ∧
      (cfmCfpData (k := k) C i).f ∘ₗ (cfmCfpData C i).g = LinearMap.id := by
  refine ⟨(areInverse_iff C i).2 ⟨⟨cfpCfmData C i⟩, ⟨cfmCfpData C i⟩⟩, LinearMap.ext fun v => ?_,
    LinearMap.ext fun v => ?_⟩
  · simpa [cfpCfmData, sub_eq_zero] using (cfpCfmData C i).fg v
  · simpa [cfmCfpData, sub_eq_zero] using (cfmCfpData C i).fg v

end Published3.Links.InverseComplexes
