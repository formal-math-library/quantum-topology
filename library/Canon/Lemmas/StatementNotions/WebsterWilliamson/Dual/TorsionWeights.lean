import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.TorsionKernels
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves

/-!
# The weights of sheaves up to torsion

Let a natural number kill the kernel of a map of Weil sheaves. Then the weights of the target are
weights of the source.

## Main results

* `WebsterWilliamson.HasStalkWeights.of_embedsUpTo`
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {V W : WeilSystem S F O}
  {U : Set ℤ}

/-- The weights of the source of a map with a torsion kernel. -/
theorem HasStalkWeights.of_embedsUpTo (h : HasStalkWeights W U) {c : ℕ} (hc : c ≠ 0)
    (hV : EmbedsUpTo (c : O) V W) : HasStalkWeights V U := fun P n g hn α hα ↦ by
  obtain ⟨f, hf⟩ := hV
  obtain hα | hα := withEigenvalue_frobeniusStalk_of_shortExact g
    (T := .mk _ _ (cokernel.condition (kernel.ι f))) { exact := ShortComplex.exact_cokernel _ } hα
  · have h₀ : c • 𝟙 (kernel f) = 0 := (cancel_mono (kernel.ι f)).1 (by
      rw [zero_comp, Preadditive.nsmul_comp, Category.id_comp, ← hf _ (kernel.condition f),
        Nat.cast_smul_eq_nsmul])
    exact (hasStalkWeights_of_isZero (isZero_zero _) U).of_comp_eq (i := 0) (p := 0) hc
      (comp_zero.trans h₀.symm) P n g hn α hα
  · exact h P n g hn α (withEigenvalue_frobeniusStalk_of_mono g (Abelian.factorThruCoimage f) hα)

end WebsterWilliamson
