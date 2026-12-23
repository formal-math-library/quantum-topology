/-
Denominators in Lusztig's algebra `f`.
-/
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.IntegralFormBaseChange

/-!
# Denominators in Lusztig's algebra `f`

Lusztig's algebra `f` of a Cartan datum is spanned over `ℚ(q)` by the monomials `θ_w` in the
generators `θ_i`, and every element of `ℚ(q)` has a nonzero denominator in `ℤ[q, q⁻¹]`.  Hence
every element of `f` has a nonzero multiple in the span over `ℤ[q, q⁻¹]` of the monomials
(`KLRAlgebra.exists_smul_mem_span_word`).  This reduces identities in a torsion-free module
over `ℤ[q, q⁻¹]` between values at elements of the integral form of `f` to the monomials.
-/

universe u

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} (C : CartanDatum I)

/-- Every element of Lusztig's algebra `f` has a nonzero multiple in the span over
`ℤ[q, q⁻¹]` of the monomials `θ_w`. -/
theorem exists_smul_mem_span_word (x : LusztigAlgebraB C) :
    ∃ s : laurentSubalgebra ℤ ℚ, s ≠ 0 ∧ s • x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      (Set.range fun w : List I => LusztigAlgebraB.mk C (LusztigFree.word w)) := by
  obtain ⟨a, rfl⟩ := LusztigAlgebraB.mk_surjective C x
  induction a using LusztigFree.induction_word with
  | hw w =>
    refine ⟨1, one_ne_zero, ?_⟩
    rw [one_smul]
    exact Submodule.subset_span ⟨w, rfl⟩
  | hadd a b ha hb =>
    obtain ⟨s, hs, ha⟩ := ha
    obtain ⟨t, ht, hb⟩ := hb
    refine ⟨t * s, mul_ne_zero ht hs, ?_⟩
    rw [map_add, smul_add, mul_smul, mul_comm t s, mul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb)
  | hsmul c a ha =>
    obtain ⟨s, hs, ha⟩ := ha
    obtain ⟨d, hd, e, he⟩ := exists_mul_mem_laurentSubalgebra ℤ ℚ c
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hd (map_zero _)
    refine ⟨d * s, mul_ne_zero hd0 hs, ?_⟩
    have h1 : (d * s) • LusztigAlgebraB.mk C (c • a) = e • s • LusztigAlgebraB.mk C a := by
      have he' : (e : RatFunc ℚ) = (d : RatFunc ℚ) * c := he
      show ((d * s : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) • LusztigAlgebraB.mk C (c • a) =
        (e : RatFunc ℚ) • (s : RatFunc ℚ) • LusztigAlgebraB.mk C a
      rw [map_smul, smul_smul, smul_smul, he']
      congr 1
      push_cast
      ring
    rw [h1]
    exact Submodule.smul_mem _ _ ha

end KLRAlgebra
