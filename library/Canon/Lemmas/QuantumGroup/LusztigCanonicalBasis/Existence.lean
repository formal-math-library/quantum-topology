/-
Existence of a canonical basis up to signs of Lusztig's algebra `f`.
-/
import Canon.Lemmas.Crystal.Global.Comparison
import Canon.Lemmas.Crystal.Global.Step
import Canon.Lemmas.Crystal.Loop.Output

/-!
# Existence of the canonical basis of `f`

For every Cartan datum, Kashiwara's lower global basis of `f`, which is Lusztig's canonical
basis, is a basis of the integral form `A_f` over `ℤ[q, q⁻¹]` that contains `1`, is fixed by the
bar involution and is almost orthonormal
(`QuantumGroup.LusztigAlgebra.isCanonicalBasisUpToSign_globalBasis`,
`QuantumGroup.LusztigAlgebra.isCanonicalBasisUpToSign_canonicalBasis`).
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- **The global basis is a canonical basis up to signs.**  Kashiwara's lower global basis of
`f` is a basis of the integral form `A_f` over `ℤ[q, q⁻¹]`, fixed by the bar involution and
almost orthonormal for Lusztig's form. -/
theorem isCanonicalBasisUpToSign_globalBasis : IsCanonicalBasisUpToSign C (globalBasis C) := by
  have hort := isAlmostOrthonormal_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)
  refine ⟨?_, span_int_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C),
    fun b hb => hb.2.2.1, hort⟩
  exact hort.linearIndependent.restrict_scalars' (laurentSubalgebra ℤ ℚ)

/-- **Lusztig's canonical basis is a canonical basis up to signs.** -/
theorem isCanonicalBasisUpToSign_canonicalBasis :
    IsCanonicalBasisUpToSign C (canonicalBasis C) := by
  rw [canonicalBasis_eq_globalBasis (IntegrableModule.RootForm.loopOutput C) (globalInv C)]
  exact isCanonicalBasisUpToSign_globalBasis C

/-- **Existence of a canonical basis.**  For every Cartan datum the integral form `A_f` has a
basis over `ℤ[q, q⁻¹]` that contains `1`, is fixed by the bar involution and is almost
orthonormal. -/
theorem exists_isCanonicalBasisUpToSign :
    ∃ B : Set (LusztigAlgebraB C), IsCanonicalBasisUpToSign C B ∧ (1 : LusztigAlgebraB C) ∈ B :=
  ⟨globalBasis C, isCanonicalBasisUpToSign_globalBasis C, one_mem_globalBasis C⟩

end LusztigAlgebraB

end QuantumGroup
