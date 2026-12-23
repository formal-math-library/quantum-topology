import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Ramification

noncomputable section

namespace Rat

open NumberField

/-- `ℚ^{ab,p}`: the maximal abelian extension of `ℚ` (inside `ℚ̄`) unramified at `p`, the
compositum of the finite abelian extensions in which every prime over `p` has ramification
index `1`.
See more: frenkel-lectures-langlands-cft, §1.4, pp. 14-15, prose.
Catalogue: rt-def-maximal-abelian-extension-unramified-prime. -/
def maximalAbelianExtensionUnramifiedAt (p : ℕ) [Fact p.Prime] :
    IntermediateField ℚ (AlgebraicClosure ℚ) :=
  ⨆ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ K)
    (_ : IsAbelianGalois ℚ K) (_ : ∀ P : Ideal (𝓞 K), P.IsPrime →
      P.LiesOver (Ideal.span {(p : ℤ)}) → P.ramificationIdx ℤ = 1), K

end Rat

end
