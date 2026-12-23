import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Topology.Algebra.ContinuousMonoidHom

namespace NumberField

open ComplexEmbedding

variable {F : Type*} [Field F] {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- A continuous character `χ : Gal(F̄/F) → A` is *totally even* if it has finite order and
`χ(c_v) = 1` for every complex conjugation `c_v` at a real place `v` of `F`: for
every embedding `ι : F̄ → ℂ` and every `σ ∈ Gal(F̄/F)` acting as complex conjugation under `ι`
(`ι ∘ σ = conj ∘ ι`, Mathlib's `ComplexEmbedding.IsConj ι σ`), `χ σ = 1`. Such an `ι` lies over a
real place of `F`, and every real place arises so; over a field with no real place the
condition is vacuous.
See more: P.
Catalogue: nt-def-totally-even-character. -/
def IsTotallyEvenCharacter (χ : Field.absoluteGaloisGroup F →ₜ* A) : Prop :=
  IsOfFinOrder χ.toMonoidHom ∧
    ∀ (ι : AlgebraicClosure F →+* ℂ) (σ : Field.absoluteGaloisGroup F),
      IsConj ι (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → χ σ = 1

end NumberField
