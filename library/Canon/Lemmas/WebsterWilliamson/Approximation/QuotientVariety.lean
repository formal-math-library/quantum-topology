import Canon.Lemmas.WebsterWilliamson.Approximation.Resolution
import Canon.Lemmas.WebsterWilliamson.QuotientEquivalence.Constructible

/-!
# Triples over a quotient variety

Let a group act freely on a resolution `P` of a variety `X`, and let `Y` be the quotient variety.
Then the equivariant complexes on `X` are the triples of Bernstein and Lunts: a complex on `X`, a
complex on `Y`, and an isomorphism between their inverse images on `P`.

## Main result

* `WebsterWilliamson.Adic.exists_equivalence_triple`
-/

open CategoryTheory Limits CategoricalPullback FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} [S.IsAlgebraic] [T.IsAlgebraic]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- Let `G` act freely on a resolution `P` of `X`, and let `Y` be the quotient, that is, let the map
from the quotient stack of `P` to `Y` be an equivalence étale locally. Then in the intervals of
length less than `n` the equivariant complexes on `X` are the triples of a complex on `X`, a complex
on `Y` and an isomorphism between their inverse images on `P`. -/
theorem exists_equivalence_triple {ι : Type} [Fintype ι] [DecidableEq ι] (V : VectorBundle S ι)
    {n : ℕ} {a b : ℤ} (hab : b < n + a) {ψ : Map (V.resolution (n + 2)) T}
    (hψ : ψ.IsLocalEquivalence) :
    ∃ e : IntervalComplex S F E a b ≌ CategoricalPullback
        (ObjectProperty.ι _ ⋙ latticeInverseImage F (V.isSmooth_onSpace_ofResolution (n + 2)) E :
          IntervalComplex S.spaceStack F E a b ⥤ _)
        (latticeInverseImage F hψ.isSmooth E ⋙ forgetGroup _ F E),
      Nonempty (e.functor ⋙ π₁ _ _ ≅ forgetInterval F E a b S) ∧
      Nonempty (e.functor ⋙ π₂ _ _ ⋙ latticeInverseImage F hψ.isSmooth E ≅
        ObjectProperty.ι _ ⋙ latticeInverseImage F (V.isSmooth_ofResolution (n + 2)) E) := by
  have := isEquivalence_toTriple_resolution (F := F) (E := E) V hab
  have := hψ.isEquivalence_latticeInverseImage (F := F) (E := E)
  let M := mapRight (ObjectProperty.ι _ ⋙ latticeInverseImage F
    (V.isSmooth_onSpace_ofResolution (n + 2)) E : IntervalComplex S.spaceStack F E a b ⥤ _)
      (forgetGroup _ F E) (latticeInverseImage F hψ.isSmooth E)
  let N := toTriple (V.isSmooth_ofResolution (n + 2)) (V.isSmooth_onSpace_ofResolution (n + 2))
    F E a b
  have h := N.isoWhiskerLeft M.asEquivalence.counitIso
  exact ⟨N.asEquivalence.trans M.asEquivalence.symm,
    ⟨Functor.isoWhiskerRight h (π₁ _ _)⟩, ⟨Functor.isoWhiskerRight h (π₂ _ _)⟩⟩

end WebsterWilliamson.Adic
