import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Recognition
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Unique

/-!
# Presentations of the 4-category of braided tensor categories are equivalent

A functor on Segal's category `Γ` that is equivalent to the part of `BrTens` with all its cells is
the Morita 4-category of algebras with two compatible multiplications in the 2-category of locally
presentable linear categories: a map that carries all labels to the same labels is an equivalence.
So any two presentations of the whole 4-category `BrTens` are presentations of equivalent functors.
The same holds for presentations of the 3-category `Tens` of tensor categories.

## Main results

* `PrTensor.IsPartOfBrTens.isMoritaPr`: the part with all cells is the whole.
* `PrTensor.BrTensPresentation.isMoritaPr`,
  `PrTensor.BrTensPresentation.isLevelwiseEquivalent`: presentations of `BrTens`.
* `PrTensor.TensPresentation.isLevelwiseEquivalent`: presentations of `Tens`.
-/

universe v v' u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace PrTensor

variable {k : Type u} [Field k]

/-- **The part of `BrTens` with all its cells is `BrTens`.** A functor on Segal's category `Γ`, with
Kan complexes as its spaces, that is equivalent to the part of `BrTens` with all its cells is the
Morita 4-category of algebras with two compatible multiplications in the 2-category of locally
presentable `k`-linear categories. -/
theorem IsPartOfBrTens.isMoritaPr {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (h : IsPartOfBrTens (⊤ : SubBrTens k) A) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) :
    IsMoritaPr k 2 A :=
  let ⟨_, _, _, _, F, hB, hF, hA⟩ := isPartOfBrTens_iff.1 h
  hB.of_isLevelwiseEquivalent kA (hA.trans (isLevelwiseEquivalent_of_eqvGen
    (.rel _ _ ⟨F, hF.isWeakEquivalence⟩)))

/-- A functor that is presented as `BrTens` is the Morita 4-category of algebras with two compatible
multiplications in the 2-category of locally presentable `k`-linear categories. -/
theorem BrTensPresentation.isMoritaPr {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensPresentation (⊤ : SubBrTens k) A) : IsMoritaPr k 2 A :=
  P.isPart.isMoritaPr fun m K => (P.complete_values m).2.1 K.unop

/-- **The 4-category of braided tensor categories is unique.** Two functors on Segal's category `Γ`
that are presented as `BrTens` are levelwise equivalent. -/
theorem BrTensPresentation.isLevelwiseEquivalent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (P : BrTensPresentation (⊤ : SubBrTens k) A)
    (P' : BrTensPresentation (⊤ : SubBrTens k) A') : IsLevelwiseEquivalent A A' :=
  P.isMoritaPr.isLevelwiseEquivalent P'.isMoritaPr

/-- **The 3-category of tensor categories is unique.** Two functors on Segal's category `Γ` that are
presented as `Tens` are levelwise equivalent. -/
theorem TensPresentation.isLevelwiseEquivalent {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 3} (P : TensPresentation k A)
    (P' : TensPresentation k A') : IsLevelwiseEquivalent A A' :=
  P.isMoritaPr.isLevelwiseEquivalent P'.isMoritaPr

end PrTensor
