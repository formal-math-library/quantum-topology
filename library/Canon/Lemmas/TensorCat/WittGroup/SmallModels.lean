import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.RankFiniteness.Transport
import Canon.Lemmas.TensorCat.SmallModel
import Canon.TensorCat.NondegenerateBraidedFusionCat

/-!
# Small models for the Witt group

* `TensorCat.NondegenerateBraidedFusionCat.isFusion_obj`, `hasTrivialMugerCenter_obj`,
  `monoidalPreadditive_obj`, `monoidalLinear_obj`: the properties of a member of
  `NondegenerateBraidedFusionCat k`.
* `TensorCat.exists_nondegenerateBraidedFusionCat_isBraidedEquivalent`: a non-degenerate braided
  fusion category is braided equivalent to one with objects in the universe above that of its
  morphisms.
* `TensorCat.exists_small_isBraidedEquivalent_drinfeldCenter`: a category braided equivalent to
  the Drinfeld centre of a fusion category is so to that of one with objects in that universe.
-/

open CategoryTheory MonoidalCategory

universe w v u u₁

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

namespace NondegenerateBraidedFusionCat

variable {k : Type w} [Field k]

/-- A member of `NondegenerateBraidedFusionCat k` is a fusion category. -/
theorem isFusion_obj (C : NondegenerateBraidedFusionCat.{w, v} k) : IsFusion k C.Obj :=
  C.2.2.2.2.2.2.1

/-- A member of `NondegenerateBraidedFusionCat k` has trivial Müger centre. -/
theorem hasTrivialMugerCenter_obj (C : NondegenerateBraidedFusionCat.{w, v} k) :
    HasTrivialMugerCenter C.Obj :=
  C.2.2.2.2.2.2.2

/-- The tensor product of a fusion category is bilinear. -/
theorem monoidalPreadditive_obj (C : NondegenerateBraidedFusionCat.{w, v} k) :
    MonoidalPreadditive C.Obj :=
  have := isFusion_obj C
  IsMultitensor.monoidalPreadditiveB (k := k)

/-- The tensor product of a fusion category is linear. -/
theorem monoidalLinear_obj (C : NondegenerateBraidedFusionCat.{w, v} k) :
    haveI := monoidalPreadditive_obj C
    MonoidalLinear k C.Obj :=
  have := isFusion_obj C
  IsMultitensor.monoidalLinear (k := k)

end NondegenerateBraidedFusionCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A non-degenerate braided fusion category is braided equivalent to one of the members of
`NondegenerateBraidedFusionCat k`. -/
theorem exists_nondegenerateBraidedFusionCat_isBraidedEquivalent [IsFusion k C]
    (hM : HasTrivialMugerCenter C) :
    ∃ C₀ : NondegenerateBraidedFusionCat.{w, v} k, IsBraidedEquivalent k C C₀.Obj := by
  obtain ⟨D, iD, iP, iL, iM, hF, G, hGm, hGt, hGe⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, v + 1} k C
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have h : IsBraidedEquivalent k D C := ⟨G, inferInstance, hGt, hGe⟩
  exact ⟨⟨D, iD, iP, iL, iM, inferInstance, hF, h.hasTrivialMugerCenter_iff.2 hM⟩, h.symm⟩

/-- A braided category that is braided equivalent to the Drinfeld centre of a fusion category is
braided equivalent to that of a fusion category with objects in the universe above that of the
morphisms. -/
theorem exists_small_isBraidedEquivalent_drinfeldCenter {D : Type u₁} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [IsFusion k D] (h : IsBraidedEquivalent k C (DrinfeldCenter D)) :
    ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
      (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
      IsFusion k A ∧ IsBraidedEquivalent k C (DrinfeldCenter A) := by
  obtain ⟨A, iA, iP, iL, iM, hF, hAD⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, v + 1} k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A)
  have := IsMultitensor.monoidalLinear (k := k) (C := A)
  exact ⟨A, iA, iP, iL, iM, inferInstance, inferInstance, hF,
    h.trans (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
      (DrinfeldCenter.isInherited k A) (DrinfeldCenter.isInherited k D) hAD).symm⟩

end TensorCat
