import Canon.CategoryTheory.Monoidal.Braided.Reverse
import Canon.TensorCat.BraidedEquivalence

/-!
# Braided equivalences of linear categories: the two definitions agree

`CategoryTheory.BraidedEquivalence` consists of a functor, a braided monoidal structure on it and
the property of being an equivalence of categories.  `TensorCat.IsBraidedEquivalence k F` is a
property of a braided monoidal functor between linear categories.  It says that the functor is
linear over `k` and is one of the former.

## Main results

* `SharedLemmasB.isBraidedEquivalence_iff`: the comparison for a given braided monoidal functor.
* `SharedLemmasB.isBraidedEquivalent_iff`: the comparison of the relations between categories.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace SharedLemmasB

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A linear functor that is an equivalence of categories is a tensor functor for every monoidal
structure on it. -/
theorem isTensorFunctor_of_isEquivalence (F : C ⥤ D) [F.Monoidal] (hadd : F.Additive)
    (hlin : F.Linear k) (h : F.IsEquivalence) : TensorCat.IsTensorFunctor k F :=
  ⟨hadd, hlin, inferInstance, inferInstance, inferInstance⟩

variable [BraidedCategory C] [BraidedCategory D]

/-- A braided monoidal functor between linear categories is a braided equivalence in the sense of
`TensorCat.IsBraidedEquivalence` if and only if it is linear and, together with its braided monoidal
structure, a `BraidedEquivalence`. -/
theorem isBraidedEquivalence_iff (F : C ⥤ D) [hF : F.Braided] :
    TensorCat.IsBraidedEquivalence k F ↔ F.Additive ∧ F.Linear k ∧
      ∃ E : BraidedEquivalence C D,
        (⟨E.functor, E.braided⟩ : Σ G : C ⥤ D, G.Braided) = ⟨F, hF⟩ := by
  refine ⟨fun h => ⟨h.1.1, h.1.2.1, ⟨F, hF, h.2⟩, rfl⟩, ?_⟩
  rintro ⟨hadd, hlin, ⟨G, hG, he⟩, hE⟩
  cases hE
  exact ⟨isTensorFunctor_of_isEquivalence k _ hadd hlin he, he⟩

variable (C D) in
/-- Two braided linear categories are braided equivalent if and only if there is a linear
`BraidedEquivalence` between them. -/
theorem isBraidedEquivalent_iff :
    TensorCat.IsBraidedEquivalent k C D ↔
      ∃ E : BraidedEquivalence C D, E.functor.Additive ∧ E.functor.Linear k :=
  ⟨fun ⟨F, hF, h, he⟩ => ⟨⟨F, hF, he⟩, h.1, h.2.1⟩, fun ⟨E, hadd, hlin⟩ =>
    ⟨E.functor, E.braided, isTensorFunctor_of_isEquivalence k _ hadd hlin E.isEquivalence,
      E.isEquivalence⟩⟩

end SharedLemmasB
