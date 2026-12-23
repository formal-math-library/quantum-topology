import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Complexes that are not bounded

Every object of an abelian category is the cohomology, in all degrees from zero on, of a complex
that is bounded below.
-/

open CategoryTheory DerivedCategory Limits ZeroObject

namespace StatementNotions.WebsterWilliamson

theorem exists_homology_iso {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C] (X : C) :
    ∃ K : Plus C, ∀ j : ℤ, 0 ≤ j → Nonempty ((Plus.homologyFunctor C j).obj K ≅ X) := by
  let K : CochainComplex C ℤ :=
    { X j := if 0 ≤ j then X else 0
      d _ _ := 0 }
  have e (j : ℤ) : (DerivedCategory.homologyFunctor C j).obj (Q.obj K) ≅ K.X j :=
    (homologyFunctorFactors C j).app K ≪≫
      (ShortComplex.HomologyData.ofZeros (K.sc j) rfl rfl).left.homologyIso
  refine ⟨⟨Q.obj K, 0, (isGE_iff _ 0).2 fun j hj ↦ ?_⟩, fun j hj ↦ ⟨e j ≪≫ eqToIso (if_pos hj)⟩⟩
  exact (isZero_zero C).of_iso (e j ≪≫ eqToIso (if_neg hj.not_ge))

end StatementNotions.WebsterWilliamson
