import Canon.TensorCat.TC.Presentation.MoritaTC.Sanity

/-!
# The 3-category of finite tensor categories as a completion

* `ComparisonTheorems.TCPresentation.IsTC.exists_completions`
-/

universe w

open CategoryTheory HigherCat

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- Two functors on Segal's category `Γ` that are the 3-category of finite tensor categories are
equivalent to completions of one functor. -/
theorem IsTC.exists_completions (h : IsTC k A) (h' : IsTC k A') :
    ∃ (W C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} 3) (f : W ⟶ C) (f' : W ⟶ C')
      (a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C)
      (a' : A' ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C'),
      (∀ m, IsCompletion (f.app m) ∧ IsCompletion (f'.app m)) ∧
        ∀ m K, IsWeakEquivalence ((a.app m).app K) ∧ IsWeakEquivalence ((a'.app m).app K) :=
  MoritaTCSanity.exists_span_of_isTC h h'

end ComparisonTheorems.TCPresentation
