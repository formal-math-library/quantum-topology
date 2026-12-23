import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor

/-!
# Tensor inverses along conservative functors

A symmetric monoidal functor whose underlying functor is conservative reflects isomorphisms of
homotopy categories.  So a dualisable object has a tensor inverse as soon as its image has one.

## Main results

* `InfinityCat.Operators.reflectsIsomorphisms_homotopyColours`
* `InfinityCat.Operators.exists_tensorIso_of_isConservative`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SSet

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}
  (hF : IsSymMonFunctor C.proj D.proj F) [Quasicategory (underlying C.proj : SSet.{u})]
  [Quasicategory (underlying D.proj : SSet.{u})] (h : IsConservative (underlyingMap F hF.1))

include h

/-- A symmetric monoidal functor reflects isomorphisms if its underlying functor is
conservative. -/
theorem reflectsIsomorphisms_homotopyColours : (homotopyColours hF).ReflectsIsomorphisms := by
  have hD : (underlyingToColours D).ReflectsIsomorphisms := inferInstance
  have h₁ : (underlyingToColours C ⋙ homotopyColours hF).ReflectsIsomorphisms :=
    @reflectsIsomorphisms_of_iso _ _ _ _ _ _ (underlyingColoursIso hF)
      (@reflectsIsomorphisms_comp _ _ _ _ _ _ _ _ h.reflectsIsomorphisms_hoFunctor hD)
  have h₂ : ((underlyingToColours C).inv ⋙
      underlyingToColours C ⋙ homotopyColours hF).ReflectsIsomorphisms := inferInstance
  exact @reflectsIsomorphisms_of_iso _ _ _ _ _ _ (Functor.isoWhiskerRight
    (underlyingToColours C).asEquivalence.counitIso (homotopyColours hF)) h₂

/-- **A dualisable object is invertible if its image under a conservative functor is so.** -/
theorem exists_tensorIso_of_isConservative {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : IsDualisable C.proj x) {Y : Colours (isOperatorCategory_homotopyIndex D)}
    (e₁ : (underlyingToColours D).obj (.mk ((underlyingMap F hF.1).app _ x)) ⊗ Y ≅ 𝟙_ _)
    (e₂ : Y ⊗ (underlyingToColours D).obj (.mk ((underlyingMap F hF.1).app _ x)) ≅ 𝟙_ _) :
    ∃ X, Nonempty ((underlyingToColours C).obj (.mk x) ⊗ X ≅ 𝟙_ _) ∧
      Nonempty (X ⊗ (underlyingToColours C).obj (.mk x) ≅ 𝟙_ _) := by
  have := reflectsIsomorphisms_homotopyColours hF h
  obtain ⟨X, ⟨p⟩⟩ := isDualisable_iff_exactPairing.1 hx
  let j := ((underlyingColoursIso hF).app (.mk x)).symm
  obtain ⟨hε, hη⟩ := ExactPairing.isIso_of_map_tensorIso (homotopyColours hF) (Y := X)
    (tensorIsoUnitOfIso j e₁) (tensorIsoUnitOfIso' j e₂)
  exact ⟨X, ⟨(asIso (η_ _ X)).symm⟩, ⟨asIso (ε_ _ X)⟩⟩

end InfinityCat.Operators
