import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.CategoryTheory.Triangulated.DirectSummands
import Canon.MainEquivalence.ParabolicComodules

/-!
# Classes closed like the kernel of an exact functor

A functor from an abelian to a triangulated category that turns short exact sequences into
triangles and keeps coproducts pulls localizing subcategories back to kernel classes. This is used
for the functor that sends a representation to a sheaf on a classifying stack.

## Main results

* `MainEquivalence.isKernelClass_inverseImage`.
-/

universe u

open CategoryTheory Limits Pretriangulated

namespace MainEquivalence

variable {C T : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] [Category* T]
  [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [HasCoproducts.{u} T]

/-- The objects that an exact functor sends to a localizing subcategory form a kernel class. -/
theorem isKernelClass_inverseImage (F : C ⥤ T)
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    (hF : ∀ S : ShortComplex C, S.ShortExact → ∃ δ : F.obj S.X₃ ⟶ (F.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang T)
    (P : ObjectProperty T) [P.IsLocalizing.{u}] : IsKernelClass.{u} (P.inverseImage F) where
  of_retract {M N} h hN :=
    have := SatakeTheory.isStableUnderRetracts_of_coproducts.{u} P
    P.prop_of_retract (h.map F) hN
  of_shortExact₁ {S} hS h₂ h₃ := by
    obtain ⟨δ, hδ⟩ := hF S hS
    exact P.ext_of_isTriangulatedClosed₁ _ hδ h₂ h₃
  of_shortExact₂ {S} hS h₁ h₃ := by
    obtain ⟨δ, hδ⟩ := hF S hS
    exact P.ext_of_isTriangulatedClosed₂ _ hδ h₁ h₃
  of_shortExact₃ {S} hS h₁ h₂ := by
    obtain ⟨δ, hδ⟩ := hF S hS
    exact P.ext_of_isTriangulatedClosed₃ _ hδ h₁ h₂
  sigma {ι} X hX :=
    P.prop_of_isColimit (isColimitOfPreserves F (coproductIsCoproduct X)) fun i => hX i.as

end MainEquivalence
