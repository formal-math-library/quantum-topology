import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Maps out of compact objects to the objects of small classes

Let a family of classes of objects of a triangulated category be directed, and closed under
translation.  If there are only zero maps from each compact generator to the objects of one of the
classes, then this holds for every compact object.  The example is a t-structure, with the classes
of the objects of degrees at most `n`.

## Main results

* `SatakeTheory.MainEquivalence.exists_leftOrthogonal_of_factorsFiniteSums`
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick ZeroObject

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {J : Type*} [Nonempty J]
  {V : J → ObjectProperty C}

/-- The objects without maps to one of the classes are a triangulated subcategory. -/
theorem isTriangulated_leftOrthogonal (h : ∀ i j, ∃ l, V l ≤ V i ⊓ V j)
    (h' : ∀ j (n : ℤ), ∃ l, V l ≤ (V j).shift n) :
    ObjectProperty.IsTriangulated fun X => ∃ j, (V j).leftOrthogonal X where
  exists_zero := ⟨0, isZero_zero C, Classical.arbitrary J, fun _ _ _ =>
    (isZero_zero C).eq_of_src _ _⟩
  isStableUnderShiftBy n := ⟨fun X ⟨j, hj⟩ => by
    obtain ⟨l, hl⟩ := h' j (-n)
    refine ⟨l, fun Y f hY => (shiftFunctor C (-n)).map_injective ?_⟩
    rw [Functor.map_zero]
    exact (cancel_epi (shiftShiftNeg X n).inv).1 ((hj _ (hl Y hY)).trans comp_zero.symm)⟩
  ext₂' T hT := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨l, hl⟩ := h i j
    refine ObjectProperty.le_isoClosure _ _ ⟨l, fun Y f hY => ?_⟩
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f (hi _ (hl Y hY).1)
    rw [hj g (hl Y hY).2, comp_zero]

/-- **Maps out of a compact object** to the objects of one class of the family are zero, if this
holds for compact generators. -/
theorem exists_leftOrthogonal_of_factorsFiniteSums [IsTriangulated C] [HasCoproducts.{w} C]
    [LocallySmall.{w} C] (h : ∀ i j, ∃ l, V l ≤ V i ⊓ V j)
    (h' : ∀ j (n : ℤ), ∃ l, V l ≤ (V j).shift n) {ι : Type w} {G : ι → C}
    (hc : ∀ i, factorsFiniteSums.{w} C (G i))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hG : ∀ i, ∃ j, (V j).leftOrthogonal (G i)) {X : C} (hX : factorsFiniteSums.{w} C X) :
    ∃ j, (V j).leftOrthogonal X := by
  have := isTriangulated_leftOrthogonal h h'
  have : ObjectProperty.IsStableUnderRetracts fun X => ∃ j, (V j).leftOrthogonal X :=
    ⟨fun r ⟨j, hj⟩ => ⟨j, fun Y f hY => (cancel_epi r.r).1 ((hj _ hY).trans comp_zero.symm)⟩⟩
  exact prop_of_factorsFiniteSums G (fun X => ∃ j, (V j).leftOrthogonal X) hc hG hgen hX

end SatakeTheory.MainEquivalence
