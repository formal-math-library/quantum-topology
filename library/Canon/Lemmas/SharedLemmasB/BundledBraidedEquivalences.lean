/-
Braided equivalences as bundled functors and as a relation between categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.BraidedAutoequivalence
import Canon.TensorCat.BraidedEquivalence

/-!
# Bundled braided equivalences

`CategoryTheory.LaxMonoidalFunctor.isBraidedEquivalence` singles out the braided equivalences among
the bundled monoidal functors, and `TensorCat.IsBraidedEquivalent` says that two braided linear
categories are equivalent.  The second holds exactly when there is a functor as in the first.

## Main results

* `isBraidedEquivalence_of_iff`: the comparison for a braided monoidal functor.
* `isBraidedEquivalent_iff_exists`: the comparison of the relations between categories.
-/

universe w v₁ v₂ u₁ u₂

namespace SharedLemmasB.BundledBraidedEquivalences

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A braided monoidal functor between linear categories is a braided equivalence if and only if
the bundled functor is one. -/
theorem isBraidedEquivalence_of_iff (F : C ⥤ D) [F.Braided] :
    LaxMonoidalFunctor.isBraidedEquivalence k C D (LaxMonoidalFunctor.of F) ↔
      TensorCat.IsBraidedEquivalence k F := by
  refine ⟨fun ⟨_, ⟨hA, hL⟩, hE, _⟩ => ?_, fun ⟨h, hE⟩ => ?_⟩
  · change F.Additive at hA
    change F.Linear k at hL
    change F.IsEquivalence at hE
    exact ⟨⟨hA, hL, inferInstance, inferInstance, inferInstance⟩, hE⟩
  · refine ⟨⟨inferInstanceAs (IsIso (ε F)), fun X Y => inferInstanceAs (IsIso (μ F X Y))⟩,
      ⟨h.1, h.2.1⟩, hE, Functor.LaxBraided.braided (F := F)⟩

variable (C D) in
/-- Two braided linear categories are braided equivalent if and only if some bundled monoidal
functor between them is a braided equivalence. -/
theorem isBraidedEquivalent_iff_exists :
    TensorCat.IsBraidedEquivalent k C D ↔
      ∃ F : LaxMonoidalFunctor C D, LaxMonoidalFunctor.isBraidedEquivalence k C D F := by
  refine ⟨fun ⟨F, _, h⟩ => ⟨LaxMonoidalFunctor.of F, (isBraidedEquivalence_of_iff k F).2 h⟩,
    fun ⟨F, hF⟩ => ?_⟩
  obtain ⟨_, _⟩ := hF.1
  let _ : F.toFunctor.Braided :=
    { __ := Functor.Monoidal.ofLaxMonoidal F.toFunctor
      braided := hF.2.2.2 }
  exact ⟨F.toFunctor, inferInstance, (isBraidedEquivalence_of_iff k F.toFunctor).1 hF⟩

end SharedLemmasB.BundledBraidedEquivalences
