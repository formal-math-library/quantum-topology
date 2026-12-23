/-
The Deligne–Kelly product of locally finitely presentable categories, on compact objects.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactObjects
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.Restriction
import Canon.Lemmas.Checks.PrTensor.CompactFunctors

/-!
# Products of compact objects

The compact objects of locally finitely presentable linear categories are linear categories with
finite colimits, and the two kinds of Deligne–Kelly product match.

* `isLocallyFinitelyPresentable_and_preservesCompactPairs`: the product of two locally finitely
  presentable categories is locally finitely presentable, and products of compact objects are
  compact.
* `compactBifunctor`: a functor of two variables that preserves compact objects, on compact objects.
* `isDeligneKellyProduct_iff_compact`: a cocontinuous bilinear functor is a product of presentable
  categories exactly when it preserves compact objects and is on these a product of finitely
  cocomplete categories.
-/

universe u

open CategoryTheory CategoryTheory.Limits PrTensor TensorCat

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace SharedLemmasB.IndCompletions

/-- A functor of two variables preserves compact objects when its values at these are compact. -/
def PreservesCompactPairs {M : Type (u + 1)} [Category.{u} M] {N : Type (u + 1)} [Category.{u} N]
    {P : Type (u + 1)} [Category.{u} P] (U : M ⥤ N ⥤ P) : Prop :=
  ∀ (m : Compact M) (n : Compact N), IsFinitelyPresentable.{u} ((U.obj m.obj).obj n.obj)

/-- A functor of two variables that preserves compact objects, on compact objects. -/
def compactBifunctor {M : Type (u + 1)} [Category.{u} M] {N : Type (u + 1)} [Category.{u} N]
    {P : Type (u + 1)} [Category.{u} P] (U : M ⥤ N ⥤ P) (h : PreservesCompactPairs U) :
    Compact M ⥤ Compact N ⥤ Compact P where
  obj m := (ObjectProperty.isFinitelyPresentable.{u} P).lift (compactι N ⋙ U.obj m.obj) (h m)
  map f :=
    { app := fun n => ObjectProperty.homMk ((U.map f.hom).app n.obj)
      naturality := fun _ _ g => ObjectProperty.hom_ext _ ((U.map f.hom).naturality g.hom) }

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable [IsLocallyFinitelyPresentable.{u} M] [IsLocallyFinitelyPresentable.{u} N]

/-- The Deligne–Kelly product of two locally finitely presentable categories is locally finitely
presentable, and products of compact objects are compact. -/
theorem isLocallyFinitelyPresentable_and_preservesCompactPairs {U : M ⥤ N ⥤ P}
    (hU : PrTensor.IsDeligneKellyProduct k U) :
    IsLocallyFinitelyPresentable.{u} P ∧ PreservesCompactPairs U := by
  have : IsLocallyPresentable.{u} M := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{u} N := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have := hU.isLocallyPresentable
  let A : Pr.{u, u, u + 1} k := ⟨M⟩
  let B : Pr.{u, u, u + 1} k := ⟨N⟩
  have hA : IsLocallyFinitelyPresentable.{u} A := inferInstanceAs (IsLocallyFinitelyPresentable M)
  have hB : IsLocallyFinitelyPresentable.{u} B := inferInstanceAs (IsLocallyFinitelyPresentable N)
  obtain ⟨P₀, T, hP₀, hT, hc⟩ := exists_isDeligneKellyProduct (A := A) (B := B)
  obtain ⟨E, -, ⟨i⟩⟩ := exists_equivalence hT.isCocontinuousBilinear hU.isCocontinuousBilinear
    (hT.isEquivalence P₀) (hT.isEquivalence P) (hU.isEquivalence P₀) (hU.isEquivalence P)
  refine ⟨E.isCardinalLocallyPresentable _, fun m n => ?_⟩
  have := hc m.obj n.obj m.property n.property
  have := isCardinalPresentable_of_equivalence ((T.obj m.obj).obj n.obj) Cardinal.aleph0.{u} E
  exact isCardinalPresentable_of_iso (X := E.functor.obj ((T.obj m.obj).obj n.obj))
    ((i.app m.obj).app n.obj) _

/-- **Products of compact objects.** A cocontinuous bilinear functor on locally finitely presentable
categories is a product of presentable categories exactly when it preserves compact objects and is
on these a product of finitely cocomplete categories. -/
theorem isDeligneKellyProduct_iff_compact [IsLocallyFinitelyPresentable.{u} P] {U : M ⥤ N ⥤ P}
    (hU : IsCocontinuousBilinear k U) : PrTensor.IsDeligneKellyProduct k U ↔
      ∃ h : PreservesCompactPairs U, TensorCat.IsDeligneKellyProduct k (compactBifunctor U h) := by
  have : IsLocallyPresentable.{u} M := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{u} N := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have : IsLocallyPresentable.{u} P := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  have key (h : PreservesCompactPairs U) : PrTensor.IsDeligneKellyProduct k U ↔
      TensorCat.IsDeligneKellyProduct k (compactBifunctor U h) :=
    isDeligneKellyProduct_indCompletion_iff Checks.CompactFunctors.isIndCompletion_ι
      ⟨inferInstance, inferInstance, inferInstance⟩ Checks.CompactFunctors.isIndCompletion_ι
      ⟨inferInstance, inferInstance, inferInstance⟩ Checks.CompactFunctors.isIndCompletion_ι
      ⟨inferInstance, inferInstance, inferInstance⟩ hU (Iso.refl _)
  exact ⟨fun h => ⟨(isLocallyFinitelyPresentable_and_preservesCompactPairs h).2, (key _).1 h⟩,
    fun ⟨h, h'⟩ => (key h).2 h'⟩

end SharedLemmasB.IndCompletions
