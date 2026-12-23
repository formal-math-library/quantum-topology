/-
Equivalences of linear 2-categories and the line of `2Vect`.
-/
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Objects
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherNotions.Presemisimple.SimpleIdentity

/-!
# Equivalences with 2-vector spaces

An equivalence of linear 2-categories has a linear inverse and keeps the objects with a simple
identity. In `2Vect` these are the lines, so an equivalence from `2Vect` carries the line to every
object with a simple identity.

* `HigherFusion.IsLinearBiequivalence.exists_inverse`: linear inverses.
* `HigherFusion.nonempty_equivalence_line`: the image of the line.
-/

universe x

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

variable {k : Type x} [Field k]

/-- An equivalence to a linear 2-category has a linear inverse. -/
theorem IsLinearBiequivalence.exists_inverse {C D : Type*} [Bicategory C] [Bicategory D]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
    {F : C ⥤ᵖ D} (hF : IsLinearBiequivalence k F) : ∃ G : D ⥤ᵖ C, IsLinearBiequivalence k G :=
  have hb := hF.isEquivalence.isBiequivalence
  have := hb.2
  have ⟨E⟩ := Pseudofunctor.nonempty_ends hb (Pseudofunctor.id D)
  ⟨E.lift, E.isLinear_lift k hF.isLinear ⟨fun a b => inferInstanceAs (𝟭 (a ⟶ b)).Additive,
      fun a b => inferInstanceAs (Functor.Linear k (𝟭 (a ⟶ b)))⟩,
    (E.isBiequivalence_lift ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩,
      fun a b => inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence⟩).isEquivalence⟩

/-- An equivalence carries an object with a simple identity to such an object, and back. -/
theorem simple_id_obj_iff {C D : Type*} [Bicategory C] [Bicategory D]
    [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : D, Preadditive (a ⟶ b)] {F : C ⥤ᵖ D}
    (hF : F.IsBiequivalence) {x : C} : Simple (𝟙 (F.obj x)) ↔ Simple (𝟙 x) := by
  have := hF.2 x x
  exact (Simple.iff_of_iso (F.mapId x)).symm.trans (simple_obj_iff (F.mapFunctor x x) (𝟙 x))

/-- A homomorphism equivalent to an equivalence of bicategories is one. -/
theorem isBiequivalence_of_equivalence {C D : Type*} [Bicategory C] [Bicategory D] {F G : C ⥤ᵖ D}
    (e : Bicategory.Equivalence F G) (hF : F.IsBiequivalence) : G.IsBiequivalence := by
  refine ⟨fun c => ?_, fun a b => ?_⟩
  · obtain ⟨a, ⟨i⟩⟩ := hF.1 c
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Checks.MonoidalBicategory.isEquivalence_app e a
    obtain ⟨_, ⟨η'⟩, ⟨ε'⟩⟩ := Bicategory.IsEquivalence.comp
      (⟨e.hom.app a, ⟨ε.symm⟩, ⟨η.symm⟩⟩ : Bicategory.IsEquivalence g)
      (⟨i.inv, ⟨i.unit⟩, ⟨i.counit⟩⟩ : Bicategory.IsEquivalence i.hom)
    exact ⟨a, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'⟩⟩
  · have := hF.2 a b
    have : (precomp (G.obj b) (e.hom.app a)).IsEquivalence := by
      obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Checks.MonoidalBicategory.isEquivalence_app e a
      exact (precompEquivalenceOfIso η ε (G.obj b)).isEquivalence_functor
    have : (postcomp (F.obj a) (e.hom.app b)).IsEquivalence := by
      obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Checks.MonoidalBicategory.isEquivalence_app e b
      exact (postcompEquivalenceOfIso η ε (F.obj a)).isEquivalence_functor
    have := Functor.isEquivalence_of_iso (NatIso.ofComponents (fun f => e.hom.naturality f)
      fun η => e.hom.naturality_naturality η :
        F.mapFunctor a b ⋙ postcomp (F.obj a) (e.hom.app b) ≅
          G.mapFunctor a b ⋙ precomp (G.obj b) (e.hom.app a))
    exact Functor.isEquivalence_of_comp_right _ (precomp (G.obj b) (e.hom.app a))

/-- An equivalence from `2Vect` carries the line to every object with a simple identity. -/
theorem nonempty_equivalence_line {D : Type*} [Bicategory D] [∀ a b : D, Preadditive (a ⟶ b)]
    {I : GradedTwoVect k PUnit.{1} ⥤ᵖ D} (hI : I.IsBiequivalence) {x : D} (hx : Simple (𝟙 x)) :
    Nonempty (Bicategory.Equivalence (I.obj (GradedTwoVect.unitObj k PUnit.{1})) x) := by
  obtain ⟨y, ⟨e⟩⟩ := hI.1 x
  have hy : Simple (𝟙 y) := (simple_id_obj_iff hI).1
    ((FurtherNotions.Presemisimple.simple_id_iff_of_equivalent
      ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩).2 hx)
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 (GradedTwoVect.card_of_simple_id y hy)
  obtain ⟨e'⟩ := GradedTwoVect.nonempty_equivalence (k := k)
    (X := GradedTwoVect.unitObj k PUnit.{1}) (Y := y)
    ⟨fun _ => i, fun _ => (), fun _ => rfl, fun j => (hi j).symm⟩ fun _ => rfl
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := Bicategory.IsEquivalence.comp
    (⟨I.map e'.inv, ⟨(I.mapId _).symm ≪≫ I.map₂Iso e'.unit ≪≫ I.mapComp e'.hom e'.inv⟩,
      ⟨(I.mapComp e'.inv e'.hom).symm ≪≫ I.map₂Iso e'.counit ≪≫ I.mapId _⟩⟩ :
      Bicategory.IsEquivalence (I.map e'.hom))
    (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩

end HigherFusion
