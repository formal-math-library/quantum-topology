import Canon.Lemmas.Algebra.Homology.AlternatingCech.MapIso
import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafExact
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The Čech resolution of a complex of modules

For a finite family of opens `U i` covering a scheme, a complex `K` of modules maps by a
quasi-isomorphism to the total alternating complex of its parts over the intersections of the
members: restricted to `U j`, the transition maps along the index `j` are isomorphisms, so the
augmentation is a quasi-isomorphism there.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry

variable {X : Scheme.{u}} {ι : Type u} [LinearOrder ι] [Fintype ι]

/-- An augmentation commutes with an additive functor. -/
lemma map_augmentation {B : Type*} [Category B] [Abelian B] (F : X.Modules ⥤ B) [F.Additive]
    [PreservesFiniteProducts F] (G : Finset ι ⥤ CochainComplex X.Modules ℤ) :
    (F.mapHomologicalComplex _).map (AlternatingCech.augmentation G) ≫
        (AlternatingCech.mapTotalIso F (AlternatingCech.isUpperFamily_nonemptyFamily ι) G).hom =
      AlternatingCech.augmentation (G ⋙ F.mapHomologicalComplex _) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ AlternatingCech.hom_ext fun s _ p _ ↦ ?_
  change (F.map (AlternatingCech.augHom G n) ≫ (AlternatingCech.mapObjIso F _ G n).hom) ≫ _ =
    AlternatingCech.augHom (G ⋙ F.mapHomologicalComplex _) n ≫ _
  rw [Category.assoc, AlternatingCech.mapObjIso_hom_proj, AlternatingCech.augHom_proj]
  erw [← F.map_comp, AlternatingCech.augHom_proj]
  by_cases h : s.card = 1 ∧ p = n
  · obtain ⟨hc, rfl⟩ := h
    rw [AlternatingCech.augComp_of_card_one _ hc, AlternatingCech.augComp_of_card_one _ hc]
    rfl
  · rw [AlternatingCech.augComp_eq_zero _ h, AlternatingCech.augComp_eq_zero _ h, F.map_zero]
    rfl

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
