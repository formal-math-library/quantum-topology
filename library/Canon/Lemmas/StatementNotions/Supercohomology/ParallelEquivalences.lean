import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.InvertibleObjects
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Lines
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding

/-!
# Parallel equivalences

Let the endomorphisms of the unit of an object of a linear Gray category be super vector spaces.
Two parallel equivalences between invertible objects with this target are the same up to a line.

## Main results

* `StatementNotions.exists_iso_comp_rightValue`: this statement.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs FurtherProofs.MultifusionClassification
open CoherentSections (isEquivalence_postcomp)

theorem isEquivalence_actLeft {k : Type*} [Field k] {ι : Type} {D : LinearGrayCat k ι} {i j : ι}
    {x : D.hom i j} (hx : IsInvertible x) : (D.actLeft x).IsEquivalence := by
  obtain ⟨y, ev, coev, h, h'⟩ := hx
  have := (isEquivalence_left_of_invertible (l := j) h h').1 (D.unit j) (D.unit j)
  have : (LinearTwoCat.castEnd (D.tensor_unit x)).IsEquivalence := by
    generalize D.tensor_unit x = h
    revert h
    generalize D.tensor x (D.unit j) = z
    rintro rfl
    exact inferInstanceAs (𝟭 _).IsEquivalence
  exact inferInstanceAs (((D.left x).map _ _ ⋙ LinearTwoCat.castEnd _).IsEquivalence)

theorem exists_iso_line (e : (SuperVec.{0} ℂ).1) [Simple e] :
    ∃ s, Nonempty (e ≅ superLines.line s) :=
  (SuperVec.iso_unit_or_fermionLine_of_simple e).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩

variable {ι : Type} {X : CentralCat.{0, u} ℂ ι (SuperVec.{0} ℂ).1} {i j : ι}

/-- **Parallel equivalences agree up to a line.** -/
theorem exists_iso_comp_rightValue (hj : (X.central.fn j).IsEquivalence) {x y : X.toGrayCat.hom i j}
    (hy : IsInvertible y) {f g : x ⟶ y} (hf : Bicategory.IsEquivalence f)
    (hg : Bicategory.IsEquivalence g) :
    ∃ s, Nonempty (f ≅ g ≫ rightValue X y (superLines.line s)) := by
  obtain ⟨r, ⟨e₁⟩, ⟨e₂⟩⟩ := hg
  have := isEquivalence_actLeft hy
  let J : (SuperVec.{0} ℂ).1 ⥤ (y ⟶ y) := X.central.fn j ⋙ X.toGrayCat.actLeft y
  have hJ : J.IsEquivalence := inferInstance
  have h₁ : Simple (𝟙 y) := by
    have : IsFusion ℂ (SuperVec.{0} ℂ).1 := VecG.isFusion
    have := IsFusion.simple_unit ℂ (SuperVec.{0} ℂ).1
    have := simple_obj J (MonoidalCategory.tensorUnit _)
    exact Simple.of_iso (Functor.Monoidal.εIso J)
  have h₂ : Simple (r ≫ f) := by
    have := isEquivalence_postcomp (IsEquivalence.comp ⟨g, ⟨e₂.symm⟩, ⟨e₁.symm⟩⟩ hf) y
    have : Simple (𝟙 y ≫ r ≫ f) := simple_obj (postcomp y (r ≫ f)) (𝟙 y)
    exact Simple.of_iso (λ_ _).symm
  obtain ⟨e, ⟨i⟩⟩ := hJ.essSurj.mem_essImage (r ≫ f)
  have : Simple e := (simple_obj_iff J e).1 (Simple.of_iso i)
  obtain ⟨s, ⟨i'⟩⟩ := exists_iso_line e
  exact ⟨s, ⟨(λ_ f).symm ≪≫ whiskerRightIso e₁ f ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso g (i.symm ≪≫ J.mapIso i')⟩⟩

end StatementNotions
