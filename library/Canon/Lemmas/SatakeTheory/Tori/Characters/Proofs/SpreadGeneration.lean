import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.LanglandsSpectral.SL.Ran.ElementsDeRham
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TuplesPresentable

/-!
# Crystals on tuples of points

Sheaves on the de Rham prestack of the tuples of points of a scheme form a presentable
infinity-category.

## Main results

* `SatakeTheory.exists_isPresentable_qcoh_tuplesDeRham`: crystals on tuples of points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open Limits (IsZero)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- **Sheaves on the de Rham prestack of the tuples of points** form a presentable
infinity-category. -/
theorem exists_isPresentable_qcoh_tuplesDeRham [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (ι : Type u) [Finite ι] :
    ∃ h : Quasicategory (QCoh (tuplesDeRham X ι) : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) h := by
  let F : CommAlgCat.{u} k ⥤ Type u :=
    (algSpec (CommRingCat.of k)).rightOp ⋙ ClassicalLanglands.markedPoints X ι
  let δ : tupleFunctor X ι ⟶ F ⋙ uliftFunctor.{u + 1} := 𝟙 _
  have : IsIso ((Over.forget _).map (elementsToDeRham δ)) := isIso_elementsToDeRham δ
  have hδ : IsIso (elementsToDeRham δ) := isIso_of_reflects_iso _ (Over.forget _)
  let e : tuplesDeRham X ι ≅ (pointsStack X ι).deRham :=
    ObjectProperty.isoMk _ (@asIso _ _ _ _ _ hδ)
  obtain ⟨h₀, h⟩ := exists_isPresentable_qcoh_deRham_pointsStack X ι
  have : IsIso (underlyingPullback e.inv) := ⟨underlyingPullback e.hom,
    by rw [← underlyingPullback_comp, e.hom_inv_id, underlyingPullback_id],
    by rw [← underlyingPullback_comp, e.inv_hom_id, underlyingPullback_id]⟩
  have h₁ := quasicategory_of_iso (asIso (underlyingPullback e.inv)).symm
  exact ⟨h₁, (isEquivalence_of_isIso_map (underlyingPullback e.inv)).isPresentable_iff.2 h⟩

end SatakeTheory

end
