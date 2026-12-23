import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Corepresented functors to complexes on homotopy categories

A functor from half-twisted crystals to complexes is corepresented by a crystal if it is right
adjoint to the tensor products of this crystal with complexes.  Then the maps from the crystal are
the maps from the ground field to the values of the functor.

## Main result

* `SatakeTheory.MainEquivalence.nonempty_coyoneda_iso`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite LanglandsStatement DerivedGeometry InfinityCat SSet
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh structureSheaf)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {L : StackLine Y}

/-- **Corepresented functors to complexes** are corepresented on homotopy categories. -/
theorem nonempty_coyoneda_iso {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {Ψ : (QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hΨ : IsTensorWith A.1 (Prestack.underlyingPullback
      (Prestack.toPoint (squareRootGerbe L).deRham)) (Ψ ≫ (halfTwisted L).ι))
    (h : IsRightAdjointOn Ψ (𝟙 _) coeff) :
    Nonempty (coyoneda.obj (op (hoObj A)) ≅ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (Prestack.point k)) coeff ⋙
        coyoneda.obj (op (hoObj (structureSheaf (Prestack.point k))))) := by
  have hP := (isStableCategory_qcoh (Prestack.point k)).quasicategory
  have hL := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  obtain ⟨adj⟩ := nonempty_adjunction_of_isRightAdjointOn
    (C := ⟨(QCoh (Prestack.point k) : SSet.{u + 1}), hP⟩)
    (D := ⟨(halfTwisted L : SSet.{u + 1}), hL⟩)
    (Ψ := ObjectProperty.homMk Ψ) (c := ObjectProperty.homMk coeff) h
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hΨ
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  obtain ⟨E⟩ := nonempty_fullyFaithful_hoFunctor (F := (halfTwisted L).ι)
    (isFullyFaithful_fullSubcomplex_ι _).toQuasicategory
  let j := asIso (Truncated.HomotopyCategory.homMk e.toTruncated)
  let i : hoObj (Ψ.app _ (structureSheaf (Prestack.point k))) ≅ hoObj A := E.preimageIso j
  exact ⟨coyoneda.mapIso i.op ≪≫ adj.homotopyCategoryAdjunction.compCoyonedaIso.app
    (op (hoObj (structureSheaf (Prestack.point k))))⟩

end SatakeTheory.MainEquivalence

end
