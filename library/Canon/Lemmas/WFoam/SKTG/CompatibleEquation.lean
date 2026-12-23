import Canon.Lemmas.WFoam.SKTG.AlphaRelators
import Canon.Lemmas.WFoam.SKTG.AssociatorChords
import Canon.Lemmas.WFoam.SKTG.StandardValue
import Canon.Lemmas.WFoam.Translate.CompatibleEquations
import Canon.Lemmas.WFoam.Classify.Equivalence

/-!
# A compatible expansion solves the associator equation

Compatibility at the right associator says that the value of the foam expansion, a product of
four copies of the vertex series, is the image under `α` of the associator. For the derivation
attached to the vertex value this is the associator equation (Bar-Natan–Dancso II,
Theorem 4.27).

## Main results

* `WFoamB.IsCompatible.isAssociatorSolution`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]

/-- **Compatibility implies the associator equation.** -/
theorem IsCompatible.isAssociatorSolution
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsCompatible K Zu Zw) {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu _ sKTG.rightAssociator.2) Φ)
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Zw)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Zw α x)) {b : tr K (Fin 2)} {D : tder K 2}
    (hV : IsVertexValue K true Zw (exp (wheelsOfTr b + upper D 0))) {u : tder K 2}
    (hu : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) u) :
    IsAssociatorSolution Φ u := by
  set V : Series K 2 := exp (wheelsOfTr b + upper D 0)
  obtain ⟨g, hgC⟩ := IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum
    isOnSkeleton_capGen (hg (capGen true).1 (capGen true).2)
  have hVs : IsVertexSeries V := hZ.isVertexSeries_of_isVertexValue hg hV
  rw [StrandWords.isAssociatorSolution_iff_series hA hu hVs.unitary]
  let y : Fin 3 → degreePart K 3 1 :=
    ![StrandWords.chordArrows K 0 1, StrandWords.chordArrows K 0 2, StrandWords.chordArrows K 1 2]
  refine (SKTG.forall_mk_alphaLin_eq_value_iff true (y := y)
    (fun i => by fin_cases i <;> rfl) hVs (exp (wheelsOfTr (tr.mk g))) Φ).1 fun m => ?_
  obtain ⟨β, x, hx, hval⟩ := hZ.hasValue_standard hg hV hgC
    (d := IsFoamOf.toFoam SKTG.associatorDiagram) (by decide) (by decide)
  rw [← congrFun hval m]
  refine h.mk_alphaLin (x := sKTG.rightAssociator) (y := ⟨β, x⟩)
    ⟨SKTG.associatorDiagram, rfl, hx⟩ ?_
  rw [hΦ m, map_sum]
  exact Finset.sum_congr rfl fun w _ => map_smul _ _ _

end WFoamB
