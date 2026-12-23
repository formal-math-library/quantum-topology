import Canon.Lemmas.WFoam.SKTG.Compatibility
import Canon.Lemmas.WFoam.SKTG.CompatibleEquation
import Canon.Lemmas.WFoam.SKTG.NooseFoam
import Canon.Lemmas.WFoam.SKTG.NooseValue

/-!
# Agreement on the noose and on the right associator

For a normalised solution of the associator equation, the opened value of the foam of the noose
and that of the right associator are `α` of the values of the expansion of knotted graphs.

## Main results

* `WFoamB.SKTG.alphaFamily_eq_toOpened`: `α` on a graph without closed components.
* `WFoamB.SKTG.alphaFamily_noose`, `WFoamB.SKTG.alphaFamily_rightAssociator`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open WFoamB.Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra IsFoamOf

variable {K : Type*} [Field K]

/-- On a graph without closed components the opened `α` is `α`. -/
theorem alphaFamily_eq_toOpened (Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    {α : sKTGSig.Kind} (x : sKTG.Obj α) {g : Diagram Unit} (hg : g.loops = [])
    (hs : (Quot.mk _ g : Skeleton) = α.1) {m : ℕ} {c : ChordRel.Diag →₀ K}
    (hc : ChordSpace.mk K c = (Zu α x m).1) :
    alphaFamily Zu α x m =
      toOpened K (ArrowSpace.mk K true (IsCompatible.alphaLin K c)) := by
  obtain ⟨c', hc', hs'⟩ := exists_representative (Zu α x m).2
  rw [alphaFamily, ← hc', openedAlphaMap_mk, IsCompatible.mk_alphaLin_eq (hc.trans hc'.symm),
    openedAlpha, IsCompatible.alphaLin, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have h := (sameEdges_of_quot_eq (hs.trans (hs' D hD).symm)).trans (sameEdges_skeleton D.1).symm
  have hl : D.1.loops = [] := List.eq_nil_of_length_eq_zero (by rw [h.2.2.2.2, hg]; rfl)
  rw [map_smul, map_smul, openLoops_of_loops_eq_nil (show (toFoam D.1).loops = [] by
    simp [IsFoamOf.toFoam, Diagram.mapEnds, hl])]
  rfl

variable [CharZero K] {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
  {b : tr K (Fin 2)} {D : tder K 2} (hV : IsVertexSeries (exp (wheelsOfTr b + upper D 0)))
  {u : tder K 2} (C : Series K 1)

include hV in
/-- **Agreement on the noose.** -/
theorem alphaFamily_noose (hn : IsNooseValue K Zu) (hu : IsSolution u)
    (h1 : component (FreeAlgebra.gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (hD : (D : Fin 2 → Ass K (Fin 2)) = ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)))
    (m : ℕ) :
    alphaFamily Zu _ sKTG.noose.2 m =
      openedValue K (BoxValues.standard (fun _ => exp (wheelsOfTr b + upper D 0)) C)
        nooseDiagram m := by
  obtain ⟨c, hc, -⟩ := exists_representative (Zu _ sKTG.noose.2 m).2
  rw [alphaFamily_eq_toOpened Zu _ (g := nooseDiagram) rfl rfl hc,
    IsNooseValue.mk_alphaLin_eq_fillSeries hn hu h1 hD hV hc, openedValue,
    openLoops_of_loops_eq_nil (by decide : (toFoam (nooseDiagram : Diagram Bool)).loops = []),
    value_toFoam_nooseDiagram]

include hV in
/-- **Agreement on the right associator.** -/
theorem alphaFamily_rightAssociator {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu _ sKTG.rightAssociator.2) Φ)
    (hu : IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) u)
    (hass : IsAssociatorSolution Φ u) (m : ℕ) :
    alphaFamily Zu _ sKTG.rightAssociator.2 m =
      openedValue K (BoxValues.standard (fun _ => exp (wheelsOfTr b + upper D 0)) C)
        associatorDiagram m := by
  let y : Fin 3 → degreePart K 3 1 :=
    ![StrandWords.chordArrows K 0 1, StrandWords.chordArrows K 0 2, StrandWords.chordArrows K 1 2]
  have heq := (forall_mk_alphaLin_eq_value_iff true (y := y)
    (fun i => by fin_cases i <;> rfl) hV C Φ).2
    ((StrandWords.isAssociatorSolution_iff_series hA hu hV.unitary).1 hass) m
  rw [alphaFamily_eq_toOpened Zu _ (g := associatorDiagram) rfl rfl
      (c := ∑ w : Fin m → Fin 3, KV.Ass.coeff (List.ofFn w) Φ •
        ChordRel.chordSum K [(1, IsHorizontalSeries.wordDiagram (List.ofFn w))])
      (by rw [hΦ m, map_sum]; exact Finset.sum_congr rfl fun w _ => map_smul _ _ _),
    heq, openedValue, openLoops_of_loops_eq_nil
      (by decide : (toFoam (associatorDiagram : Diagram Bool)).loops = [])]

end SKTG

end WFoamB
