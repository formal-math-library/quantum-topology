import Canon.Lemmas.WFoam.Classify.SolutionEquiv
import Canon.Lemmas.WFoam.SKTG.CompatibleEquation
import Canon.Lemmas.WFoam.Translate.NormalisedSolution

/-!
# The compatible expansions and the normalised solutions

A compatible expansion solves the associator equation and has the degree-one part fixed by the
noose, and there is one such solution, which also solves the twist equation. So, given that the
expansion of this solution is compatible and that the noose fixes the degree one part, the
compatible expansions correspond to the normalised solutions of both equations
(Bar-Natan–Dancso II, Theorem 4.27).

## Main results

* `WFoamB.exists_equiv_compatible`: the correspondence.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

open Diagram ArrowAlgebra ArrowSpace

variable {K : Type*} [Field K] [CharZero K]
  {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m} {Φ : Ass K (Fin 3)}

/-- **The compatible expansions correspond to the normalised solutions.** -/
theorem exists_equiv_compatible (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu _ sKTG.rightAssociator.2) Φ)
    (hnorm : ∀ {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m},
      IsCompatible K Zu Zw → IsHomomorphicExpansionOn K
          capFreeWenjugationPositiveDiscOperations Zw →
      (∀ α x, ArrowSpace.IsGroupLike K true (Zw α x)) → ∀ {b : tr K (Fin 2)} {D : tder K 2},
      IsVertexValue K true Zw (exp (wheelsOfTr b + upper D 0)) → ∀ {u : tder K 2}, IsSolution u →
      IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) u →
      component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (hback : ∀ {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m},
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Zw →
      (∀ α x, ArrowSpace.IsGroupLike K true (Zw α x)) → ∀ {b : tr K (Fin 2)} {D : tder K 2},
      IsVertexValue K true Zw (exp (wheelsOfTr b + upper D 0)) → ∀ {u : tder K 2}, IsSolution u →
      IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) u → IsTwistSolution u →
      IsAssociatorSolution Φ u →
      component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 →
      IsCompatible K Zu Zw) :
    (∃ Zw : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionOn K
            capFreeWenjugationPositiveDiscOperations Zw ∧ IsCompatible K Zu Zw) ∧
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
              (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃ {u : tder K 2 // IsSolution u},
        (∀ Z, ∃ V : Series K 2,
          IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1) ∧
          (∀ Z, IsHomomorphicExpansionO K Z.1 ↔
            ∀ a, IsDufloFunction (e Z).1 a → PowerSeries.evalNegHom a = a) ∧
          ∀ Z, IsCompatible K Zu Z.1 ↔
            IsTwistSolution (e Z).1 ∧ IsAssociatorSolution Φ (e Z).1 ∧
              component (gradedPart K (Fin 2)) 1
                (((e Z).1 : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
  obtain ⟨e, he, hO⟩ := exists_equiv_isSolution K
  obtain ⟨u₀, hu₀, htw, hass, hn₀⟩ := exists_normalised_isSolution hA
  have key : ∀ Z, ∃ (b : tr K (Fin 2)) (D : tder K 2),
      IsVertexValue K true (Subtype.val Z) (exp (wheelsOfTr b + upper D 0)) ∧
        IsVertexTangentialAut (exp (wheelsOfTr b + upper D 0)) (e Z).1 := fun Z => by
    obtain ⟨b, D, hb⟩ := Z.2.2.2
    obtain ⟨V, hV, hu⟩ := he Z
    obtain rfl := ArrowSpace.eq_of_isVertexValue hV hb
    exact ⟨b, D, hb, hu⟩
  refine ⟨?_, e, he, hO, fun Z => ⟨fun hc => ?_, fun h => ?_⟩⟩
  · obtain ⟨b, D, hb, hu⟩ := key (e.symm ⟨u₀, hu₀⟩)
    rw [e.apply_symm_apply] at hu
    exact ⟨_, (e.symm ⟨u₀, hu₀⟩).2.1, hback (e.symm ⟨u₀, hu₀⟩).2.1 (e.symm ⟨u₀, hu₀⟩).2.2.1
      hb hu₀ hu htw hass hn₀⟩
  · obtain ⟨b, D, hb, hu⟩ := key Z
    have hna := hnorm hc Z.2.1 Z.2.2.1 hb (e Z).2 hu
    have ha := hc.isAssociatorSolution hA hΦ Z.2.1 Z.2.2.1 hb hu
    obtain heq := eq_of_isAssociatorSolution (e Z).2 hu₀ hna hn₀ ha hass
    exact ⟨heq ▸ htw, ha, hna⟩
  · obtain ⟨b, D, hb, hu⟩ := key Z
    exact hback Z.2.1 Z.2.2.1 hb (e Z).2 hu h.1 h.2.1 h.2.2

end WFoamB
