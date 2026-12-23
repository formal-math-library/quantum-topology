import Canon.WFoam.Compatible.Map
import Canon.Lemmas.StatementNotions.WFoam.CompatibleCriterion

/-!
# Compatible expansions that commute with all the operations

The expansions of the orientable w-tangled foams that commute with every operation, wenjugation
included, are those of the solutions with even Duflo function. So Theorem 4.27 of Bar-Natan and
Dancso II holds for them in this form: they exist for an associator with even Duflo function, and
among them the compatible ones correspond to the normalised solutions of the twist and associator
equations.

## Main results

* `StatementNotions.WFoam.exists_isHomomorphicExpansionO_isSquareCompatible`: existence.
* `StatementNotions.WFoam.exists_equiv_evenSolution_isSquareCompatible`: the correspondence.
-/

open GradedCompletion (component)
open FreeAlgebra (gradedPart)
open KV KV.Ass WFoamB

namespace StatementNotions.WFoam

variable {K : Type*} [Field K] [CharZero K]
  {Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au K).Obj α} {Φ : Ass K (Fin 3)}

omit [CharZero K] in
/-- The square of the map `a` commutes exactly when the families agree on every pair of a
knotted graph and a foam of one diagram of it, as there is one such foam. -/
theorem isSquareCompatible_iff_isCompatible
    {Zw : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m} :
    IsSquareCompatible K Zu Zw ↔ IsCompatible K Zu Zw := by
  have hmap : ∀ x, IsFoamOf x (foamMap x) := fun x => by
    obtain ⟨d, hd⟩ := Quot.exists_rep x.2.1
    refine ⟨d, hd.symm, ?_⟩
    show Quot.map IsFoamOf.toFoam (fun _ _ h => SKTG.cong_toFoam_of_isotopic h) x.2.1 = _
    rw [← hd]
    rfl
  exact ⟨fun h x y hy => by rw [(IsFoamOf.existsUnique x).unique hy (hmap x)]; exact h x,
    fun h x => h x (foamMap x) (hmap x)⟩

/-- If the Duflo function of the solutions of the associator equation for `Φ` is even, some
group-like v-small expansion commuting with all the operations makes the square commute. -/
theorem exists_isHomomorphicExpansionO_isSquareCompatible (hZu : IsHomomorphicExpansionU K Zu)
    (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
      (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ)
    (hn : IsNooseValue K Zu)
    (heven : ∀ (u : tder K 2) (a : PowerSeries K), IsSolution u → IsAssociatorSolution Φ u →
      IsDufloFunction u a → PowerSeries.evalNegHom a = a) :
    ∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        ArrowSpace.IsVSmall K true Z ∧ IsSquareCompatible K Zu Z := by
  obtain ⟨Z, hZ, hg, hv, hc⟩ :=
    (exists_isHomomorphicExpansionO_isCompatible_iff hZu hA hΦ hn).2 heven
  exact ⟨Z, hZ, hg, hv, isSquareCompatible_iff_isCompatible.2 hc⟩

/-- The group-like v-small expansions commuting with all the operations correspond to the
solutions with even Duflo function, and the compatible ones to the normalised solutions of the
twist equation and the associator equation. -/
theorem exists_equiv_evenSolution_isSquareCompatible (hZu : IsHomomorphicExpansionU K Zu)
    (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
      (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ)
    (hn : IsNooseValue K Zu) :
    ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
          IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
            ArrowSpace.IsVSmall K true Z} ≃
        {u : tder K 2 // IsSolution u ∧
          ∀ a, IsDufloFunction u a → PowerSeries.evalNegHom a = a},
      (∀ Z, ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
        ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1) ∧
        ∀ Z, IsSquareCompatible K Zu Z.1 ↔
          IsTwistSolution (e Z).1 ∧ IsAssociatorSolution Φ (e Z).1 ∧
            component (gradedPart K (Fin 2)) 1 (((e Z).1 : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
  obtain ⟨-, e, he, hO, hiff⟩ := exists_equiv_compatible (Zu := Zu) hA hΦ
    (fun hc hZ hg _ _ hV _ hu hVu => hc.component_one_eq_zero hn hZ hg hV hu hVu)
    (fun hZ hg _ _ hV _ hu hVu htw hass h1 =>
      SKTG.isCompatible_of_isSolution hZu hA hΦ hn hZ hg hV hu hVu htw hass h1)
  let incl : ∀ Z : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
      IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        ArrowSpace.IsVSmall K true Z},
      {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
        IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
          (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} :=
    fun Z => ⟨Z.1, ⟨Z.2.1.1, fun β x _ => Z.2.1.2 β x⟩, Z.2.2⟩
  let f : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
        IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
          ArrowSpace.IsVSmall K true Z} ≃
      {u : tder K 2 // IsSolution u ∧
        ∀ a, IsDufloFunction u a → PowerSeries.evalNegHom a = a} :=
    { toFun := fun Z => ⟨(e (incl Z)).1, (e (incl Z)).2, (hO (incl Z)).1 Z.2.1⟩
      invFun := fun u => ⟨(e.symm ⟨u.1, u.2.1⟩).1,
        (hO _).2 (fun a ha => u.2.2 a (by rwa [e.apply_symm_apply] at ha)),
        (e.symm ⟨u.1, u.2.1⟩).2.2⟩
      left_inv := fun Z => Subtype.ext <| by
        have h := congrArg Subtype.val (e.symm_apply_apply (incl Z))
        exact h
      right_inv := fun u => Subtype.ext <| by
        have h := congrArg Subtype.val (e.apply_symm_apply ⟨u.1, u.2.1⟩)
        exact h }
  exact ⟨f, fun Z => he (incl Z),
    fun Z => isSquareCompatible_iff_isCompatible.trans (hiff (incl Z))⟩

end StatementNotions.WFoam
