import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Lemmas.StatementNotions.WFoamDegreeOneFreedom
import Canon.Lemmas.WFoam.SKTG.Backward
import Canon.Lemmas.WFoam.SKTG.Correspondence
import Canon.Lemmas.WFoam.SKTG.Normalisation

/-!
# When a compatible expansion commutes with all the operations

The solutions of the associator equation for one horizontal chord associator differ by factors
`exp (λ t)`, so they have one Duflo function (Alekseev–Torossian, Propositions 7.2 and 9.3). An
expansion of the orientable w-tangled foams that commutes with all the operations has an even
one. Hence, with the hypotheses of Theorem 4.27 of Bar-Natan and Dancso II, such an expansion,
group-like and v-small, is compatible with `Zᵘ` exactly when this Duflo function is even.

## Main results

* `StatementNotions.WFoam.eq_of_isDufloFunction_of_isAssociatorSolution`: one Duflo function.
* `StatementNotions.WFoam.exists_isHomomorphicExpansionO_isCompatible_iff`: the criterion.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass WFoamB

namespace StatementNotions.WFoam

variable {K : Type*} [Field K] [CharZero K]

/-- Every solution of the associator equation is moved to the normalised one by a factor
`exp (λ t)`, which keeps the Duflo functions. -/
theorem exists_normalised_shift {Φ : Ass K (Fin 3)} {u : tder K 2} (hu : IsSolution u)
    (ha : IsAssociatorSolution Φ u) {a : PowerSeries K} (hd : IsDufloFunction u a) :
    ∃ v : tder K 2, IsSolution v ∧ IsAssociatorSolution Φ v ∧ IsDufloFunction v a ∧
      component (gradedPart K (Fin 2)) 1 ((v : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
  set c : K := -coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1)
  have ht : c • tTuple K ∈ tder K 2 := Submodule.smul_mem _ _ tTuple_mem_tder
  refine ⟨_, isSolution_bch_smul_tTuple hu c, ha.bch_smul_tTuple c, ⟨hd.1, ?_⟩, ?_⟩
  · rw [jac_of_tanExp_eq_mul u.2 ht (bch_mem_tder u.2 ht)
      (tanExp_bch (tder_le_tupleDegGE_one 2 u.2) (tder_le_tupleDegGE_one 2 ht)),
      jac_smul_tTuple, map_zero, add_zero]
    exact hd.2
  · refine (component_one_eq_zero_iff _).2 ?_
    rw [coeff_singleton_bch (tder_le_tupleDegGE_one 2 u.2) (tder_le_tupleDegGE_one 2 ht)]
    simp [c, tTuple, coeff_gen]

/-- Two solutions of the associator equation for one series have the same Duflo function. -/
theorem eq_of_isDufloFunction_of_isAssociatorSolution {Φ : Ass K (Fin 3)} {u v : tder K 2}
    (hu : IsSolution u) (hv : IsSolution v) (hua : IsAssociatorSolution Φ u)
    (hva : IsAssociatorSolution Φ v) {a b : PowerSeries K} (ha : IsDufloFunction u a)
    (hb : IsDufloFunction v b) : a = b := by
  obtain ⟨u', hu', hua', ha', hu1⟩ := exists_normalised_shift hu hua ha
  obtain ⟨v', hv', hva', hb', hv1⟩ := exists_normalised_shift hv hva hb
  obtain rfl := WFoamB.eq_of_isAssociatorSolution hu' hv' hu1 hv1 hua' hva'
  exact eq_of_isDufloFunction ha' hb'

/-- With the hypotheses of Theorem 4.27, a group-like v-small expansion that commutes with all
the operations is compatible with `Zᵘ` for some choice of it exactly when the Duflo function of
the solutions of the associator equation for `Φ` is even. -/
theorem exists_isHomomorphicExpansionO_isCompatible_iff
    {Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au K).Obj α} (hZu : IsHomomorphicExpansionU K Zu)
    {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ)
    (hΦ : IsHorizontalSeries K (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
      (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ)
    (hn : IsNooseValue K Zu) :
    (∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
          ArrowSpace.IsVSmall K true Z ∧ IsCompatible K Zu Z) ↔
      ∀ (u : tder K 2) (a : PowerSeries K), IsSolution u → IsAssociatorSolution Φ u →
        IsDufloFunction u a → PowerSeries.evalNegHom a = a := by
  obtain ⟨-, e, -, hO, hiff⟩ := exists_equiv_compatible (Zu := Zu) hA hΦ
    (fun hc hZ hg _ _ hV _ hu hVu => hc.component_one_eq_zero hn hZ hg hV hu hVu)
    (fun hZ hg _ _ hV _ hu hVu htw hass h1 =>
      SKTG.isCompatible_of_isSolution hZu hA hΦ hn hZ hg hV hu hVu htw hass h1)
  constructor
  · rintro ⟨Z, hZ, hg, hv, hc⟩ u a hu hua ha
    let Z' : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
        IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
          (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} :=
      ⟨Z, ⟨hZ.1, fun β x _ => hZ.2 β x⟩, hg, hv⟩
    obtain ⟨b, hb⟩ := (e Z').2.2
    obtain rfl := eq_of_isDufloFunction_of_isAssociatorSolution hu (e Z').2 hua
      ((hiff Z').1 hc).2.1 ha hb
    exact (hO Z').1 hZ a hb
  · intro h
    obtain ⟨u, hu, htw, hass, h1⟩ := exists_normalised_isSolution hA
    have hu' := e.apply_symm_apply ⟨u, hu⟩
    refine ⟨(e.symm ⟨u, hu⟩).1, (hO _).2 fun a ha => ?_, (e.symm ⟨u, hu⟩).2.2.1,
      (e.symm ⟨u, hu⟩).2.2.2, (hiff _).2 ?_⟩
    · rw [hu'] at ha
      exact h u a hu hass ha
    · rw [hu']
      exact ⟨htw, hass, h1⟩

end StatementNotions.WFoam
