import Canon.Lemmas.RefinedNotions.DrinfeldSeries.Faithful
import Canon.Lemmas.RefinedNotions.DrinfeldSeries.Hexagon
import Canon.Lemmas.RefinedNotions.DrinfeldSeries.Pentagon

/-!
# The two conventions for Drinfeld associators

Alekseev and Torossian read the equations of an associator in the groups of tangential
automorphisms; their associators are the inverses `Ψ(B, A)` of the associators `Ψ(A, B)` of
Drinfeld's paper. This file proves it for the two definitions of the library.

## Main results

* `RefinedNotions.isDrinfeldAssociator_swap_iff`: `Ψ(B, A)` is a Drinfeld associator in the sense of
  `KV.IsDrinfeldAssociator` exactly when `Ψ(A, B)` is one in the sense of
  `Associator.IsDrinfeldAssociator`, with parameter `1`.
-/

namespace RefinedNotions

open KV KV.Ass ChordDiagram DrinfeldSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The pentagon relation of `Ψ(A, B)` in the algebra of horizontal chord diagrams, from the
pentagon equation of `Ψ(B, A)` between operators on series in four variables. -/
theorem DrinfeldSeries.pentagon_swap {Ψ : Ass K (Fin 2)} (hG : Associator.IsGroupLike Ψ)
    (h : KV.IsDrinfeldAssociator.pentagonDefect (Ass.subst ![gen 1, gen 0] Ψ) = 0) :
    PowerSeries.map (HorizontalAlgebra.mk K 4).toRingHom
        (pentagonLeft Ψ : PowerSeries (FreeAlgebra K (Chord 4))) =
      PowerSeries.map (HorizontalAlgebra.mk K 4).toRingHom
        (pentagonRight Ψ : PowerSeries (FreeAlgebra K (Chord 4))) := by
  refine PowerSeries.ext fun d => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact mk_component_eq (isGroupLike_pentagonLeft hG) (isGroupLike_pentagonRight hG)
    (chordRep_component_eq h) d

/-- The series `Ψ(B, A)` is a Drinfeld associator in the sense of `KV.IsDrinfeldAssociator`, whose
equations are read in the groups of tangential automorphisms, exactly when `Ψ(A, B)` is a Drinfeld
associator with parameter `1` in the sense of `Associator.IsDrinfeldAssociator`. -/
theorem isDrinfeldAssociator_swap_iff {Ψ : Ass K (Fin 2)} :
    KV.IsDrinfeldAssociator (Ass.subst ![gen 1, gen 0] Ψ : Ass K (Fin 2)) ↔
      Associator.IsDrinfeldAssociator (1 : K) Ψ := by
  have e : ∀ Φ : Ass K (Fin 2), (Ass.subst ![gen 1, gen 0] Φ : Ass K (Fin 2)) =
      Ass.subst ![(1 : K) • gen 1, (1 : K) • gen 0] Φ := fun Φ => by rw [one_smul, one_smul]
  constructor
  · intro h
    obtain ⟨hG, hinv, hpent, -, -⟩ := id h
    have hG' := isGroupLike_subst_swap_smul 1 ((Ass.isGroupLike_iff_comul _).mp hG)
    have hinv' := subst_swap_mul_subst_swap_smul 1 ((Ass.subst_swap_mul_eq_one_iff _).mp hinv)
    rw [← e, swap_swap Ψ] at hG' hinv'
    refine ⟨hexagon_of_swap h, ?_, hG', (Ass.subst_swap_mul_eq_one_iff _).mp hinv'⟩
    have h4 := pentagon_swap hG' hpent
    rw [map_pentagonLeft, map_pentagonRight] at h4
    exact h4
  · intro h
    have h1 := isDrinfeldAssociator_subst_swap_smul one_ne_zero h
    rwa [inv_one, one_smul, one_smul] at h1

end RefinedNotions
