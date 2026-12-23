/-
The exchange of the symbols of the formal quantum group as the Chevalley involution.
-/
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Exchange
import Canon.Published3.QuantumGroup.UhChevalleyInvolution

/-!
# Exchanging the symbols of the formal quantum group

The proofs about the formal quantum group exchange the symbols `E_i` and `F_i` and change the sign
of `H_i` in series over the free algebra. On the quantum group this is the Chevalley involution.

## Main results

* `Published3.Links.FormalExchange.equiv_exchangeSymbols`
-/

noncomputable section

namespace Published3.Links.FormalExchange

open PowerSeries QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}

/-- **The exchange of the symbols is the Chevalley involution.** -/
theorem equiv_exchangeSymbols (hd : ∀ i, (d i : k) = C.d i) (u : PowerSeries (Free I k)) :
    equiv C d hd (mk C.toOther.a d (mapAlgHom (exchangeSymbols I k) u)) =
      DrinfeldJimbo.chevalleyInvolution k C (halfParameter k)
        (equiv C d hd (mk C.toOther.a d u)) := by
  let g : PowerSeries (Free I k) →+* UhB k C (halfParameter k) :=
    (equiv C d hd).toRingEquiv.toRingHom.comp (mk C.toOther.a d)
  have hX : g X = (X : k⟦X⟧) • (1 : UhB k C (halfParameter k)) :=
    (equiv_mk hd X).trans ((congrArg _ series_X).trans (UhB.mk_X k C (halfParameter k)))
  refine DFunLike.congr_fun (f := g.comp (mapAlgHom (exchangeSymbols I k)).toRingHom)
    (g := (UhB.omegaHom k C (halfParameter k)).toRingHom.comp g)
    (Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ ?_ fun a => ?_) u
  · refine Eq.trans (congrArg g ?_) hX
    simp [mapAlgHom_apply]
  · refine (congrArg (UhB.omegaHom k C (halfParameter k)) hX).trans ?_
    rw [map_smul, map_one]
  · change g (mapAlgHom (exchangeSymbols I k) (PowerSeries.C a)) =
      UhB.omegaHom k C (halfParameter k) (g (PowerSeries.C a))
    have hC : ∀ x, mapAlgHom (exchangeSymbols I k) (PowerSeries.C x) =
        PowerSeries.C (exchangeSymbols I k x) := fun x => by simp [mapAlgHom_apply]
    rw [hC]
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      have h : g (PowerSeries.C (algebraMap k (Free I k) c)) =
          algebraMap k⟦X⟧ (UhB k C (halfParameter k)) (PowerSeries.C c) := by
        refine Eq.trans (congrArg (fun x => equiv C d hd (mk C.toOther.a d x)) ?_)
          (AlgEquiv.commutes (equiv C d hd) (PowerSeries.C c))
        exact (PowerSeries.map_C _ _).symm
      rw [AlgHom.commutes, h, AlgHom.commutes]
    | grade1 x =>
      have hH : ∀ i, g (PowerSeries.C (freeH i)) = UhB.H k C (halfParameter k) i := equiv_H hd
      have hE : ∀ i, g (PowerSeries.C (freeE i)) = UhB.E k C (halfParameter k) i := equiv_E hd
      have hF : ∀ i, g (PowerSeries.C (freeF i)) = UhB.F k C (halfParameter k) i := equiv_F hd
      rcases x with i | i | i
      · change g (PowerSeries.C (exchangeSymbols I k (freeH i))) =
          UhB.omegaHom k C _ (g (PowerSeries.C (freeH i)))
        rw [exchangeSymbols_freeH, map_neg, map_neg, hH, UhB.omegaHom_H]
      · change g (PowerSeries.C (exchangeSymbols I k (freeE i))) =
          UhB.omegaHom k C _ (g (PowerSeries.C (freeE i)))
        rw [exchangeSymbols_freeE, hE, hF, UhB.omegaHom_E]
      · change g (PowerSeries.C (exchangeSymbols I k (freeF i))) =
          UhB.omegaHom k C _ (g (PowerSeries.C (freeF i)))
        rw [exchangeSymbols_freeF, hE, hF, UhB.omegaHom_F]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]

end Published3.Links.FormalExchange

end
