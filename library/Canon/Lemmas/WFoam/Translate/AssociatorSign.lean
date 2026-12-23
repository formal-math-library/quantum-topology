import Canon.Lemmas.KashiwaraVergne.PentagonDegreeTwo
import Canon.Lemmas.WFoam.Translate.NormalisedSolution

/-!
# The sign in the associator equation

The associator equation of Bar-Natan and Dancso fixes the sign of the associator: with a solution of
the Kashiwara–Vergne equations on the right, the series on the left begins with
`1 - [t¹², t²³] / 24`. This is the convention of Alekseev and Torossian; the associators of Drinfeld,
with the factors in the same order, are the inverses and begin with `1 + [t¹², t²³] / 24`.

## Main results

* `WFoamB.coeff_AB_of_isAssociatorSolution`: the coefficient of `t¹² t²³` is `-1 / 24`.
-/

namespace WFoamB

open KV KV.Ass
open GradedCompletion (component)
open FreeAlgebra (gradedPart)

variable {K : Type*} [Field K] [CharZero K]

/-- The functional `π` takes the value `-3 c` on the logarithm of a group-like series
`Ψ = 1 + c [A, B] + ⋯` at the infinitesimal braids `t¹²` and `t²³`. -/
theorem piTwo_lieEval_log {Ψ : Ass K (Fin 2)} (hΨ : Ass.IsGroupLike Ψ)
    (hl : ∀ i, coeff [i] Ψ = 0) :
    piTwo (lieEval (GradedCompletion.log Ψ) ![infBraid K 3 0 1, infBraid K 3 1 2]) =
      -3 * coeff [0, 1] Ψ := by
  have ht : ∀ y : Fin 2, (![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) y ∈ tupleDegGE K 3 1 := fun y =>
    tder_le_tupleDegGE_one _ (by fin_cases y <;> exact infBraid_mem_tder (by decide))
  have hlog : GradedCompletion.log Ψ - coeff [0, 1] Ψ • (gen 0 * gen 1 - gen 1 * gen 0) ∈
      GradedCompletion.degreeGE (gradedPart K (Fin 2)) 3 := by
    have h2 := log_mem_degreeGE_two hl
    have hsw := hΨ.coeff_add_coeff 0 1
    rw [hl 0, zero_mul] at hsw
    have hsq : ∀ i, coeff [i, i] Ψ = 0 := fun i => by
      have e := hΨ.coeff_sq i
      rw [hl i, mul_zero] at e
      linear_combination -(1 / 2 : K) * e
    have h0 := ((Ass.isGroupLike_iff_log_mem_lie Ψ).1 ((Ass.isGroupLike_iff_comul Ψ).1 hΨ)).1
    rw [mem_degreeGE_iff_coeff] at h2 ⊢
    intro w hw
    match w, hw with
    | [], _ => rw [map_sub, h2 [] (by simp), map_smul]; simp [coeff_gen_mul]
    | [x], _ => rw [map_sub, h2 [x] (by simp), map_smul]; simp [coeff_gen_mul, coeff_gen]
    | [x, y], _ =>
      rw [map_sub, coeff_pair_log h0 hl, map_smul]
      fin_cases x <;> fin_cases y <;>
        simp [coeff_gen_mul, coeff_gen, hsq, eq_neg_of_add_eq_zero_right hsw]
    | _ :: _ :: _ :: _, hw => simp at hw; omega
  have h := lieEval_sub_mem_tupleDegGE _ _ hlog ht
  rw [lieEval_smul, lieEval_gen_mul_sub 0 1 ht] at h
  have hz := piTwo_eq_zero_of_mem_tupleDegGE h
  have hb : piTwo (tbr ((![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) 0) ((![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) 1)) = -3 := piTwo_tbr_infBraid
  rw [map_sub, map_smul, hb, smul_eq_mul] at hz
  linear_combination hz

omit [CharZero K] in
/-- Reversing the three strands changes the sign of the functional `π`. -/
theorem piTwo_ins_reverse {ψ : Fin 3 → Ass K (Fin 3)} (hψ : ψ ∈ tder K 3) :
    piTwo (ins ![some 2, some 1, some 0] ψ) = -piTwo ψ := by
  have hsw : ∀ k i j : Fin 3, coeff [i, j] (ψ k) + coeff [j, i] (ψ k) = 0 := fun k i j =>
    coeff_pair_add_coeff_swap_of_mem_lie ((mem_tder_iff.1 hψ k).1) i j
  have hc : ∀ k i j : Fin 3, coeff [i, j] (ins ![some 2, some 1, some 0] ψ k) =
      coeff [i.rev, j.rev] (ψ k.rev) := fun k i j => by
    have hs : (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) = fun i => some i.rev := by
      funext i
      fin_cases i <;> rfl
    rw [hs, coeff_ins_of_eq_some (s := fun i => some (Fin.rev i)) ψ (rfl : _ = some k.rev)]
    simp
  rw [piTwo_apply, piTwo_apply, hc, hc, hc]
  change coeff [1, 0] (ψ 2) + coeff [0, 2] (ψ 1) + coeff [2, 1] (ψ 0) = _
  linear_combination hsw 0 2 1 + hsw 1 0 2 + hsw 2 1 0

/-- **The sign of the associator.** A group-like series `Ψ(t¹², t²³)` without terms of degree one
that satisfies the associator equation with a normalised solution of the Kashiwara–Vergne equations
begins with `1 - [t¹², t²³] / 24`. -/
theorem coeff_AB_of_isAssociatorSolution {Ψ : Ass K (Fin 2)} (hΨ : Ass.IsGroupLike Ψ)
    (hl : ∀ i, coeff [i] Ψ = 0) {u : tder K 2} (hu : IsSolution u)
    (h1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (h : IsAssociatorSolution (subst ![gen 0, gen 2] Ψ) u) : coeff [0, 1] Ψ = -(1 / 24) := by
  obtain ⟨h0, hlie⟩ := (Ass.isGroupLike_iff_log_mem_lie Ψ).1 ((Ass.isGroupLike_iff_comul Ψ).1 hΨ)
  have ht : ∀ y : Fin 2, (![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) y ∈ tder K 3 := fun y => by
    fin_cases y <;> exact infBraid_mem_tder (by decide)
  have hD := pentagonSolution_swap_mul (u : Fin 2 → Ass K (Fin 2)) (tanExp_pentTuple u.2).symm
  rw [← h.opEval_eq_pentagonSolution,
    opEval_eq_assocAut_of_lift_chord_eq (lift_chord_component_subst Ψ), assocAut,
    ← tanExp_lieEval_log h0 hlie (a := infBraid K 3 0 1) (b := infBraid K 3 1 2)
      (tder_le_tupleDegGE_one _ (ht 0)) (tder_le_tupleDegGE_one _ (ht 1))] at hD
  have hψ := pentTuple_mem_tder u.2
  have e := congrArg piTwo (tanExp_injOn_tder (lieEval_mem_tder _ ht)
    (neg_mem (ins_mem_tder ![some 2, some 1, some 0] hψ))
    (left_inv_eq_right_inv hD (tanExp_mul_tanExp_neg _)))
  rw [piTwo_lieEval_log hΨ hl, map_neg, piTwo_ins_reverse hψ, neg_neg, ← piTwo_homTuple_two,
    piTwo_of_tanExp_eq_pentagonSolution u.2 (sub_half_rTuple_mem_tupleDegGE hu h1) hψ
      (tanExp_pentTuple u.2)] at e
  linear_combination (-1 / 3 : K) * e

end WFoamB
