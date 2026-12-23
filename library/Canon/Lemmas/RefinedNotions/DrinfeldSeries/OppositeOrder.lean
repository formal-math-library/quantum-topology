import Canon.Lemmas.KashiwaraVergne.AssociatorTder

/-!
# The equations of a Drinfeld associator with the products in the opposite order

The pentagon and hexagon equations of Alekseev and Torossian are equations between products of
tangential automorphisms. Which factor acts first is fixed by their Proposition 9.1: the functional
`π` takes the value `1 / 8` on the part of degree two of an associator. With the products in the
opposite order the value is `-1 / 8`.

## Main results

* `RefinedNotions.DrinfeldSeries.exists_piTwo_eq_of_opposite`: the value of `π` for the equations with
  the products in the opposite order.
-/

namespace RefinedNotions.DrinfeldSeries

open KV KV.Ass KV.IsDrinfeldAssociator GradedCompletion

variable {K : Type*} [Field K]

/-- A series with constant term `1` that satisfies the pentagon equation with the products in the
opposite order has no term of degree one. -/
theorem coeff_letter_of_opposite {Φ : Ass K (Fin 2)} (h0 : coeff [] Φ = 1)
    (hp : opEval Φ ![tupleDer (infBraid K 4 0 1), tupleDer (infBraid K 4 1 2 + infBraid K 4 1 3)] *
        opEval Φ ![tupleDer (infBraid K 4 0 2 + infBraid K 4 1 2), tupleDer (infBraid K 4 2 3)] =
      assocAut Φ 1 2 3 *
        opEval Φ ![tupleDer (infBraid K 4 0 1 + infBraid K 4 0 2),
          tupleDer (infBraid K 4 1 3 + infBraid K 4 2 3)] * assocAut Φ 0 1 2) (y : Fin 2) :
    coeff [y] Φ = 0 := by
  have hE := fun a b : Fin 4 → Ass K (Fin 4) => hasExpansion_opEval (raisesDegree_pair a b) h0
  have hL := (hE (infBraid K 4 0 1) (infBraid K 4 1 2 + infBraid K 4 1 3)).mul
    (hE (infBraid K 4 0 2 + infBraid K 4 1 2) (infBraid K 4 2 3))
  have hR := ((hE (infBraid K 4 1 2) (infBraid K 4 2 3)).mul
    (hE (infBraid K 4 0 1 + infBraid K 4 0 2) (infBraid K 4 1 3 + infBraid K 4 2 3))).mul
    (hE (infBraid K 4 0 1) (infBraid K 4 1 2))
  have key := fun (x : Fin 4) (w : List (Fin 4)) (hw : w.length < 3) =>
    hL.coeff_eq_of_sub_eq_zero hR (sub_eq_zero.2 hp) x hw
  fin_cases y
  · have h1 := key 0 [0, 1] (by simp)
    simp [tupleDer_add, tupleDer_gen, infBraid, coeff_mul_gen, coeff_gen] at h1
    exact h1
  · have h1 := key 3 [3, 2] (by simp)
    simp [tupleDer_add, tupleDer_gen, infBraid, coeff_mul_gen, coeff_gen] at h1
    exact h1

variable [CharZero K]

/-- For a group-like series without terms of degree one that satisfies the first hexagon equation
with the products in the opposite order, the coefficient of `A B` is `1 / 24`. -/
theorem coeff_AB_of_opposite {Φ : Ass K (Fin 2)} (hg : Ass.IsGroupLike Φ)
    (h1 : ∀ y, coeff [y] Φ = 0)
    (hh : expHalf (infBraid K 3 0 2 + infBraid K 3 1 2) =
      assocAut Φ 2 1 0 * expHalf (infBraid K 3 1 2) * assocAut Φ 0 2 1 *
        expHalf (infBraid K 3 0 2) * assocAut Φ 1 0 2) :
    coeff [0, 1] Φ = 1 / 24 := by
  have hA := h1 0
  have hB := h1 1
  have h0 := hg.1
  have hAA : coeff [0, 0] Φ = 0 := by
    have h1 := hg.coeff_sq 0
    rw [hA, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBB : coeff [1, 1] Φ = 0 := by
    have h1 := hg.coeff_sq 1
    rw [hB, mul_zero] at h1
    linear_combination -(1 / 2 : K) * h1
  have hBA : coeff [1, 0] Φ = -coeff [0, 1] Φ := by
    have h1 := hg.coeff_add_coeff 0 1
    rw [hA, zero_mul] at h1
    linear_combination h1
  have hΦ := fun i j k : Fin 3 => hasExpansion_opEval_of_coeff
    (raisesDegree_pair (infBraid K 3 i j) (infBraid K 3 j k)) h0 hA hB hAA hBB hBA
  have hE := fun a : Fin 3 → Ass K (Fin 3) => hasExpansion_tanExp ((1 / 2 : K) • a)
  have hL := hE (infBraid K 3 0 2 + infBraid K 3 1 2)
  have hR := ((((hΦ 2 1 0).mul (hE (infBraid K 3 1 2))).mul (hΦ 0 2 1)).mul
    (hE (infBraid K 3 0 2))).mul (hΦ 1 0 2)
  have key := hL.coeff_add_eq_of_sub_eq_zero hR (sub_eq_zero.2 hh) 0 (w := [0, 2, 1]) (by simp)
  simp [tupleDer_smul, tupleDer_add, tupleDer_gen, tupleDer_mul, infBraid, mul_sub, sub_mul,
    mul_add, add_mul, mul_assoc, smul_sub, smul_add, coeff_gen_mul, coeff_mul_gen, coeff_gen] at key
  linear_combination (1 / 3 : K) * key

/-- The operator `Φ^{1,2,3}` of a group-like series `Φ = 1 + c [A, B] + ⋯` without terms of degree
one is the exponential of a tangential derivation on whose part of degree two `π` is `-3 c`. -/
theorem exists_tanExp_eq_and_piTwo_eq {Φ : Ass K (Fin 2)} (hg : Ass.IsGroupLike Φ)
    (h1 : ∀ y, coeff [y] Φ = 0) :
    ∃ ψ ∈ tder K 3, tanExp ψ = assocAut Φ 0 1 2 ∧ piTwo ψ = -3 * coeff [0, 1] Φ := by
  obtain ⟨h0, hlie⟩ := (Ass.isGroupLike_iff_log_mem_lie Φ).1 ((Ass.isGroupLike_iff_comul Φ).1 hg)
  have hd : GradedCompletion.log Φ - coeff [0, 1] Φ • (gen 0 * gen 1 - gen 1 * gen 0) ∈
      degreeGE (FreeAlgebra.gradedPart K (Fin 2)) 3 := by
    have hs := fun x => hg.coeff_sq x
    have ha := fun x y => hg.coeff_add_coeff x y
    simp only [h1, mul_zero] at hs ha
    have h2 := log_mem_degreeGE_two h1
    rw [mem_degreeGE_iff_coeff] at h2 ⊢
    intro w hw
    match w, hw with
    | [], _ =>
      rw [map_sub, h2 [] (by simp), map_smul]
      simp [coeff_gen_mul]
    | [x], _ =>
      rw [map_sub, h2 [x] (by simp), map_smul]
      simp [coeff_gen_mul, coeff_gen]
    | [x, y], _ =>
      rw [map_sub, coeff_pair_log h0 h1, map_smul]
      have hAA : coeff [0, 0] Φ = 0 := by linear_combination -(1 / 2 : K) * hs 0
      have hBB : coeff [1, 1] Φ = 0 := by linear_combination -(1 / 2 : K) * hs 1
      have hBA : coeff [1, 0] Φ = -coeff [0, 1] Φ := by linear_combination ha 0 1
      fin_cases x <;> fin_cases y <;> simp [coeff_gen_mul, coeff_gen, hAA, hBB, hBA]
    | _ :: _ :: _ :: _, hw => simp at hw; omega
  have ht : ∀ y : Fin 2, (![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) y ∈ tder K 3 := by
    intro y
    fin_cases y
    exacts [infBraid_mem_tder (by decide), infBraid_mem_tder (by decide)]
  have ht1 := fun y => tder_le_tupleDegGE_one _ (ht y)
  refine ⟨_, lieEval_mem_tder (GradedCompletion.log Φ) ht,
    tanExp_lieEval_log h0 hlie (ht1 0) (ht1 1), ?_⟩
  have hdiff := lieEval_sub_mem_tupleDegGE (GradedCompletion.log Φ) _ hd ht1
  rw [lieEval_smul, lieEval_gen_mul_sub 0 1 ht1] at hdiff
  have hz := piTwo_eq_zero_of_mem_tupleDegGE hdiff
  rw [map_sub, map_smul] at hz
  have hb : piTwo (tbr ((![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) 0) ((![infBraid K 3 0 1, infBraid K 3 1 2] :
      Fin 2 → Fin 3 → Ass K (Fin 3)) 1)) = -3 := piTwo_tbr_infBraid
  rw [hb, smul_eq_mul] at hz
  linear_combination hz

/-- **The opposite order contradicts Proposition 9.1 of the source.**  For a group-like series that
satisfies the pentagon equation and the first hexagon equation with the products in the opposite
order, the functional `π` takes the value `-1 / 8` on the part of degree two of the tangential
derivation of `Φ^{1,2,3}`. -/
theorem exists_piTwo_eq_of_opposite {Φ : Ass K (Fin 2)} (hg : Ass.IsGroupLike Φ)
    (hp : opEval Φ ![tupleDer (infBraid K 4 0 1), tupleDer (infBraid K 4 1 2 + infBraid K 4 1 3)] *
        opEval Φ ![tupleDer (infBraid K 4 0 2 + infBraid K 4 1 2), tupleDer (infBraid K 4 2 3)] =
      assocAut Φ 1 2 3 *
        opEval Φ ![tupleDer (infBraid K 4 0 1 + infBraid K 4 0 2),
          tupleDer (infBraid K 4 1 3 + infBraid K 4 2 3)] * assocAut Φ 0 1 2)
    (hh : expHalf (infBraid K 3 0 2 + infBraid K 3 1 2) =
      assocAut Φ 2 1 0 * expHalf (infBraid K 3 1 2) * assocAut Φ 0 2 1 *
        expHalf (infBraid K 3 0 2) * assocAut Φ 1 0 2) :
    ∃ ψ ∈ tder K 3, tanExp ψ = assocAut Φ 0 1 2 ∧ piTwo ψ = -(1 / 8) := by
  have h1 := coeff_letter_of_opposite hg.1 hp
  obtain ⟨ψ, hψ, h2, h3⟩ := exists_tanExp_eq_and_piTwo_eq hg h1
  refine ⟨ψ, hψ, h2, h3.trans ?_⟩
  rw [coeff_AB_of_opposite hg h1 hh]
  norm_num

end RefinedNotions.DrinfeldSeries
