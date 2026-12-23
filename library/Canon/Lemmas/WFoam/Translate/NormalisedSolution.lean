import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.KashiwaraVergne.PentagonUnique
import Canon.Lemmas.WFoam.Translate.TwistAssociator
import Canon.Lemmas.WFoam.HorizontalAssociator

/-!
# The normalised solution of a horizontal chord associator

With `F = exp u` also every `F exp (λ t)`, `t = (y, x)`, solves the Kashiwara–Vergne equations,
the twist equation and the associator equation. The normalisation `u = (y/2, 0) + ⋯` leaves
exactly one solution, the symmetric solution of Alekseev and Torossian.

## Main results

* `WFoamB.eq_of_isAssociatorSolution`: at most one normalised solution.
* `WFoamB.exists_normalised_isSolution`: a normalised solution of all the equations.
-/

open GradedCompletion FreeAlgebra

namespace WFoamB

open KV KV.Ass

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The second series has no term of degree one exactly when the coefficient of `x` in it is
zero, as `tder` leaves out that of `y`. -/
theorem component_one_eq_zero_iff (u : tder K 2) :
    component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 ↔
      coeff [0] ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
  refine ⟨fun h => by rw [coeff_eq_repr_component, List.length_singleton, h, map_zero,
    Finsupp.zero_apply], fun h => ?_⟩
  refine (basisFreeMonoid K (Fin 2)).repr.map_eq_zero_iff.1 (Finsupp.ext fun w => ?_)
  obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective w
  by_cases hv : v.length = 1
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 hv
    have e := coeff_eq_repr_component [i] ((u : Fin 2 → Ass K (Fin 2)) 1)
    rw [List.length_singleton] at e
    rw [Finsupp.zero_apply, ← e]
    fin_cases i
    exacts [h, (mem_tder_iff.1 u.2 1).2]
  · exact repr_eq_zero_of_mem_gradedPart (Ass.component_mem 1 _) hv

/-- The normalised solutions are `r / 2` in degree one. -/
theorem sub_half_rTuple_mem_tupleDegGE {u : tder K 2} (hu : IsSolution u)
    (h1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0) :
    (u : Fin 2 → Ass K (Fin 2)) - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2 := by
  have h0 := (component_one_eq_zero_iff u).1 h1
  have hd := coeff_sub_coeff_of_tanExp_add_eq_ch hu.1
  rw [h0, sub_zero] at hd
  refine mem_tupleDegGE_iff.2 fun k => mem_degreeGE_iff_coeff.2 fun w hw => ?_
  rw [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, sub_eq_zero]
  rcases w with _ | ⟨i, _ | ⟨j, w⟩⟩
  · rw [coeff_nil_of_mem_tder u.2]
    fin_cases k <;> simp [rTuple, coeff_gen]
  · fin_cases k <;> fin_cases i
    · simpa [rTuple, coeff_gen] using (mem_tder_iff.1 u.2 0).2
    · simpa [rTuple, coeff_gen] using hd
    · simpa [rTuple] using h0
    · simpa [rTuple] using (mem_tder_iff.1 u.2 1).2
  · simp at hw

/-- **Uniqueness.** Two normalised solutions with the associator equation for one series are
equal. -/
theorem eq_of_isAssociatorSolution {Φ : Ass K (Fin 3)} {u v : tder K 2} (hu : IsSolution u)
    (hv : IsSolution v)
    (hu1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (hv1 : component (gradedPart K (Fin 2)) 1 ((v : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (hua : IsAssociatorSolution Φ u) (hva : IsAssociatorSolution Φ v) : u = v := by
  have h := hua.opEval_eq_pentagonSolution.symm.trans hva.opEval_eq_pentagonSolution
  set s : Fin 2 → Option (Fin 2) := ![some 1, some 0]
  have hd : ins s (u : Fin 2 → Ass K (Fin 2)) - ins s (v : Fin 2 → Ass K (Fin 2)) ∈
      tupleDegGE K 2 2 := by
    have e := (tupleDegGE K 2 2).sub_mem (sub_half_rTuple_mem_tupleDegGE hu hu1)
      (sub_half_rTuple_mem_tupleDegGE hv hv1)
    rw [sub_sub_sub_cancel_right (u : Fin 2 → Ass K (Fin 2)) (v : Fin 2 → Ass K (Fin 2))] at e
    rw [← insLin_apply, ← insLin_apply, ← map_sub, insLin_apply]
    exact ins_mem_tupleDegGE _ e
  have e := eq_of_pentagonSolution_eq (ins_mem_tder s u.2) (ins_mem_tder s v.2) hd h
  have hT : tanExp (u : Fin 2 → Ass K (Fin 2)) = tanExp (v : Fin 2 → Ass K (Fin 2)) := by
    have e' := congrArg (fun a => subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) * tanExp a *
      subst (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))) e
    simp only [s, tanExp_ins_swap] at e'
    have hSS : (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * subst ![gen 1, gen 0] =
        1 := LinearMap.ext fun f => subst_swap_subst_swap f
    simp only [mul_assoc, hSS, mul_one] at e'
    simpa only [← mul_assoc, hSS, one_mul] using e'
  exact Subtype.ext (tanExp_injOn_tder u.2 v.2 hT)

/-- **Existence.** For a horizontal chord associator some normalised solution satisfies the
twist equation and the associator equation. -/
theorem exists_normalised_isSolution {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ) :
    ∃ u : tder K 2, IsSolution u ∧ IsTwistSolution u ∧ IsAssociatorSolution Φ u ∧
      component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0 := by
  have hA' := hA
  obtain ⟨Ψ, hΨ, hΦ⟩ := hA
  obtain ⟨ψ, hψ, hψT, h2, hsp, hj, hπ, hinv, hpent⟩ := exists_tder_assocAut hΨ
  obtain ⟨u, hu, h1, hpu⟩ := exists_pentagonSolution_eq hψ h2 hsp hπ hpent
  have hkv := tanExp_apply_add_eq_ch hu h1 (by
    rw [hpu]
    exact tanExp_apply_of_tupleDer_eq_zero ψ hsp)
  refine ⟨⟨u, hu⟩, ⟨hkv, exists_isDufloFunction (u := ⟨u, hu⟩) hψ hpu hj hkv⟩,
    (isTwistSolution_iff_tau_eq ⟨u, hu⟩).2 (tau_tanExp_eq hu h1 hψ hpu hsp hinv hkv),
    (hA'.isAssociatorSolution_iff_pentagonSolution ⟨u, hu⟩).2 ?_, ?_⟩
  · rw [opEval_eq_assocAut_of_lift_chord_eq hΦ, ← hψT]
    exact (left_inv_eq_right_inv (pentagonSolution_swap_mul u hpu) hinv).symm
  · refine (component_one_eq_zero_iff ⟨u, hu⟩).2 ?_
    have h := mem_degreeGE_iff_coeff.1 (mem_tupleDegGE_iff.1 h1 1) [0] (by simp)
    simpa [rTuple] using h

end WFoamB
