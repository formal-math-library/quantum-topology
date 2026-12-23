import Canon.Lemmas.KashiwaraVergne.SolutionOfAssociator
import Canon.Lemmas.KashiwaraVergne.TauSolution
import Canon.WFoam.Compatible
import Canon.Lemmas.WFoam.Translate.AssociatorEquation

/-!
# The twist equation and the associator equation in `TAut`

The twist equation of Bar-Natan and Dancso says that `F` is fixed by the involution `τ` of
Alekseev and Torossian, and the right side of their associator equation is the pentagon solution
`Φ_F` of `F^{21}`, the inverse of `Φ_F^{3,2,1}`. So the symmetric solution of a Drinfeld
associator satisfies both equations.

## Main results

* `WFoamB.isTwistSolution_iff_tau_eq`: the twist equation is `τ(F) = F`.
* `WFoamB.IsAssociatorSolution.opEval_eq_pentagonSolution`: the associator equation in terms of
  `KV.pentagonSolution`, and its converse for a horizontal chord associator.
* `WFoamB.exists_isSolution_isTwistSolution_isAssociatorSolution`: a solution of both equations
  for every Drinfeld associator.
-/

open GradedCompletion FreeAlgebra

namespace WFoamB

open KV KV.Ass

variable {K : Type*} [Field K] [CharZero K]

/-- The twist equation in a monoid: `S` is an involution that commutes with `E` and `G'` is the
inverse of `S F S`. -/
private theorem twist_iff {M : Type*} [Monoid M] {S A F E E' G' : M} (hSS : S * S = 1)
    (hTS : E * S = S * E) (hE : E * E' = 1) (hE' : E' * E = 1) (hG : G' * (S * F * S) = 1)
    (hG' : S * F * S * G' = 1) :
    E = G' * A * F ↔ S * A * S * (S * F * S) * E' = F := by
  constructor
  · intro h
    have h1 : S * F * S * E = A * F := by
      rw [h, mul_assoc G', ← mul_assoc, hG', one_mul]
    calc S * A * S * (S * F * S) * E'
        = S * (A * (S * S) * F) * S * E' := by simp only [mul_assoc]
      _ = S * (S * F * S * E) * S * E' := by rw [hSS, mul_one, h1]
      _ = (S * S) * F * (S * (E * S)) * E' := by simp only [mul_assoc]
      _ = F := by rw [hTS, ← mul_assoc S S, hSS, one_mul, one_mul, mul_assoc, hE, mul_one]
  · intro h
    have h1 : S * A * S * (S * F * S) = F * E := by
      calc S * A * S * (S * F * S) = S * A * S * (S * F * S) * (E' * E) := by rw [hE', mul_one]
        _ = F * E := by rw [← mul_assoc, h]
    have h2 : A * F = S * F * S * E := by
      calc A * F = (S * S) * A * (S * S) * F * (S * S) := by
            rw [hSS, one_mul, mul_one, mul_one]
        _ = S * (S * A * S * (S * F * S)) * S := by simp only [mul_assoc]
        _ = S * F * (E * S) := by rw [h1]; simp only [mul_assoc]
        _ = S * F * S * E := by rw [hTS]; simp only [mul_assoc]
    rw [mul_assoc G', h2, ← mul_assoc, hG, one_mul]

omit [CharZero K] in
/-- The automorphism `R = exp (y, 0)` is the conjugate of `exp (0, x)` by the exchange of the
variables. -/
private theorem tanExp_gen_one_zero :
    tanExp (![gen 1, 0] : Fin 2 → Ass K (Fin 2)) =
      subst ![gen 1, gen 0] * tanExp ![0, gen 0] * subst ![gen 1, gen 0] := by
  rw [← tanExp_ins_swap]
  congr 1
  funext k
  fin_cases k <;> simp [ins, subst_gen_of_coeff_nil, coeff_gen, Finset.sum_filter,
    Fin.sum_univ_two]

/-- The twist equation for `F = exp u` is the symmetry `τ(F) = F`. -/
theorem isTwistSolution_iff_tau_eq (u : tder K 2) :
    IsTwistSolution u ↔
      tau (tanExp (u : Fin 2 → Ass K (Fin 2))) = tanExp (u : Fin 2 → Ass K (Fin 2)) := by
  have hT : infBraid K 2 0 1 = ![gen 1, gen 0] := by
    funext k
    fin_cases k <;> simp [infBraid]
  rw [IsTwistSolution, hT, tau, tanExp_gen_one_zero]
  refine twist_iff (LinearMap.ext fun f => subst_swap_subst_swap f) ?_ ?_ ?_ ?_ ?_
  · have h := subst_swap_mul_tanExp_smul_t (K := K) (1 / 2)
    have hSS : (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * subst ![gen 1, gen 0] =
        1 := LinearMap.ext fun f => subst_swap_subst_swap f
    conv_lhs => rw [← h]
    rw [mul_assoc, hSS, mul_one]
  · exact (congrArg (fun w => _ * tanExp w) (neg_smul _ _)).trans (tanExp_mul_tanExp_neg _)
  · exact (congrArg (fun w => tanExp w * _) (neg_smul _ _)).trans (tanExp_neg_mul_tanExp _)
  · rw [← tanExp_ins_swap]
    exact tanExp_neg_mul_tanExp _
  · rw [← tanExp_ins_swap]
    exact tanExp_mul_tanExp_neg _

/-- The pentagon solution of `F^{21}` with the composed maps of strands written out. -/
private theorem pentagonSolution_ins_swap (u : Fin 2 → Ass K (Fin 2)) :
    pentagonSolution (ins ![some 1, some 0] u) =
      tanExp (-ins ![some 1, some 1, some 0] u) * tanExp (-ins ![some 1, some 0, none] u) *
        tanExp (ins ![none, some 1, some 0] u) * tanExp (ins ![some 1, some 0, some 0] u) := by
  have e : ∀ s t : Fin 3 → Option (Fin 2), (∀ i, (s i).bind ![some 1, some 0] = t i) →
      ins s (ins ![some 1, some 0] u) = ins t u := fun s t h => by rw [ins_ins, funext h]
  rw [pentagonSolution, e ![some 0, some 0, some 1] ![some 1, some 1, some 0] (by decide),
    e ![some 0, some 1, none] ![some 1, some 0, none] (by decide),
    e ![none, some 0, some 1] ![none, some 1, some 0] (by decide),
    e ![some 0, some 1, some 1] ![some 1, some 0, some 0] (by decide)]

/-- The associator equation gives that the value of `Φ` at the infinitesimal braids is the
pentagon solution of `F^{21}`. -/
theorem IsAssociatorSolution.opEval_eq_pentagonSolution {Φ : Ass K (Fin 3)} {u : tder K 2}
    (h : IsAssociatorSolution Φ u) :
    opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
        tupleDer (infBraid K 3 1 2)] =
      pentagonSolution (ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) := by
  rw [h.opEval_eq, pentagonSolution_ins_swap]

/-- For a horizontal chord associator the associator equation says that its value at the
infinitesimal braids is the pentagon solution of `F^{21}`. -/
theorem IsHorizontalChordAssociator.isAssociatorSolution_iff_pentagonSolution
    {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ) (u : tder K 2) :
    IsAssociatorSolution Φ u ↔
      opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
          tupleDer (infBraid K 3 1 2)] =
        pentagonSolution (ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2))) := by
  rw [hA.isAssociatorSolution_iff, pentagonSolution_ins_swap]

omit [CharZero K] in
/-- The substitution that reverses three strands conjugates the tangential automorphism of a
tuple to that of the reversed tuple. -/
theorem tanExp_ins_reverse (a : Fin 3 → Ass K (Fin 3)) :
    tanExp (ins ![some 2, some 1, some 0] a) =
      subst ![gen 2, gen 1, gen 0] * tanExp a * subst ![gen 2, gen 1, gen 0] := by
  have hs : strandSum K (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) =
      ![gen 2, gen 1, gen 0] := by
    funext l
    fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ]
  have hPP : ∀ f : Ass K (Fin 3),
      subst (![gen 2, gen 1, gen 0] : Fin 3 → Ass K (Fin 3))
        (subst (![gen 2, gen 1, gen 0] : Fin 3 → Ass K (Fin 3)) f) = f := fun f => by
    have h : (fun x => subst (![gen 2, gen 1, gen 0] : Fin 3 → Ass K (Fin 3))
        ((![gen 2, gen 1, gen 0] : Fin 3 → Ass K (Fin 3)) x)) = (gen : Fin 3 → Ass K (Fin 3)) := by
      funext x
      fin_cases x <;> simp [subst_gen_of_coeff_nil, coeff_gen]
    rw [subst_subst _ _ (fun x => by fin_cases x <;> simp [coeff_gen]), h, subst_gen_self]
  refine LinearMap.ext fun f => ?_
  have h := tanExp_ins_subst ![some 2, some 1, some 0] a (subst ![gen 2, gen 1, gen 0] f)
  rw [hs, hPP] at h
  rw [h]
  rfl

/-- The pentagon solution of `F^{21}` is the inverse of `Φ_F^{3,2,1}`. -/
theorem pentagonSolution_swap_mul (u : Fin 2 → Ass K (Fin 2)) {ψ : Fin 3 → Ass K (Fin 3)}
    (h : pentagonSolution u = tanExp ψ) :
    pentagonSolution (ins ![some 1, some 0] u) *
      tanExp (ins ![some 2, some 1, some 0] ψ) = 1 := by
  set P : Module.End K (Ass K (Fin 3)) := subst ![gen 2, gen 1, gen 0] with hP
  have hPP : P * P = 1 := by
    have h0 := tanExp_ins_reverse (0 : Fin 3 → Ass K (Fin 3))
    have e : ins ![some 2, some 1, some 0] (0 : Fin 3 → Ass K (Fin 3)) = 0 := by
      funext i
      fin_cases i <;> simp [ins]
    rw [e, tanExp_zero, mul_one] at h0
    exact h0.symm
  have hc : ∀ s : Fin 3 → Option (Fin 2),
      P * tanExp (ins s u) * P =
        tanExp (ins ![s 2, s 1, s 0] u) := fun s => by
    rw [hP, ← tanExp_ins_reverse, ins_ins]
    congr 2
    funext i
    fin_cases i <;> rfl
  have hcn : ∀ s : Fin 3 → Option (Fin 2),
      P * tanExp (-ins s u) * P = tanExp (-ins ![s 2, s 1, s 0] u) := fun s => by
    calc P * tanExp (-ins s u) * P
        = P * tanExp (-ins s u) * P * (P * tanExp (ins s u) * P *
            tanExp (-ins ![s 2, s 1, s 0] u)) := by
          rw [hc, tanExp_mul_tanExp_neg, mul_one]
      _ = P * (tanExp (-ins s u) * (P * P) * tanExp (ins s u)) * P *
            tanExp (-ins ![s 2, s 1, s 0] u) := by simp only [mul_assoc]
      _ = tanExp (-ins ![s 2, s 1, s 0] u) := by
          rw [hPP, mul_one, tanExp_neg_mul_tanExp, mul_one, hPP, one_mul]
  have hrev : P * pentagonSolution u * P =
      tanExp (-ins ![some 1, some 0, some 0] u) * tanExp (-ins ![none, some 1, some 0] u) *
        tanExp (ins ![some 1, some 0, none] u) * tanExp (ins ![some 1, some 1, some 0] u) := by
    rw [pentagonSolution]
    have hsplit : ∀ A B : Module.End K (Ass K (Fin 3)),
        P * (A * B) * P = P * A * P * (P * B * P) := fun A B => by
      calc P * (A * B) * P = P * A * (P * P) * B * P := by rw [hPP, mul_one]; simp only [mul_assoc]
        _ = P * A * P * (P * B * P) := by simp only [mul_assoc]
    simp only [hsplit, hc, hcn]
    rfl
  rw [tanExp_ins_reverse, ← h, ← hP, hrev, pentagonSolution_ins_swap]
  set a := ins (K := K) ![some 1, some 1, some 0] u
  set b := ins (K := K) ![some 1, some 0, none] u
  set c := ins (K := K) ![none, some 1, some 0] u
  set d := ins (K := K) ![some 1, some 0, some 0] u
  calc tanExp (-a) * tanExp (-b) * tanExp c * tanExp d *
        (tanExp (-d) * tanExp (-c) * tanExp b * tanExp a)
      = tanExp (-a) * (tanExp (-b) * (tanExp c * (tanExp d * tanExp (-d)) * tanExp (-c)) *
          tanExp b) * tanExp a := by simp only [mul_assoc]
    _ = 1 := by
        rw [tanExp_mul_tanExp_neg, mul_one, tanExp_mul_tanExp_neg, mul_one,
          tanExp_neg_mul_tanExp, mul_one, tanExp_neg_mul_tanExp]

/-- **A compatible solution for a Drinfeld associator.** If the horizontal chord associator `Φ`
has as value at the infinitesimal braids the operator of a Drinfeld associator, some solution of the generalized
Kashiwara–Vergne problem satisfies the twist equation and the associator equation for `Φ`. -/
theorem exists_isSolution_isTwistSolution_isAssociatorSolution {Φ : Ass K (Fin 3)}
    (hA : IsHorizontalChordAssociator Φ) {Ψ : Ass K (Fin 2)} (hΨ : IsDrinfeldAssociator Ψ)
    (hΦ : opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
      tupleDer (infBraid K 3 1 2)] = assocAut Ψ 0 1 2) :
    ∃ (u : tder K 2) (a : PowerSeries K), IsSolution u ∧ IsDufloFunction u a ∧
      IsTwistSolution u ∧ IsAssociatorSolution Φ u := by
  obtain ⟨u, a, hu, hs, ha, hτ⟩ := exists_solution_of_isDrinfeldAssociator Ψ hΨ
  obtain ⟨ψ, -, hψ, -, -, -, -, hinv, -⟩ := exists_tder_assocAut hΨ
  refine ⟨u, a, hs, ha, (isTwistSolution_iff_tau_eq u).2 hτ,
    (hA.isAssociatorSolution_iff_pentagonSolution u).2 ?_⟩
  have h := pentagonSolution_swap_mul (u : Fin 2 → Ass K (Fin 2)) (hu.trans hψ.symm)
  rw [hΦ, ← hψ]
  exact (left_inv_eq_right_inv h hinv).symm

end WFoamB
