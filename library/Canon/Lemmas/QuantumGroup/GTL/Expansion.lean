/-
The expansions of the monodromy of the Cartan currents at the two ends.
-/
import Canon.Lemmas.QuantumGroup.GTL.CartanRelations
import Canon.Lemmas.QuantumGroup.GTL.MonodromyLimit
import Canon.Lemmas.QuantumGroup.GTL.Periodic

/-!
# Expansions of the monodromy

`GTL.loopPsi` gives the coefficients of the expansions of the monodromy of `ξ_i(u)` in
`exp (-2πiu)` far down and in `exp (2πiu)` far up, and the residue sum of degree zero is the
difference of the two constant terms.

## Main results

* `QuantumGroup.GTL.IsPoleBound.hasSum_loopPsi`
* `QuantumGroup.GTL.IsPoleBound.residueSum_zero`
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ}

/-- The expansions of the monodromy and the value of the residue sum of degree zero. -/
theorem IsPoleBound.monodromy_expansion (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) :
    (2 * π * Complex.I * ħ) • residueSum ρ P K i 0 =
        loopPsi ρ P K true i 0 - loopPsi ρ P K false i 0 ∧
      ∃ R : ℝ, ∀ u : ℂ,
        (u.im < -R → HasSum (fun n => (cycExp u)⁻¹ ^ n • loopPsi ρ P K true i n)
          (sCartan ρ P K i u)) ∧
        (R < u.im → HasSum (fun n => cycExp u ^ n • loopPsi ρ P K false i n)
          (sCartan ρ P K i u)) := by
  have hreg := h.isRegular_xiCartan i
  have hGa : ∀ {η : ℂ}, η = 1 ∨ η = -1 → ∀ p ∈ P i, AnalyticAt ℂ (gCartan ρ P K η i) p :=
    fun hη p hp => hreg.analyticAt_regProd hη (mem_regSet_of_mem hP hη hp)
  set G : ℂ → cartan ρ := fun u => gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u
  have hG : ∀ p ∈ P i, AnalyticAt ℂ G p := fun p hp =>
    (hGa (.inl rfl) p hp).mul (hGa (.inr rfl) p hp)
  set c : ℂ → ℕ → cartan ρ := fun q l => part (xiElt ρ i) (P i) K q l
  have hGc : ∀ p ∈ P i, ∀ q l, AnalyticAt ℂ (fun u => G u * c q l) p := fun p hp q l =>
    (hG p hp).mul analyticAt_const
  obtain ⟨h0, R, hR⟩ := hasSum_of_periodic (P i) hP K (sCartan ρ P K i)
    (fun q l u => ħ • (G u * c q l))
    (fun u hu => hreg.monodromy_add_one hu) (fun u hu => hreg.analyticAt_monodromy hu)
    (fun p hp l => (hGc p hp p l).fun_const_smul) (fun p hp => by
      refine ⟨fun u => G u + ħ • ∑ q ∈ (P i).erase p, ∑ l ∈ range K,
          ((u - q) ^ (l + 1))⁻¹ • (G u * c q l),
        (hG p hp).fun_add (Finset.analyticAt_fun_sum _ fun q hq =>
          Finset.analyticAt_fun_sum _ fun l _ =>
            ((analyticAt_id.sub analyticAt_const).pow _ |>.inv (pow_ne_zero _
              (sub_ne_zero.2 (Finset.ne_of_mem_erase hq).symm))).smul
              (hGc p hp q l)).fun_const_smul, ?_⟩
      filter_upwards [eventually_mem_perSet (P i) p] with u hu
      rw [sCartan, hreg.monodromy_eq (perSet_subset_regSet (.inl rfl) _ hu)
        (perSet_subset_regSet (.inr rfl) _ hu)]
      rw [show regProd 1 (xiCartan ρ P K i) (xiResidue ρ i) u * xiCartan ρ P K i u *
          regProd (-1) (xiCartan ρ P K i) (xiResidue ρ i) u = G u * xiCartan ρ P K i u from
        mul_right_comm _ _ _, xiCartan, ← Finset.add_sum_erase (P i) _ hp, mul_add, mul_one,
        mul_smul_comm, mul_add, smul_add]
      simp only [c, mul_sum, mul_smul_comm, smul_sum, smul_comm ħ]
      abel)
    _ _ hreg.tendsto_monodromy_atTop hreg.tendsto_monodromy_atBot
    (fun m : ℤ => (2 * π * Complex.I * ħ) • residueSum ρ P K i m) (fun m => by
      simp only [residueSum, smul_sum]
      refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
      have ha : AnalyticAt ℂ (fun u => cycExp (m * u) • G u) p :=
        ((analyticAt_cycExp _).comp_of_eq (f := fun u => (m : ℂ) * u) (by fun_prop) rfl).fun_smul
          (hG p hp)
      have e : (fun u => Complex.exp (2 * π * Complex.I * m * u) • ħ • (G u * c p l)) = fun u =>
          ħ • ((ContinuousLinearMap.mul ℂ (cartan ρ)).flip (c p l) (cycExp (m * u) • G u)) := by
        funext u
        simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', smul_mul_assoc,
          cycExp]
        rw [smul_comm, mul_assoc]
      have ha' : AnalyticAt ℂ (fun u => (ContinuousLinearMap.mul ℂ (cartan ρ)).flip (c p l)
          (cycExp (m * u) • G u)) p :=
        (((ContinuousLinearMap.mul ℂ (cartan ρ)).flip (c p l)).analyticAt _).comp ha
      rw [e, jet_smul ha', jet_clm _ ha, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', smul_smul])
  refine ⟨?_, R, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · rw [h0]
    simp [loopPsi, sgn, neg_smul]
  · refine ((hR u).2 hu).congr_fun fun n => ?_
    rw [loopPsi, cycExp]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sgn]
    · simp [hn.ne', sgn]
  · refine ((hR u).1 hu).congr_fun fun n => ?_
    rw [loopPsi, cycExp]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sgn]
    · simp [hn.ne', sgn, neg_smul]

/-- **The expansions of the monodromy at the two ends.** -/
theorem IsPoleBound.hasSum_loopPsi (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) :
    ∃ R : ℝ, ∀ u : ℂ,
      (u.im < -R → HasSum (fun n => (cycExp u)⁻¹ ^ n • loopPsi ρ P K true i n)
        (sCartan ρ P K i u)) ∧
      (R < u.im → HasSum (fun n => cycExp u ^ n • loopPsi ρ P K false i n)
        (sCartan ρ P K i u)) :=
  (h.monodromy_expansion hP).2

/-- **The residue sum of degree zero** is the difference of the two constant terms. -/
theorem IsPoleBound.residueSum_zero (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) :
    (2 * π * Complex.I * ħ) • residueSum ρ P K i 0 =
      loopPsi ρ P K true i 0 - loopPsi ρ P K false i 0 :=
  (h.monodromy_expansion hP).1

end QuantumGroup.GTL
