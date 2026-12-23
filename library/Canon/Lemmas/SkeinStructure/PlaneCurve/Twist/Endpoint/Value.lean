/-
The endpoint of the descent: level flags count a Schur coefficient of omega.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.BothSides
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.DualCount
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.StrictCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CutSpan
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.StableCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.ValueRepr
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Graded

/-!
# The endpoint

Both the Euler characteristic of the level flags and the Schur coefficient of `omega` are linear
combinations of the numbers of invariant subspaces with given types.  They agree on nilpotent
pairs, so they agree on all pairs, whatever their eigenvalues.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_levelFlags_eq_repr_omega`.
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {μ : YoungDiagram}

/-- The level flags of all pairs of one dimension are one combination of the types at the cut. -/
theorem exists_levelFlags_eq_typeCuts {n : ℕ} [NeZero n] (hμ : μ.cells.card = n) :
    ∃ c : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ →₀ ℤ,
      ∀ (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)),
        subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) =
          c.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2) := by
  obtain ⟨c, hc⟩ := exists_coeff_typeCut n
    (fun a η => chi (complexCoord ⁻¹' dualFibre μ (pairVec a η)))
    fun e a η => chi_dualFibre_conj (by rw [hμ, Fintype.card_fin]) e a η
  choose cS hcS using fun xy : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ =>
    exists_typeCut_eq_cutFlags n xy.1 xy.2
  refine exists_levelFlags_eq_typeCuts_of_dual hμ (Finsupp.linearCombination ℤ cS c)
    fun a η ha => ?_
  let val := Finsupp.linearCombination ℤ fun q : Σ m : ℕ, (Fin (m + 1) → ℕ) × Fin (m + 1) =>
    subspaceChi (cutFlags true q.2.1 q.2.2 a η)
  have hval : ∀ d, val d = d.sum fun q k => k * subspaceChi (cutFlags true q.2.1 q.2.2 a η) :=
    fun d => rfl
  rw [hc a η ha, ← hval]
  simp only [hcS _ a η ha, ← hval]
  simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, smul_eq_mul]

/-- The endpoint for the coordinates `Fin n`. -/
theorem subspaceChi_levelFlags_eq_repr_omega_fin {n : ℕ} [NeZero n] (hμ : μ.cells.card = n)
    (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)) :
    subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) =
      schurSign μ * (schurBasis ℤ).repr (omega a η) μ := by
  classical
  obtain ⟨cf, hcf⟩ := exists_levelFlags_eq_typeCuts (μ := μ) (n := n) hμ
  obtain ⟨cg, hcg⟩ := exists_repr_omega_eq_typeCuts (ι := Fin n) μ
  let val := fun (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)) =>
    Finsupp.linearCombination ℤ fun xy : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ =>
      subspaceChi (typeCutSet a η xy.1 xy.2)
  have hval : ∀ a η d, val a η d =
      d.sum fun xy k => k * subspaceChi (typeCutSet a η xy.1 xy.2) := fun _ _ _ => rfl
  have h0 := sum_typeCut_eq_zero_of_isNilpotent n (cf - cg) (fun a' η' ha' => ?_) a η
  · rw [← hval, map_sub, hval, hval, ← hcf, ← hcg, sub_eq_zero] at h0
    exact h0
  rw [← hval, map_sub, hval, hval, ← hcf, ← hcg, sub_eq_zero,
    repr_omega_of_isNilpotent μ a' η' ha']
  -- on a nilpotent pair both sides say whether it is good of the shape
  have htop : ∀ r : ZMod 1, gradePiece (fun _ : Fin n => (0 : ZMod 1)) r = ⊤ := fun r => by
    simp [gradePiece, Subsingleton.elim r 0]
  have h := subspaceChi_levelFlags_graded μ 1 (.inl rfl) (fun _ : Fin n => (0 : ZMod 1)) 0 a' η' ha'
    (fun r => by simp [htop]) fun r hr => absurd (Subsingleton.elim r 0) hr
  simp only [htop, Submodule.mem_top, implies_true, and_true] at h
  rw [h]
  split_ifs
  · rw [schurSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  · rw [mul_zero]

/-- **The endpoint.**  For every pair, of any eigenvalues, the level flags of a diagram have as
Euler characteristic the signed coefficient of its Schur function in `omega`. -/
theorem subspaceChi_levelFlags_eq_repr_omega {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hμ : μ.cells.card = Fintype.card ι) (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    subspaceChi (levelFlags μ 1 (fun _ => ⊤) a η) =
      schurSign μ * (schurBasis ℤ).repr (omega a η) μ := by
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  rw [← subspaceChi_levelFlags_conj (Fintype.equivFin ι).symm a η,
    subspaceChi_levelFlags_eq_repr_omega_fin hμ, omega_conj]

end SkeinStructure.PlaneCurve

end
