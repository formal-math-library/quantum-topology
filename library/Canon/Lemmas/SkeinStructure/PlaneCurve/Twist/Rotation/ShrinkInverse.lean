/-
Functionals of a series from the Schur coefficients of its shrinking.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Series
import Canon.Lemmas.Young.Covers

/-!
# Undoing the substitution `X ↦ (1 - Q) X`

The substitution is the identity modulo `Q`, so a functional applied coefficient by coefficient to
a series is a combination, with series as coefficients, of the Schur coefficients of its
substitute, as soon as these live on finitely many diagrams.

## Main results

* `SkeinStructure.PlaneCurve.exists_map_eq_sum_schurSeries_shrinkSeries`
-/

open SymmetricFunction (complete schurBasis)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The part of degree `i` in `Q` of the substitution `X ↦ (1 - Q) X`. -/
def shrinkCoeff (i : ℕ) : MvPolynomial ℕ ℤ →+ MvPolynomial ℕ ℤ :=
  (PowerSeries.coeff i).toAddMonoidHom.comp shrink.toAddMonoidHom

/-- The substitution is the identity in degree zero. -/
theorem shrinkCoeff_zero (x : MvPolynomial ℕ ℤ) : shrinkCoeff 0 x = x := by
  show PowerSeries.coeff 0 (shrink x) = x
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h : (PowerSeries.constantCoeff.comp shrink) = RingHom.id (MvPolynomial ℕ ℤ) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [shrink]) fun m => ?_
    simp only [RingHom.comp_apply, shrink, MvPolynomial.eval₂Hom_X', map_sum, map_mul, map_pow,
      map_neg, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, RingHom.id_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [elementary, complete, show ¬((m : ℤ) + 1 < 0) by omega,
      show (m : ℤ) + 1 ≠ 0 by omega]
  exact RingHom.congr_fun h x

/-- The functionals whose convolution with the substitution is a given one. -/
def inverseCoeff (L : MvPolynomial ℕ ℤ →+ ℤ) : ℕ → MvPolynomial ℕ ℤ →+ ℤ
  | 0 => L
  | i + 1 => -∑ a : Fin (i + 1), (inverseCoeff L a).comp (shrinkCoeff (i + 1 - a))
termination_by i => i
decreasing_by omega

/-- The convolution of the functionals with the substitution. -/
theorem sum_inverseCoeff_shrinkCoeff (L : MvPolynomial ℕ ℤ →+ ℤ) (i : ℕ)
    (x : MvPolynomial ℕ ℤ) :
    ∑ a ∈ Finset.range (i + 1), inverseCoeff L a (shrinkCoeff (i - a) x) =
      if i = 0 then L x else 0 := by
  rcases i with _ | i
  · simp [inverseCoeff, shrinkCoeff_zero]
  · rw [Finset.sum_range_succ, Nat.sub_self, shrinkCoeff_zero, if_neg i.succ_ne_zero]
    conv_lhs => arg 2; rw [inverseCoeff]
    simp [← Fin.sum_univ_eq_sum_range (fun a => inverseCoeff L a (shrinkCoeff (i + 1 - a) x))]

/-- **A functional of a series from the Schur coefficients of its substitute.** -/
theorem exists_map_eq_sum_schurSeries_shrinkSeries (n : ℕ) (L : MvPolynomial ℕ ℤ →+ ℤ) :
    ∃ c : YoungDiagram →₀ PowerSeries ℤ, ∀ G : PowerSeries (MvPolynomial ℕ ℤ),
      (∀ l μ, μ.cells.card ≠ n →
        (schurBasis ℤ).repr (PowerSeries.coeff l (shrinkSeries G)) μ = 0) →
      (PowerSeries.mk fun l => L (PowerSeries.coeff l G)) =
        c.sum fun μ r => r * schurSeries μ (shrinkSeries G) := by
  classical
  let T := YoungDiagram.ofCard n
  let v : YoungDiagram → PowerSeries ℤ := fun μ =>
    PowerSeries.mk fun i => inverseCoeff L i (schurBasis ℤ μ)
  refine ⟨Finsupp.onFinset T (fun μ => if μ ∈ T then v μ else 0) fun μ h => by aesop,
    fun G hG => ?_⟩
  rw [Finsupp.onFinset_sum _ (by simp)]
  ext l
  simp only [map_sum, PowerSeries.coeff_mk]
  have hval : ∀ i x, (∀ μ, μ ∉ T → (schurBasis ℤ).repr x μ = 0) →
      inverseCoeff L i x =
        ∑ μ ∈ T, (schurBasis ℤ).repr x μ * inverseCoeff L i (schurBasis ℤ μ) := by
    intro i x hx
    conv_lhs => rw [← (schurBasis ℤ).linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (s := T)
      (fun μ hμ => by_contra fun h => Finsupp.mem_support_iff.1 hμ (hx μ h))
      (fun μ r => r • schurBasis ℤ μ) (fun μ _ => by simp), map_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_zsmul, smul_eq_mul]
  calc L (PowerSeries.coeff l G)
      = ∑ i ∈ Finset.range (l + 1), ∑ a ∈ Finset.range (l - i + 1),
          inverseCoeff L a (shrinkCoeff (l - i - a) (PowerSeries.coeff i G)) := by
        simp only [sum_inverseCoeff_shrinkCoeff]
        rw [Finset.sum_eq_single l (fun i hi hne => if_neg (by
          simp only [Finset.mem_range] at hi; omega)) (by simp)]
        simp
    _ = ∑ a ∈ Finset.range (l + 1),
          inverseCoeff L a (PowerSeries.coeff (l - a) (shrinkSeries G)) := by
        simp only [shrinkSeries, PowerSeries.coeff_mk, map_sum]
        rw [Finset.sum_comm' (t' := Finset.range (l + 1))
          (s' := fun a => Finset.range (l - a + 1)) (by simp only [Finset.mem_range]; omega)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        rw [show l - i - a = l - a - i by omega]
        rfl
    _ = ∑ μ ∈ T, PowerSeries.coeff l
          ((if μ ∈ T then v μ else 0) * schurSeries μ (shrinkSeries G)) := by
        rw [Finset.sum_congr rfl fun a _ => hval a _ fun μ hμ => hG _ _ (by simpa [T] using hμ),
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ hμ => ?_
        rw [if_pos hμ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [v, schurSeries, mul_comm]

end SkeinStructure.PlaneCurve

end
