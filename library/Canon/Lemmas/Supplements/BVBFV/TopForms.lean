/-
Interaction terms with top forms as coefficients do not contribute at the boundary.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseValue
import Canon.Lemmas.FieldTheoryResults.BVBFV.NoVertices

/-!
# Top forms as coefficients

A top form on a manifold restricts to zero on the boundary, so a vertex with such a coefficient does
not contribute to the boundary operator.  On a boundary of dimension zero fields have no
differential either.  So in quantum mechanics, where the coefficients are one-forms, the boundary
operator is zero.

## Main results

* `Supplements.BVBFV.perturbationOperator_eq_zero`
* `Supplements.BVBFV.boundaryOperator_eq_zero`: in quantum mechanics `Ω = 0`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} [Fintype ρ] {deg : ρ → ℕ}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} (W : ResidualSpace P)

/-- The form of a subgraph with a top form as a coefficient is zero. -/
theorem collapseForm_eq_zero {inA : Bool} {k m : ℕ} {I : Fin m → List ι}
    (Γ : CollapsingGraph V inA k I) {v : Fin (k + 1)}
    (h : V.coeffDegree (Γ.monomial v) = n + 1) : W.collapseForm Γ = 0 := by
  funext y
  by_cases hy : y ∈ (bif inA then P.aPart else P.aPartᶜ)
  · refine ContinuousAlternatingMap.ext fun w => (W.collapseForm_apply Γ hy w).trans
      (mul_eq_zero_of_right _ ?_)
    have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < V.coeffDegree (Γ.monomial v) := by
      rw [finrank_euclideanSpace_fin, h]
      exact n.lt_succ_self
    have h₀ : (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (V.coeff (Γ.monomial v)) y :
        EuclideanSpace ℝ (Fin n) [⋀^Fin (V.coeffDegree (Γ.monomial v))]→L[ℝ] ℝ) = 0 :=
      ContinuousAlternatingMap.eq_zero_of_finrank_lt hlt _
    have h₁ : ∀ u, (⟨V.coeffDegree (Γ.monomial v), 0⟩ : HomForm (CollapseSpace n k m)) ∈
        W.collapseFactors Γ y u := fun u =>
      List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_finRange v, by rw [h₀]; rfl⟩)
    exact (congrArg _ (funext fun u => wedgeValue_eq_zero_of_mem (h₁ u) _)).trans
      (MeasureTheory.integral_zero _ _)
  · exact if_neg hy

omit [Fintype ρ] in
/-- The product of the form zero with fields is zero. -/
theorem foldl_timesField_zero {s : Set P.N}
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (a : StateRing) (q : ℕ) :
    ∃ c p, l.foldl timesField (a, (⟨q, 0⟩ : SideForm n P.N s)) = (c, ⟨p, 0⟩) := by
  induction l generalizing a q with
  | nil => exact ⟨a, q, rfl⟩
  | cons x l ih =>
    obtain ⟨_ | ⟨inA, I, p⟩, α⟩ := x
    · exact ih a q
    · rw [List.foldl_cons, show timesField (a, (⟨q, 0⟩ : SideForm n P.N s))
          ⟨Sum.inr (inA, I, p), α⟩ =
        (a * koszulSign StateRing q (compositeDegree n inA I.1.length - p), ⟨q + p, 0⟩) from
          Prod.ext rfl (congrArg (Sigma.mk (q + p)) (Subtype.ext (funext fun y => ?_)))]
      · exact ih _ _
      · have h := Manifold.WedgeAlgebra.wedgeAt_smul_left (E := EuclideanSpace ℝ (Fin n)) (0 : ℝ)
          (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ)
          ((show sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) p from α).1 y)
        rwa [zero_smul, zero_smul] at h

/-- **Top forms do not contribute** to the boundary operator. -/
theorem perturbationOperator_eq_zero (h : ∀ t, V.coeffDegree t = n + 1)
    {F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n P.N ι ρ P.aPart deg) StateRing) :
    W.perturbationOperator V F = 0 := by
  have h₀ : ∀ k l, W.collapseTerm V k F l = 0 := fun k l => by
    refine Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · refine Finset.sum_eq_zero fun Γ _ => ?_
      have hΓ : W.sideForm Γ = ⟨Γ.formDegree, 0⟩ :=
        congrArg (Sigma.mk _) (Subtype.ext (collapseForm_eq_zero W Γ (v := 0) (h _)))
      obtain ⟨c, p, hc⟩ := foldl_timesField_zero s.1 1 Γ.formDegree
      rw [hΓ, hc, valueAtField_zero_of_smul (G := coordinateData P deg W.propagator)
        (fun i c v => hF.2.1 [] _ i c v), mul_zero, mul_zero]
    · rfl
  exact funext fun l => PowerSeries.ext fun K => by simp [ResidualSpace.perturbationOperator, h₀]

/-- **In quantum mechanics the boundary operator is zero.** -/
theorem boundaryOperator_eq_zero {P : PolarisedManifold 0} (W : ResidualSpace P)
    {V : BFLikeTheory 0 P.M (1 : ι → ℤ)} (h : ∀ t, V.coeffDegree t = 1)
    {F : List (compositeSpace 0 P.N ι ρ P.aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace 0 P.N ι ρ P.aPart deg) StateRing) :
    W.boundaryOperator V F = 0 := by
  rw [ResidualSpace.boundaryOperator, perturbationOperator_eq_zero W h hF, derivation_of_dim_zero,
    add_zero]
  exact funext fun l => mul_zero _

end Supplements.BVBFV
