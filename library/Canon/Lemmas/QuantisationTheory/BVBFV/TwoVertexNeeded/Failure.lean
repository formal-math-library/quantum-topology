/-
An interaction in dimension one for which the modified master equation fails.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.BoundaryFaceSum
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Regular
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Face
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Hidden
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces
import Canon.QuantisationTheory.BVBFV.MasterEquation

/-!
# The condition on two vertices is needed in dimension one

On the interval with one end in each part and no residual fields, an interaction satisfies the
classical master equation, is unimodular and has no faces of three or more vertices, and the
boundary faces of its graphs are smooth.  All the same its state does not solve the modified
quantum master equation: in a graph with three edges between two vertices the face where they meet
is not cancelled.  So for `d = 1` the faces of two vertices are a condition of their own.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexNeeded.interiorFaceSum_ends_ne_zero`: the faces in the interior.
* `QuantisationTheory.BVBFV.TwoVertexNeeded.exists_not_solvesModifiedQME`: **the equation fails.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexNeeded

open _root_.BVBFV Manifold IntervalForms IntervalModel IntervalPropagator IntervalBoundary

/-- The choices of the constant monomial and one other are the only ones of form degree one. -/
theorem exists_choice : ∀ τ : Fin 2 → Option (Fin 2 × Fin 2),
    formDegree (τ 0) + formDegree (τ 1) = 1 →
      ∃ oz : Bool × Fin 2 × Fin 2, choice oz.1 oz.2 = τ := by
  decide +kernel

/-- Different orders and monomials are different choices. -/
theorem injective_choice : Function.Injective fun oz : Bool × Fin 2 × Fin 2 =>
    (choice oz.1 oz.2 : Fin 2 → Option (Fin 2 × Fin 2)) := by
  decide +kernel

/-- A graph has the form degree of its two coefficients. -/
theorem slotDegreeSum_ends {τ : Fin 2 → interaction.Monomial}
    {Γ : Insertion τ → Insertion τ ⊕ Fin ends.length} (hΓ : IsGraph interaction data τ ends Γ) :
    slotDegreeSum Γ (graphSlots interaction data τ ends Γ) =
      formDegree (τ 0) + formDegree (τ 1) := by
  have hins : ∀ h, insertionDegree (Γ h) = 0 := fun h => by
    rcases hh : Γ h with h' | a
    · rfl
    · exact absurd (hΓ.2.1 h a hh) (not_canBeLeaf h a)
  have hblock : ∀ b : Fin (boundaryCount data ends),
      slotDegree Γ (Sum.inl (Sum.inr b)) = 0 := fun b => by
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl <;> rfl
  simp only [slotDegreeSum, graphSlots, List.map_append, List.sum_append, List.map_map]
  rw [List.sum_eq_zero (l := List.map (_ ∘ fun b => Sum.inl (Sum.inr b)) _) (by simp [hblock]),
    List.sum_eq_zero (l := List.map (_ ∘ Sum.inr) _) (by simp [slotDegree, hins])]
  simp [List.finRange_succ, slotDegree]

open Classical in
/-- The summand of a graph among the faces in the interior. -/
def faceTerm (τ : Fin 2 → interaction.Monomial) : LaurentPolynomial ℂ :=
  ∑ Γ ∈ Finset.univ.filter (IsGraph interaction data τ ends),
    hbarMonomial ((-1) ^ (0 + 1) * Complex.I * graphConstant Γ *
      ∑ T : InteriorStratum 2, graphFaceValue Γ (Sum.inr T)) (graphExponent Γ + 1)

/-- Only the two orders of the constant monomial and one other contribute. -/
theorem faceTerm_eq_zero {τ : Fin 2 → interaction.Monomial}
    (h : ∀ oz : Bool × Fin 2 × Fin 2, choice oz.1 oz.2 ≠ τ) : faceTerm τ = 0 := by
  classical
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  have hdeg : slotDegreeSum Γ (graphSlots interaction data τ ends Γ) + 1 ≠
      2 * (0 + 1) + boundaryCount data ends * 0 := by
    rw [slotDegreeSum_ends (Finset.mem_filter.1 hΓ).2]
    intro e
    obtain ⟨oz, hoz⟩ := exists_choice τ (by omega)
    exact h oz hoz
  simp [graphFaceValue_of_degree_ne hdeg, hbarMonomial_zero]

/-- The one graph of a choice. -/
theorem faceTerm_choice (o : Bool) (z : Fin 2 × Fin 2) :
    faceTerm (choice o z) = hbarMonomial ((-1) ^ (0 + 1) * Complex.I *
      graphConstant (graph (choice o z)) *
        if z = (0, 0) then
          ((((graphSign (graph (choice o z)) * faceConstant : ℤˣ) : ℤ) : ℝ) * sideSign o : ℂ)
        else 0) (graphExponent (graph (choice o z)) + 1) := by
  classical
  have hgraphs : Finset.univ.filter (IsGraph interaction data (choice o z) ends) =
      {graph (choice o z)} := by
    ext Γ
    simp [isGraph_iff]
  rw [faceTerm, hgraphs, Finset.sum_singleton]
  have : Unique (InteriorStratum 2) := ⟨⟨pairStratum⟩, eq_pairStratum⟩
  rw [Fintype.sum_unique, graphFaceValue_interior]

/-- The constants of the two orders agree. -/
theorem graphConstant_choice (o : Bool) :
    graphConstant (graph (choice o (0, 0))) =
        Complex.I ^ 2 * (∏ b, blockConstant 0 (blockAt data ends b).1
          (blockAt data ends b).2.length) * ((-1) ^ (0 + 1) * Complex.I) ^ 8 ∧
      graphExponent (graph (choice o (0, 0))) =
        (8 : ℕ) - (2 : ℕ) - ∑ b, ((blockAt data ends b).2.length : ℤ) := by
  rw [graphConstant, graphExponent, edgeCount_graph]
  exact ⟨rfl, rfl⟩

open Classical in
/-- **The faces in the interior do not add up to zero.** -/
theorem interiorFaceSum_ends_ne_zero :
    interiorFaceSum interaction (G := data) 2 ends ≠ 0 := by
  have hsum : ∑ τ : Fin 2 → interaction.Monomial, faceTerm τ =
      ∑ oz : Bool × Fin 2 × Fin 2, faceTerm (choice oz.1 oz.2) :=
    (Fintype.sum_of_injective (fun oz : Bool × Fin 2 × Fin 2 => choice oz.1 oz.2) injective_choice
      _ _ (fun τ h => faceTerm_eq_zero fun oz e => h ⟨oz, e⟩) fun _ => rfl).symm
  have hz : ∀ o, ∑ z : Fin 2 × Fin 2, faceTerm (choice o z) = faceTerm (choice o (0, 0)) :=
    fun o => Fintype.sum_eq_single _ fun z hz => by
      rw [faceTerm_choice, if_neg hz, mul_zero, hbarMonomial_zero]
  intro h
  have h2 : ((2 : ℕ).factorial : ℂ)⁻¹ • ∑ τ : Fin 2 → interaction.Monomial, faceTerm τ = 0 := h
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool, hz, hz, faceTerm_choice, faceTerm_choice,
    if_pos rfl, if_pos rfl, (graphConstant_choice true).1, (graphConstant_choice true).2,
    (graphConstant_choice false).1, (graphConstant_choice false).2, graphSign_reversed] at h2
  simp only [hbarMonomial, ← add_mul, ← map_add, smul_eq_zero, mul_eq_zero] at h2
  rcases h2 with h2 | h2 | h2
  · simp [Nat.factorial] at h2
  · have hC : ∀ c : ℂ, LaurentPolynomial.C c = 0 → c = 0 := fun c hc =>
      (map_eq_zero_iff _ AddMonoidAlgebra.single_right_injective).1 hc
    have h3 := hC _ h2
    simp [sideSign, blockConstant, Finset.prod_eq_zero_iff, Units.val_mul, ← two_mul] at h3
  · exact (LaurentPolynomial.isUnit_T _).ne_zero h2

/-- The operator does not annihilate the state at the two composite fields. -/
theorem coeff_masterOperator_ends_ne_zero :
    PowerSeries.coeff 2 (masterOperator interaction data space.boundaryOrientation
      (feynmanState interaction data space.orientation space.boundaryOrientation) ends) ≠ 0 := by
  have hG : IsStokesGaugeData space data := isStokesGaugeData_gaugeData coordinates
  rw [coeff_masterOperator_feynmanState hG 2 ends
      (fun a => extDeriv_residualFieldForm_gaugeData a)
      (fun τ Γ hΓ hdeg =>
        configurationIntegral_differentialIntegrand_eq_sum_graphFaceValue hG hΓ hdeg),
    boundaryFaceSum_eq hG (isBoundaryAdapted_gaugeData coordinates) 2 ends]
  simpa [Finset.univ_eq_empty] using interiorFaceSum_ends_ne_zero

/-- **For `d = 1` the faces of two vertices are a condition of their own.**  The other hypotheses
of the theorem of the modified quantum master equation hold, with unimodularity as well, and the
equation fails. -/
theorem exists_not_solvesModifiedQME :
    ∃ (P : PolarisedManifold 0) (gf : GaugeFixing P) (c : ResidualBases gf)
      (V : Interaction 0 P.M (Fin 6)), V.SatisfiesCME ∧ V.IsUnimodular ∧
        ShortLoopsContributeZero V c.gaugeData ∧ FibresVanishBeyondTwo V c.gaugeData ∧
        ¬ SolvesModifiedQME V c
          (feynmanState V c.gaugeData P.orientation P.boundaryOrientation) := by
  refine ⟨space, mixedGauge, coordinates, interaction, satisfiesCME_interaction,
    isUnimodular_interaction,
    fun w x _ => mul_eq_zero_of_left (isUnimodular_interaction w x 0 _) _,
    fun j x hx τ Q _ q v => hiddenFaceIntegral_succ_eq_zero coeffAt_congr τ Q hx v, fun h => ?_⟩
  exact coeff_masterOperator_ends_ne_zero
    ((congrArg (PowerSeries.coeff 2) (h ends)).trans (map_zero _))

end QuantisationTheory.BVBFV.TwoVertexNeeded

end
