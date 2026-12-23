/-
Equivalence of states is reflexive.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Scaling

/-!
# Equivalence of states is reflexive

The path at rest is a change of data, so the identity is a conjugation of the boundary operator
into itself, and a closed state of bounded order is equivalent to itself, when the boundary
operator acts on the states of bounded order and raises order.

## Main results

* `QuantisationTheory.BVBFV.isConjugation_refl`: the path at rest is a conjugation.
* `QuantisationTheory.BVBFV.areEquivalentStates_refl`: a closed state is equivalent to itself.
-/

open scoped Manifold ContDiff Classical
open Set

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} [Fintype ι] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (V : Interaction n M ι) (G : GaugeData n M N)
  (oN : Manifold.Orientation (𝓡 n) N)

omit [Fintype ι] in
/-- The path at rest conjugates an operator that raises order into itself. -/
theorem isConjugation_refl {P : PolarisedManifold n} {ρ : Type} {deg : ρ → ℕ}
    {D : StateOperator P ι deg} (hD : RaisesOrder D) :
    IsConjugation (fun _ => D) (fun _ => 0) := by
  intro t
  intros
  refine ⟨?_, fun m F _ => ?_, hD, ?_, fun F l e => ?_⟩
  · first
      | exact Submodule.zero_mem _
      | exact ⟨[], by simp, by simp⟩
      | simp [IsGenerator]
  · simp [HasDegree]
  · simp [RaisesOrder]
  · have h : ((0 : LaurentSeries ℂ) - 0).coeff e = 0 := by simp
    refine (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (((D F).1 l).coeff e)).congr_deriv ?_
    simp only [mul_zero, zero_mul]
    exact h.symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The master operator kills zero, order by order. -/
theorem isFormalImage_masterOperator_zero :
    IsFormalImage (masterOperator V G oN)
      (0 : List (G.variables ι).Point → LaurentSeries ℂ) 0 := by
  intro l e
  have hdR : ∀ (l pre : List (G.variables ι).Point),
      boundaryDeRhamAux G (0 : List (G.variables ι).Point → StateRing) pre l = 0 := by
    intro l
    induction l with
    | nil => intro pre; rfl
    | cons x l ih => exact fun pre => (congrArg (_ + ·) (ih _)).trans (by simp)
  have hc : ∀ k l, collapseTerm V G oN k (0 : List (G.variables ι).Point → StateRing) l = 0 := by
    intro k l
    refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero
      fun τ _ => Finset.sum_eq_zero fun P _ => mul_eq_zero_of_right _ ?_
    rw [collapsedValue]
    split_ifs <;> simp
  have h0 : ∀ p : ℤ, orderPart (0 : List (G.variables ι).Point → LaurentSeries ℂ) p = 0 :=
    fun p => funext fun l => by simp [orderPart, constantCoefficient, hbarMonomial]
  have hz : ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2
      (masterOperator V G oN (orderPart (0 : List (G.variables ι).Point → LaurentSeries ℂ) p.1)
        l)).coeff e = 0 := fun p => by
    rw [h0]
    simp [masterOperator, boundaryOperator, residualLaplacian, boundaryDeRhamOperator, hdR,
      perturbativeBoundaryOperator, hc]
  exact ⟨Set.finite_empty.subset fun p hp => absurd (hz p) hp,
    (finsum_eq_zero_of_forall_eq_zero hz).symm⟩

/-- A closed state of bounded order is equivalent to itself, when the boundary operator acts on the
states of bounded order, as `D`, and raises order. Closed means killed by `ħ² Δ + D`. -/
theorem areEquivalentStates_refl {P : PolarisedManifold n} (T : BFLikeTheory n P.M 1)
    (W : ResidualSpace P)
    {ψ : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ}
    (hψ : ψ ∈ boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation)
    {D : StateOperator P ι W.deg} (hD : RaisesOrder D)
    (hDW : ∀ F : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation,
      IsFormalImage (W.boundaryOperator T) F.1 (D F).1)
    (hclosed : (HahnSeries.single 2 1 : LaurentSeries ℂ) • coordinateLaplacian ψ +
      (D ⟨ψ, hψ⟩).1 = 0) :
    AreEquivalentStates T W W ψ ψ := by
  have h0 : coordinateLaplacian
      (0 : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) = 0 :=
    funext fun l => by simp [coordinateLaplacian]
  refine ⟨fun _ => D, fun _ => 0, fun _ => ⟨ψ, hψ⟩, fun _ => 0, hDW, ?_⟩
  and_intros
  all_goals try first
    | with_reducible exact hDW
    | with_reducible exact isConjugation_refl hD
    | with_reducible rfl
  intro t ht
  simp [HasFunctionalDerivAt, HasDegree, hasDerivWithinAt_const]
  exact ⟨hclosed, fun l e =>
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) ((ψ l).coeff e)).congr_deriv (by simp [h0])⟩

end QuantisationTheory.BVBFV
