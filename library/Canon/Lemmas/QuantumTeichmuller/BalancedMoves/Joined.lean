import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Reduction

/-!
# Triangulations joined by common expansions

If the partition values of the fully balanced shapes of one triangulation are Laplace transforms of
a function, then so are those of all triangulations that are reached from it by steps to a
triangulation with a common expansion.  A 3-2 move between fully balanced shapes is such a step.

## Main definitions

* `OrderedTriangulation.HasCommonExpansion`: the steps.

## Main results

* `OrderedTriangulation.Shape.IsThreeTwoMove.hasCommonExpansion`
* `OrderedTriangulation.exists_partitionValue_of_eqvGen`
-/

noncomputable section

open Complex MeasureTheory Set Function
open QuantisationTheory.FiveTwo
open scoped Real

namespace QuantumTeichmuller.OrderedTriangulation

/-- The triangulations `X` and `Y` are reached by 3-2 moves from one triangulation `V`.  Some
reachable angles of `V` belong to angles of both, and some reachable angles of `X` with weights `2π`
and such angles of `Y` belong to the same angles of `V`, which need not be reachable. -/
def HasCommonExpansion (X Y : OrderedTriangulation) : Prop :=
  ∃ (V : OrderedTriangulation) (R : (V.Tet → Fin 3 → ℝ) → (X.Tet → Fin 3 → ℝ) → ℝ → Prop)
    (R' : (V.Tet → Fin 3 → ℝ) → (Y.Tet → Fin 3 → ℝ) → ℝ → Prop),
    V.IsReduction X R ∧ V.IsReduction Y R' ∧ (∃ w v u, V.IsReachable w ∧ R w v π ∧ R' w u π) ∧
      ∃ w v u, R w v π ∧ R' w u π ∧ X.IsReachableBalanced v ∧ Y.IsReachableBalanced u

variable {X Y : OrderedTriangulation} {J : ℝ → ℝ → ℂ}

theorem HasCommonExpansion.symm (h : X.HasCommonExpansion Y) : Y.HasCommonExpansion X := by
  obtain ⟨V, R, R', h, h', ⟨w, v, u, h1, h2, h3⟩, w', v', u', h4, h5, h6, h7⟩ := h
  exact ⟨V, R', R, h', h, ⟨w, u, v, h1, h3, h2⟩, w', u', v', h5, h4, h7, h6⟩

/-- A 3-2 move between fully balanced shapes is a step. -/
theorem Shape.IsThreeTwoMove.hasCommonExpansion {α : X.Shape} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMove β ℓ ℓ' B)
    (hα : α.IsFullyBalanced) : X.HasCommonExpansion Y := by
  obtain ⟨D, hD, hαβ⟩ := h.exists_areRelated
  exact ⟨X, _, _, .refl, .move D hD .refl,
    ⟨α.angle, α.angle, β.angle, α.isReachable, ⟨α.sum_angle, rfl⟩, β.sum_angle, α.angle,
      ⟨α.sum_angle, rfl⟩, hαβ⟩, α.angle, α.angle, β.angle, ⟨α.sum_angle, rfl⟩,
    ⟨β.sum_angle, α.angle, ⟨α.sum_angle, rfl⟩, hαβ⟩, hα.isReachableBalanced,
    (h.isFullyBalanced_iff.1 hα).isReachableBalanced⟩

/-- A step keeps the partition values. -/
theorem HasCommonExpansion.exists_isServed (h : X.HasCommonExpansion Y) (hJ : IsLaplaceKernel J)
    (hX : X.IsRigid ∧ X.IsClosed ∧ ∃ l P, X.IsServed J l P) :
    Y.IsRigid ∧ Y.IsClosed ∧ ∃ l P, Y.IsServed J l P := by
  obtain ⟨V, R, R', h, h', ⟨w, v, u, h1, h2, h3⟩, w', v', u', h4, h5, h6, h7⟩ := h
  obtain ⟨hX, hc, l, P, hs⟩ := hX
  obtain ⟨hY, hc'⟩ := h'.isRigid_isClosed_iff.1 (h.isRigid_isClosed_iff.2 ⟨hX, hc⟩)
  exact ⟨hY, hc', hs.of_isReduction hJ hY hc' h' h h1 h3 h2 h5 h4 h7.1 h6⟩

/-- So do chains of steps. -/
theorem isServed_iff_of_eqvGen (hJ : IsLaplaceKernel J)
    (h : Relation.EqvGen HasCommonExpansion X Y) :
    (X.IsRigid ∧ X.IsClosed ∧ ∃ l P, X.IsServed J l P) ↔
      (Y.IsRigid ∧ Y.IsClosed ∧ ∃ l P, Y.IsServed J l P) := by
  induction h with
  | rel _ _ h => exact ⟨h.exists_isServed hJ, h.symm.exists_isServed hJ⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The partition values in terms of `b`. -/
theorem IsServed.exists_partitionValue (hJ : IsLaplaceKernel J) (hX : X.IsRigid)
    {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ} {P : (X.Tet × Fin 3 → ℝ) → ℝ} (h : X.IsServed J l P) :
    ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
      X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
      ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
        let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
        ∀ α : X.Shape, α.IsFullyBalanced →
          Integrable (fun x : ℝ => J ħ x * Real.exp (-(x * l α.angle) / √ħ)) ∧
          α.HasPartitionValue b
            (exp (I * (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ) *
              ∫ x : ℝ, J ħ x * Real.exp (-(x * l α.angle) / √ħ)) := by
  by_cases hα : ∃ α : X.Shape, α.IsFullyBalanced
  swap
  · exact ⟨0, 0, fun _ _ _ _ _ => rfl, by simp, fun b _ _ α hα' => (hα ⟨α, hα'⟩).elim⟩
  obtain ⟨α, hα⟩ := hα
  obtain ⟨p, hp, hpe⟩ := h.degree
  refine ⟨l, p, h.isGaugeInvariant hJ hX hα, hp, fun b hb him => ?_⟩
  intro ħ α hα
  have hQ : 0 < (b + b⁻¹).re := by
    rw [add_re]
    exact add_pos hb (AndersenKashaev.inv_re_pos hb)
  have hbQ : b + b⁻¹ = ((b + b⁻¹).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine ⟨hJ.integrable _ _ hQ (h.value _ hα.isReachableBalanced).1, ?_⟩
  have key := h.hasPartitionValue hX hα hQ hbQ
  rw [laplaceAt_eq] at key
  have e : I * ((MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) : ℂ) / ((ħ : ℝ) : ℂ) =
      ((b + b⁻¹).re ^ 2 * P (uncurry α.angle) : ℝ) * I := by
    rw [← hpe, ofReal_inv, div_inv_eq_mul]
    simp only [uncurry_def]
    push_cast
    ring
  rw [e]
  exact key

/-- The function that gives the partition values of one triangulation gives those of all that are
joined to it by steps. -/
theorem exists_partitionValue_of_eqvGen (hJ : IsLaplaceKernel J) (hX : X.IsRigid) (hc : X.IsClosed)
    {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ} {P : (X.Tet × Fin 3 → ℝ) → ℝ} (h : X.IsServed J l P)
    (hXY : Relation.EqvGen HasCommonExpansion X Y) :
    ∃ (l : (Y.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (Y.Tet × Fin 3) ℝ),
      Y.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
      ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
        let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
        ∀ β : Y.Shape, β.IsFullyBalanced →
          Integrable (fun x : ℝ => J ħ x * Real.exp (-(x * l β.angle) / √ħ)) ∧
          β.HasPartitionValue b
            (exp (I * (MvPolynomial.eval (fun s => β.angle s.1 s.2) p : ℝ) / ħ) *
              ∫ x : ℝ, J ħ x * Real.exp (-(x * l β.angle) / √ħ)) := by
  obtain ⟨hY, -, l', P', h'⟩ := (isServed_iff_of_eqvGen hJ hXY).1 ⟨hX, hc, l, P, h⟩
  exact h'.exists_partitionValue hJ hY

end QuantumTeichmuller.OrderedTriangulation

end
