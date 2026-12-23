import Canon.Lemmas.WFoam.Structure.TreeSeriesExp

/-!
# The normal form of group-like series

A group-like series of arrow diagrams on strands is `e^b e^{u(D, α)}`: wheels below trees
(Bar-Natan–Dancso II, Section 4.5).

## Main results

* `WFoamB.StrandWords.isGroupLike_iff_exists_exp_wheelSum_mul_exp_upper`: the normal form.
-/

open GradedCompletion (component exp)

namespace WFoamB

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- `u` of nothing is nothing. -/
theorem upper_zero :
    ArrowAlgebra.upper (0 : KV.tder K n) (0 : Fin n → K) = 0 := by
  rw [← treeSeries_eq_upper]
  refine (congrArg treeSeries (funext fun j => ?_)).trans (map_zero treeSeries)
  simp

theorem component_zero_exp_upper (D : KV.tder K n) (α : Fin n → K) :
    component (ArrowAlgebra.degreePart K n) 0 (exp (ArrowAlgebra.upper D α)) = 1 :=
  GradedCompletion.component_zero_exp _

/-- The exponential of trees is group-like. -/
theorem isGroupLike_exp_upper (D : KV.tder K n) (α : Fin n → K) :
    IsGroupLike (exp (ArrowAlgebra.upper D α)) :=
  (isGroupLike_iff_exists_upper_wheelSum (component_zero_exp_upper D α)).2
    ⟨D, α, 0, by rw [map_zero, add_zero]⟩

/-- The exponential of wheels is group-like. -/
theorem isGroupLike_exp_wheelSum (b : KV.tr K (Fin n)) :
    IsGroupLike (exp (ArrowAlgebra.wheelsOfTr (K := K) b)) :=
  (isGroupLike_iff_exists_upper_wheelSum (GradedCompletion.component_zero_exp _)).2
    ⟨0, 0, b, by rw [upper_zero, zero_add]⟩

/-- A series with constant term one is group-like exactly when it is `e^b e^{u(D, α)}`. -/
theorem isGroupLike_iff_exists_exp_wheelSum_mul_exp_upper
    {X : GradedCompletion (ArrowAlgebra.degreePart K n)}
    (h1 : component (ArrowAlgebra.degreePart K n) 0 X = 1) :
    IsGroupLike X ↔ ∃ (D : KV.tder K n) (α : Fin n → K) (b : KV.tr K (Fin n)),
      X = exp (ArrowAlgebra.wheelsOfTr b) * exp (ArrowAlgebra.upper D α) := by
  constructor
  · intro h
    obtain ⟨D, α, b, rfl⟩ := (isGroupLike_iff_exists_upper_wheelSum h1).1 h
    obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
    rw [← treeSeries_eq_upper, exp_treeSeries_add_wheelSum (upper_series_mem_lie D α)]
    exact ⟨D, α, _, by rw [treeSeries_eq_upper]⟩
  · rintro ⟨D, α, b, rfl⟩
    exact (isGroupLike_exp_wheelSum b).mul (isGroupLike_exp_upper D α)

end StrandWords

end WFoamB
