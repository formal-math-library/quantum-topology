/-
The disc times an interval and the solid torus, apart from two products.
-/
import Canon.Lemmas.Manifold3.ProductDiscExamples.Ends

/-!
# Balls and solid tori

The disc times an interval is contractible and the solid torus retracts onto its core.  So the
pants times an interval is neither of them, and the annulus times an interval, which is a solid
torus, is no ball.

## Main results

* `Manifold3.ProductDiscWitness.isEmpty_homeomorph_prism_pants`,
  `Manifold3.ProductDiscWitness.isEmpty_homeomorph_torus_pants`,
  `Manifold3.ProductDiscWitness.isEmpty_homeomorph_prism_annulus`.
-/

namespace Manifold3.ProductDiscWitness

open Set

/-- The closed disc shrunk to its centre. -/
noncomputable def shrinkDisc (p : unitInterval × Metric.closedBall (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), by
    have h := p.2.2
    rw [mem_closedBall_zero_iff] at h ⊢
    have := p.1.2.1; have := p.1.2.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) h⟩

theorem continuous_shrinkDisc : Continuous shrinkDisc :=
  Continuous.subtype_mk (by fun_prop) _

theorem shrinkDisc_zero (w : Metric.closedBall (0 : ℂ) 1) : shrinkDisc (0, w) = w :=
  Subtype.ext (by simp [shrinkDisc])

theorem shrinkDisc_one (w : Metric.closedBall (0 : ℂ) 1) :
    shrinkDisc (1, w) = ⟨0, by simp⟩ :=
  Subtype.ext (by simp [shrinkDisc])

/-- The interval shrunk to `0`. -/
def shrinkInterval (p : unitInterval × unitInterval) : unitInterval :=
  unitInterval.symm p.1 * p.2

/-- On a copy of the disc times the interval, the identity is homotopic to a constant. -/
theorem exists_homotopic_const {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Metric.closedBall (0 : ℂ) 1 × unitInterval) :
    ∃ x : X, (ContinuousMap.id X).Homotopic (ContinuousMap.const X x) :=
  ⟨e.symm (⟨0, by simp⟩, 0), ⟨{
    toFun := fun p => e.symm (shrinkDisc (p.1, (e p.2).1), shrinkInterval (p.1, (e p.2).2))
    continuous_toFun := e.symm.continuous.comp ((continuous_shrinkDisc.comp (by fun_prop)).prodMk
      ((show Continuous shrinkInterval by unfold shrinkInterval; fun_prop).comp (by fun_prop)))
    map_zero_left := fun x => by simp [shrinkDisc_zero, shrinkInterval]
    map_one_left := fun x => by simp [shrinkDisc_one, shrinkInterval] }⟩⟩

/-- On a copy of the solid torus, the identity factors through the circle up to homotopy. -/
theorem exists_factor_through_circle {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) :
    ∃ (p : C(X, Circle)) (j : C(Circle, X)), (ContinuousMap.id X).Homotopic (j.comp p) :=
  ⟨⟨fun x => (e x).2, by fun_prop⟩, ⟨fun z => e.symm (⟨0, by simp⟩, z), by fun_prop⟩, ⟨{
    toFun := fun p => e.symm (shrinkDisc (p.1, (e p.2).1), (e p.2).2)
    continuous_toFun := e.symm.continuous.comp ((continuous_shrinkDisc.comp (by fun_prop)).prodMk
      (by fun_prop))
    map_zero_left := fun x => by simp [shrinkDisc_zero]
    map_one_left := fun x => by simp [shrinkDisc_one] }⟩⟩

/-- The pants times an interval is no ball. -/
theorem isEmpty_homeomorph_prism_pants :
    IsEmpty (Pants ≃ₜ Metric.closedBall (0 : ℂ) 1 × unitInterval) :=
  ⟨fun e => by
    obtain ⟨x, hx⟩ := exists_homotopic_const e
    exact not_factor_through_circle 1 (ContinuousMap.const Circle x) hx⟩

/-- The pants times an interval is no solid torus. -/
theorem isEmpty_homeomorph_torus_pants :
    IsEmpty (Pants ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) :=
  ⟨fun e => by
    obtain ⟨p, j, h⟩ := exists_factor_through_circle e
    exact not_factor_through_circle p j h⟩

/-- The annulus times an interval is no ball. -/
theorem isEmpty_homeomorph_prism_annulus :
    IsEmpty ((Circle × unitInterval) × unitInterval ≃ₜ
      Metric.closedBall (0 : ℂ) 1 × unitInterval) :=
  ⟨fun e => by
    obtain ⟨x, hx⟩ := exists_homotopic_const e
    let p : C((Circle × unitInterval) × unitInterval, Circle) := ⟨fun q => q.1.1, by fun_prop⟩
    let j : C(Circle, (Circle × unitInterval) × unitInterval) :=
      ⟨fun z => ((z, 0), 0), by fun_prop⟩
    refine Circle.not_nullhomotopic_id ⟨x.1.1, ?_⟩
    exact ((ContinuousMap.Homotopic.refl p).comp hx).comp (ContinuousMap.Homotopic.refl j)⟩

/-- The annulus times an interval is a solid torus. -/
theorem exists_homeomorph_torus :
    Nonempty ((Circle × unitInterval) × unitInterval ≃ₜ
      Metric.closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨e⟩ := exists_homeomorph_square
  exact ⟨(Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.prodComm _ _).trans
    (e.symm.prodCongr (Homeomorph.refl _)))⟩

end Manifold3.ProductDiscWitness
