/-
Weakly periodic cohomology theories.
-/
import Canon.AlgebraicTopology.ComplexOriented.Periodic.Sanity
import Canon.Models.FurtherNotions.PeriodicCohomology.Point

/-!
# Weakly periodic theories

Periodic singular cohomology with coefficients in a ring `R` split by weights is weakly periodic if
`1` is a sum of products of elements of weights `-1` and `1`.  A weakly periodic theory `A` is
periodic if the module `A⁻²(pt)` over `A⁰(pt)` is free.

## Main results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.isWeaklyTwoPeriodic`.
* `ComplementaryLemmas.PeriodicCohomology.isPeriodic_of_free`.
-/

universe u

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

/-- If `1 ∈ R` is a sum of products of elements of weights `-1` and `1`, then `1 ∈ A⁰(pt)` is a sum
of products of elements of degrees `2` and `-2`. -/
theorem RingWeights.isWeaklyPeriodic {R : Type u} [CommRing R] (p : RingWeights R)
    (h : (1 : R) ∈
      AddSubgroup.closure {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a}) :
    p.theory.one (TopCat.of PUnit) ∈ AddSubgroup.closure {x | ∃ u v,
      p.theory.mul (TopCat.of PUnit) (by norm_num : (2 : ℤ) + -2 = 0) u v = x} := by
  have key (a : R) (ha : a ∈ AddSubgroup.closure
      {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a}) :
      ∃ x ∈ AddSubgroup.closure {x | ∃ u v, p.theory.mul (TopCat.of PUnit)
        (by norm_num : (2 : ℤ) + -2 = 0) u v = x}, p.coefficient 0 x = a := by
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨r, s, hr, hs, rfl⟩ := ha
      obtain ⟨u, hu⟩ := p.exists_coefficient (n := 2) (k := -1) (by norm_num) r hr
      obtain ⟨v, hv⟩ := p.exists_coefficient (n := -2) (k := 1) (by norm_num) s hs
      exact ⟨_, AddSubgroup.subset_closure ⟨u, v, rfl⟩,
        (p.coefficient_mul (by norm_num) u v).trans (congrArg₂ (· * ·) hu hv)⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨x + y, add_mem hx hy, map_add _ _ _⟩
    | neg a _ ha =>
      obtain ⟨x, hx, rfl⟩ := ha
      exact ⟨-x, neg_mem hx, map_neg _ _⟩
  obtain ⟨x, hx, h₁⟩ := key 1 h
  rwa [p.coefficient_injective 0 (h₁.trans p.coefficient_one.symm)] at hx

/-- Periodic singular cohomology is weakly periodic if `1` is a sum of products of elements of
weights `-1` and `1`. -/
theorem RingWeights.isWeaklyTwoPeriodic {R : Type u} [CommRing R] (p : RingWeights R)
    (h : (1 : R) ∈
      AddSubgroup.closure {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a}) :
    p.theory.IsWeaklyTwoPeriodic :=
  (MultiplicativeCohomologyTheory.isWeaklyTwoPeriodic_iff _).2 (p.isWeaklyPeriodic h)

/-- A weakly periodic theory `A` is periodic if the module `A⁻²(pt)` is free. -/
theorem isPeriodic_of_free {T : MultiplicativeCohomologyTheory.{u}} (h : T.IsWeaklyTwoPeriodic)
    (hF : Module.Free (T.coeff 0) (T.self.coeff (-2))) : T.IsPeriodic := by
  have := h.1
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1 hF
  obtain ⟨f, hf⟩ := h.2 2
  have key (t : T.self.coeff (-2) ⊗[T.coeff 0] T.self.coeff 2) :
      ∃ c, e.symm 1 ⊗ₜ[T.coeff 0] c = t := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, tmul_zero _ _⟩
    | tmul a b =>
      refine ⟨e a • b, ?_⟩
      rw [← smul_tmul, ← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    | add s t hs ht =>
      obtain ⟨c, rfl⟩ := hs
      obtain ⟨d, rfl⟩ := ht
      exact ⟨c + d, tmul_add _ _ _⟩
  obtain ⟨c, hc⟩ := key (f.symm (T.one _))
  have h₁ : T.mul _ (by norm_num : (-2 : ℤ) + 2 = 0) (e.symm 1) c = T.one _ :=
    (hf _ c).symm.trans ((congrArg f hc).trans (f.apply_symm_apply _))
  exact ⟨e.symm 1, c, h₁, (T.mul_comm _ _ _ c (e.symm 1)).trans
    ((T.negOnePow_smul_of_even ⟨-2, by norm_num⟩ _).trans h₁)⟩

end ComplementaryLemmas.PeriodicCohomology
