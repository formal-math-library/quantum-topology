/-
Involutions of a Riemann surface of genus one.
-/
import Canon.Lemmas.ComplementaryLemmas.BranchedCover.PeriodMatrix
import Canon.Lemmas.FurtherTheory.GenusOne.Curves
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.PointedTorus
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Basic

/-!
# Involutions of a Riemann surface of genus one

A compact connected Riemann surface of genus one is a quotient of the plane.  A holomorphic
involution of it with a fixed point is, in the coordinate of the plane around this point, the
multiplication by `-1`, unless it is the identity.  So it changes the sign of the holomorphic
one-forms.

## Main results

* `TopologicalRecursion.exists_isTorusMap_neg`: the involution in the coordinate of the plane.
* `TopologicalRecursion.pullbackForm_eq_neg`: its effect on the holomorphic forms.
* `TopologicalRecursion.actsAsNeg_of_genus_eq_one`: its effect on their integrals.
-/

open Filter Set Function RiemannSurface StableMappingClass.Moduli FurtherTheory.GenusOne
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {κ : X → X}

/-- A holomorphic involution with a fixed point in the coordinate of the plane. -/
theorem exists_isTorusMap_neg (hg : Surface.genus X = 1) (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ)
    (h2 : Involutive κ) (hne : κ ≠ id) (h0 : ∃ q, κ q = q) :
    ∃ (τ : ℂ) (p : ℂ → X), IsTorusMap τ p ∧ ∀ z, κ (p z) = p (-z) := by
  obtain ⟨q, h0⟩ := h0
  obtain ⟨τ, -, p, rfl, hp⟩ := exists_isTorusMap_of_genus_eq_one hg q
  have hκ' := hκ.mdifferentiable (by simp)
  obtain ⟨c, -, hc⟩ := exists_mul_of_biholomorph hp hp ⟨h2.toPerm, hκ', hκ'⟩ h0
  replace hc (z : ℂ) : κ (p z) = p (c * z) := hc z
  have h1 : c * c = 1 := hp.eq_of_forall_apply_mul fun z => by
    rw [mul_assoc, ← hc, ← hc, h2, one_mul]
  rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
  · refine absurd (funext fun q => ?_) hne
    obtain ⟨z, rfl⟩ := hp.surjective q
    rw [hc, one_mul, id]
  · exact ⟨τ, p, hp, fun z => by rw [hc, neg_one_mul]⟩

/-- It changes the sign of the holomorphic forms. -/
theorem pullbackForm_eq_neg (hg : Surface.genus X = 1) (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ)
    (h2 : Involutive κ) (hne : κ ≠ id) (h0 : ∃ q, κ q = q) {η : X → ℂ} (hη : IsHolomorphicForm η)
    (q : X) : pullbackForm κ η q = -η q := by
  obtain ⟨τ, p, h, h3⟩ := exists_isTorusMap_neg hg hκ h2 hne h0
  obtain ⟨z, rfl⟩ := h.surjective q
  -- the form is a constant in the coordinate of the plane
  have hd : Differentiable ℂ fun w => η (p w) * speed p w := fun w =>
    (analyticAt_mul_speed h (hη (p w))).differentiableAt
  have hconst : η (p (-z)) * speed p (-z) = η (p z) * speed p z :=
    hd.apply_eq_apply_of_bounded (h.bounded_of_periodic hd.continuous fun z w hzw => by
      rw [hzw, speed_eq_of_eq h hzw]) _ _
  have h4 : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) (κ (p z)) ∘ κ ∘ (extChartAt 𝓘(ℂ) (p z)).symm)
      (extChartAt 𝓘(ℂ) (p z) (p z)) := by
    have := ((hκ (p z)).mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt
    rwa [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at this
  have h5 := h4.hasDerivAt.comp z (analyticAt_chart_comp h z).differentiableAt.hasDerivAt
  have h6 := (analyticAt_chart_comp h (-z)).differentiableAt.hasDerivAt.comp z (hasDerivAt_neg z)
  have h7 := h5.unique (h6.congr_of_eventuallyEq (by
    filter_upwards [h.mdifferentiable.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (p z)).open_source.mem_nhds (mem_chart_source ℂ (p z)))] with u hu
    have h8 : (extChartAt 𝓘(ℂ) (p z)).symm ((chartAt ℂ (p z)) (p u)) = p u :=
      (chartAt ℂ (p z)).left_inv hu
    simp only [comp_apply, h8, h3]
    rfl))
  refine mul_right_cancel₀ (speed_ne_zero h z) ?_
  rw [pullbackForm, mul_assoc, speed, h7, h3, ← speed, mul_neg_one, mul_neg, neg_mul, hconst]
  rfl

/-- **An involution with a fixed point acts as `-1`** on the holomorphic forms in genus one. -/
theorem actsAsNeg_of_genus_eq_one (hg : Surface.genus X = 1) (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ)
    (h2 : Involutive κ) (hne : κ ≠ id) (h0 : ∃ q, κ q = q) {g : ℕ} {η : Fin g → X → ℂ}
    (hη : ∀ i, IsHolomorphicForm (η i)) : ActsAsNeg η κ := fun i _ hc =>
  ComplementaryLemmas.BranchedCover.integralAlong_comp hκ
    (pullbackForm_eq_neg hg hκ h2 hne h0 (hη i)) hc

end TopologicalRecursion
