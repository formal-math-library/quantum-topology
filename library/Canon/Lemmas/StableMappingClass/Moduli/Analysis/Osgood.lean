/-
Continuous maps which are complex differentiable off finitely many hyperplanes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CircleParameter
import Mathlib.GroupTheory.CosetCover

/-!
# Extending holomorphy across hyperplanes

A continuous map on an open set of a finite-dimensional complex space which is complex
differentiable off finitely many affine hyperplanes is complex differentiable. On a line
transversal to all of them the exceptional set is finite, so the value at a point is the Cauchy
integral over a circle of such a line, which avoids the hyperplanes and keeps avoiding them when
the point moves a little.

## Main results

* `StableMappingClass.Moduli.differentiableOn_of_continuousOn_diff_hyperplanes`
-/

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- Finitely many nonzero functionals are all nonzero on a common vector. -/
theorem exists_forall_apply_ne_zero {ι : Type*} [Finite ι] {l : ι → E →L[ℂ] ℂ}
    (hl : ∀ i, l i ≠ 0) : ∃ v, ∀ i, l i v ≠ 0 := by
  by_contra! h
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := fun i => (l i).ker)
    (eq_univ_of_forall fun v => mem_iUnion.2 ((h v).imp fun i hi => by simpa using hi))
  exact hl i (ContinuousLinearMap.ext fun v => by
    simpa using (hi ▸ Submodule.mem_top : v ∈ (l i).ker))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **A continuous map which is complex differentiable off finitely many affine hyperplanes is
complex differentiable.** -/
theorem differentiableOn_of_continuousOn_diff_hyperplanes {ι : Type*} [Finite ι] {f : E → F}
    {U : Set E} (l : ι → E →L[ℂ] ℂ) (c : ι → ℂ) (hl : ∀ i, l i ≠ 0) (hU : IsOpen U)
    (hc : ContinuousOn f U) (hd : DifferentiableOn ℂ f (U \ ⋃ i, {w | l i w = c i})) :
    DifferentiableOn ℂ f U := by
  intro x₀ hx₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.complete ℂ F
  set Z := ⋃ i, {w | l i w = c i}
  have hZ : IsClosed Z :=
    isClosed_iUnion_of_finite fun i => isClosed_eq (l i).continuous continuous_const
  have hUZ : IsOpen (U \ Z) := hU.sdiff hZ
  obtain ⟨v, hv⟩ := exists_forall_apply_ne_zero hl
  have hfin : ∀ x, {t : ℂ | x + t • v ∈ Z}.Finite := fun x => by
    refine (finite_range fun i => (c i - l i x) / l i v).subset fun t ht => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 ht
    refine ⟨i, ?_⟩
    simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hi
    rw [div_eq_iff (hv i)]
    linear_combination -hi
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
  have hb : 0 < r / 2 / (‖v‖ + 1) := by positivity
  obtain ⟨R, ⟨hR, hRb⟩, hRZ⟩ := ((Ioc_infinite hb).sdiff ((hfin x₀).image norm)).nonempty
  have hline : ∀ x ∈ ball x₀ (r / 2), ∀ t : ℂ, ‖t‖ ≤ R → x + t • v ∈ U := by
    intro x hx t ht
    refine hrU (mem_closedBall_iff_norm.2 ?_)
    rw [show x + t • v - x₀ = (x - x₀) + t • v by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h1 := mem_ball_iff_norm.1 hx
    have h2 : ‖t‖ * ‖v‖ ≤ r / 2 := by
      calc ‖t‖ * ‖v‖ ≤ r / 2 / (‖v‖ + 1) * (‖v‖ + 1) :=
            mul_le_mul (ht.trans hRb) (by linarith) (norm_nonneg _) hb.le
        _ = r / 2 := by field_simp
    linarith
  set W : Set (E × ℂ) := {p | p.2 ≠ 0} ∩ (fun p => p.1 + p.2 • v) ⁻¹' (U \ Z)
  have hW : IsOpen W :=
    (isOpen_ne_fun continuous_snd continuous_const).inter (hUZ.preimage (by fun_prop))
  have hΦ : DifferentiableOn ℂ (fun p : E × ℂ => p.2⁻¹ • f (p.1 + p.2 • v)) W :=
    DifferentiableOn.smul (DifferentiableOn.fun_inv (by fun_prop) fun p hp => hp.1)
      (hd.comp (by fun_prop) fun p hp => hp.2)
  have hcirc : ∀ t ∈ sphere (0 : ℂ) R, (x₀, t) ∈ W := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    exact ⟨norm_ne_zero_iff.1 (ht.trans_ne hR.ne'),
      hline x₀ (mem_ball_self (by positivity)) t ht.le, fun h => hRZ ⟨t, h, ht⟩⟩
  obtain ⟨L, key, -⟩ := hasFDerivAt_circleIntegral_param hW hΦ hR.le hcirc
  refine (key.differentiableAt.const_smul (2 * Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x₀ (half_pos hr)] with x hx
  have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable hR
    (f := fun t : ℂ => f (x + t • v)) (c := 0) (hfin x).countable
    (hc.comp (by fun_prop) fun t ht => hline x hx t (mem_closedBall_zero_iff.1 ht))
    fun t ht => by
      have hmem : x + t • v ∈ U \ Z := ⟨hline x hx t (mem_ball_zero_iff.1 ht.1).le, ht.2⟩
      exact ((hd _ hmem).differentiableAt (hUZ.mem_nhds hmem)).comp t (by fun_prop)
  simp only [sub_zero, zero_smul, add_zero] at h
  simp only [Pi.smul_apply]
  rw [h, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]

end StableMappingClass.Moduli
