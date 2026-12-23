/-
Smooth functions that single out finitely many points of a manifold.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.OntoComp
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Cap functions

For finitely many points of a smooth manifold there is a smooth function to the unit interval that
vanishes at these points alone and has no other critical point below the value `1`.  Its sublevel
sets are unions of balls about the points.

## Main results

* `Manifold.exists_capFunction`.
-/

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A cap function for one point, equal to `1` outside a given neighbourhood. -/
private theorem exists_capFunction_of_mem {x₀ : M} {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ g : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∀ x, g x = 0 ↔ x = x₀) ∧ (∀ x ∉ U, g x = 1) ∧
      ∀ x, 0 < g x → g x < 1 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x ≠ 0 := by
  obtain ⟨i, hi, hinj, rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x₀
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1
    (hi.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀))
  let σ : EuclideanSpace ℝ (Fin n) → ℝ := fun v => Real.smoothTransition (‖v‖ ^ 2 / R ^ 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).div_const _)
  have hσ1 (v : EuclideanSpace ℝ (Fin n)) (hv : v ∉ closedBall 0 R) : σ v = 1 := by
    rw [mem_closedBall_zero_iff, not_le] at hv
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2
      (pow_le_pow_left₀ hR.le hv.le 2))
  let g : M → ℝ := extend i σ 1
  have hgi (v : EuclideanSpace ℝ (Fin n)) : g (i v) = σ v := hinj.extend_apply _ _ _
  have hg1 (x : M) (hx : x ∉ i '' closedBall 0 R) : g x = 1 := by
    by_cases h : ∃ v, i v = x
    · obtain ⟨v, rfl⟩ := h
      rw [hgi, hσ1 v fun hv => hx ⟨v, hv, rfl⟩]
    · exact extend_apply' _ _ _ h
  have hgs (v : EuclideanSpace ℝ (Fin n)) : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ g (i v) :=
    (hi v).contMDiffAt_comp_iff.1 (hσ.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall hgi))
  have hK : IsClosed (i '' closedBall 0 R) :=
    ((isCompact_closedBall 0 R).image hi.contMDiff.continuous).isClosed
  refine ⟨g, fun x => ?_, fun x => ?_, fun x => ⟨fun h => ?_, ?_⟩, fun x hx => ?_,
    fun x h0 h1 h => ?_⟩
  · by_cases hx : x ∈ i '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hx
      exact hgs v
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hg1)
  · by_cases hx : x ∈ i '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hx
      rw [hgi]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [hg1 x hx]
      exact ⟨zero_le_one, le_rfl⟩
  · by_cases hx : x ∈ i '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hx
      have h1 := Real.smoothTransition.zero_iff_nonpos.1 ((hgi v).symm.trans h)
      have h2 : ‖v‖ ^ 2 / R ^ 2 = 0 := h1.antisymm (by positivity)
      simp only [div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, norm_eq_zero, hR.ne', or_false] at h2
      rw [h2]
    · exact absurd ((hg1 x hx).symm.trans h) one_ne_zero
  · rintro rfl
    rw [hgi]
    simp [σ]
  · exact hg1 x fun ⟨v, hv, h⟩ => hx (h ▸ hRU hv)
  · by_cases hx : x ∈ i '' closedBall 0 R
    swap
    · exact h1.ne (hg1 x hx)
    obtain ⟨v, -, rfl⟩ := hx
    rw [hgi] at h0 h1
    have h2 : fderiv ℝ σ v = 0 := by
      rw [← mfderiv_eq_fderiv]
      exact (mfderiv_comp_eq_zero_iff (hi.contMDiff.mdifferentiable (by simp) v)
        ((hi v).mfderivToContinuousLinearEquiv (by simp)).surjective
        ((hgs v).mdifferentiableAt (by simp)) (Eventually.of_forall hgi)).2 h
    set c := ‖v‖ ^ 2 / R ^ 2 with hc
    have h3 : 0 < c := not_le.1 fun h => h0.ne' (Real.smoothTransition.zero_of_nonpos h)
    have h4 : c < 1 := not_le.1 fun h => h1.ne (Real.smoothTransition.one_of_one_le h)
    -- the function grows along the ray through the point
    have h5 : HasDerivAt (fun t : ℝ => σ (t • v)) 0 1 := by
      have h6 := (hσ.differentiable (by simp) ((1 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 1
        ((hasDerivAt_id (1 : ℝ)).smul_const v)
      rw [one_smul, h2] at h6
      exact h6
    have h7 : HasDerivAt (fun t : ℝ => Real.smoothTransition (t ^ 2 * c))
        (deriv Real.smoothTransition c * (2 * c)) 1 := by
      have h8 : HasDerivAt (fun t : ℝ => t ^ 2 * c) (2 * c) 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const c
      have h9 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (1 ^ 2 * c)
      simpa [comp_def] using h9.hasDerivAt.comp 1 h8
    refine (mul_pos (Real.deriv_smoothTransition_pos h3 h4) (by positivity)).ne
      (h5.unique (h7.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)))
    simp only [σ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc, mul_div_assoc]

/-- **Cap functions.**  A finite set of points of a manifold is the zero set of a smooth function
to the unit interval without other critical points below the value `1`. -/
theorem exists_capFunction {P : Set M} (hP : P.Finite) :
    ∃ d : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ d ∧ (∀ x, 0 ≤ d x ∧ d x ≤ 1) ∧
      (∀ x, d x = 0 ↔ x ∈ P) ∧ ∀ x ∉ P, d x = 1 ∨ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) d x ≠ 0 := by
  obtain ⟨U, hU, hd⟩ := hP.t2_separation
  choose g hg h01 h0 h1 hm using fun p => exists_capFunction_of_mem (n := n) (hU p).2 (hU p).1
  refine ⟨fun x => ∏ p ∈ hP.toFinset, g p x, ?_, fun x => ?_, fun x => ?_,
    fun x hx => or_iff_not_imp_left.2 fun hx1 => ?_⟩
  · exact contMDiff_finsetProd fun p _ => hg p
  · exact ⟨Finset.prod_nonneg fun p _ => (h01 p x).1,
      Finset.prod_le_one (fun p _ => (h01 p x).1) fun p _ => (h01 p x).2⟩
  · simp [Finset.prod_eq_zero_iff, h0]
  · obtain ⟨p, hp, hpx⟩ : ∃ p ∈ hP.toFinset, g p x ≠ 1 := by
      by_contra! h
      exact hx1 (Finset.prod_eq_one h)
    have hxU : x ∈ U p := not_imp_comm.1 (h1 p x) hpx
    have he : (fun x => ∏ p ∈ hP.toFinset, g p x) =ᶠ[𝓝 x] g p := by
      filter_upwards [(hU p).2.mem_nhds hxU] with y hy
      exact Finset.prod_eq_single_of_mem p hp fun q hq hqp => h1 q y fun hyq =>
        (hd (hP.mem_toFinset.1 hq) (hP.mem_toFinset.1 hp) hqp).le_bot ⟨hyq, hy⟩
    rw [he.mfderiv_eq]
    refine hm p x ((h01 p x).1.lt_of_ne' fun h => hx ?_) ((h01 p x).2.lt_of_ne hpx)
    exact (h0 p x).1 h ▸ hP.mem_toFinset.1 hp

end Manifold
