/-
Lemmas only: the properties of the model curves on their domains.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.SkeinCount.Walls.EllipticModel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The domains of the model curves

The model curves of a crossing used with boundary are, on their closed domains, each a proper holomorphic immersion which
carries the boundary of the domain to `ℝ³`.

## Main definitions

* `SkeinsOnBranes.IsModelDomain`: these properties.

## Main results

* `SkeinsOnBranes.isModelDomain_hyperbolicBranches`,
  `SkeinsOnBranes.isModelDomain_hyperbolicSmoothing`,
  `SkeinsOnBranes.isModelDomain_ellipticSmoothing`,
  `SkeinsOnBranes.isModelDomain_tangencyCurve`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Filter Topology Complex

noncomputable section

namespace SkeinsOnBranes

/-- On the closed domain `D` the map `f` is a proper holomorphic immersion which carries the
boundary to `ℝ³`. -/
structure IsModelDomain (D : Set ℂ) (f : ℂ → Fin 3 → ℂ) : Prop where
  isClosed : IsClosed D
  uniqueDiffOn : UniqueDiffOn ℝ D
  subset_closure_interior : D ⊆ closure (interior D)
  exists_hasDerivAt : ∀ z ∈ D, ∃ v, v ≠ 0 ∧ HasDerivAt f v z
  exists_norm_le : ∀ C : ℝ, ∃ R, ∀ z ∈ D, ‖f z‖ ≤ C → ‖z‖ ≤ R
  im_eq_zero : ∀ z ∈ D, z ∉ interior D → ∀ i, (f z i).im = 0

variable {D : Set ℂ} {f : ℂ → Fin 3 → ℂ}

/-- The model curve is continuous on its domain. -/
theorem IsModelDomain.continuousOn (h : IsModelDomain D f) : ContinuousOn f D := fun z hz =>
  let ⟨_, _, hv⟩ := h.exists_hasDerivAt z hz
  hv.continuousAt.continuousWithinAt

/-- The part of the domain over a compact set is compact. -/
theorem IsModelDomain.isCompact_inter (h : IsModelDomain D f) {K : Set (Fin 3 → ℂ)}
    (hK : IsCompact K) {S : Set ℂ} (hS : IsClosed S) : IsCompact (D ∩ S ∩ f ⁻¹' K) := by
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := h.exists_norm_le C
  exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((h.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed (h.isClosed.inter hS)
      hK.isClosed)
    fun z hz => mem_closedBall_zero_iff.2 (hR z hz.1.1 (hC _ hz.2))

/-- A curve in `ℂ³` has the derivative of its coordinates. -/
theorem hasDerivAt_vec {a b c : ℂ → ℂ} {a' b' c' z : ℂ} (ha : HasDerivAt a a' z)
    (hb : HasDerivAt b b' z) (hc : HasDerivAt c c' z) :
    HasDerivAt (fun w => ![a w, b w, c w]) ![a', b', c'] z :=
  hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa

/-- The interior of the closed upper half-plane. -/
theorem interior_upperPlane : interior upperPlane = {z | 0 < z.im} := by
  show interior (Complex.im ⁻¹' Ici 0) = _
  rw [Complex.interior_preimage_im, interior_Ici]
  rfl

/-- The interior of the strip. -/
theorem interior_hyperbolicDomain : interior hyperbolicDomain = {z | z.im ∈ Ioo 0 Real.pi} := by
  show interior (Complex.im ⁻¹' Icc 0 Real.pi) = _
  rw [Complex.interior_preimage_im, interior_Icc]
  rfl

/-- The interior of the outside of a disc. -/
theorem interior_ellipticDomain {r : ℝ} (hr : r ≠ 0) :
    interior (ellipticDomain r) = {w | r < ‖w‖} := by
  have h : ellipticDomain r = (ball (0 : ℂ) r)ᶜ := by
    ext w
    simp [ellipticDomain]
  rw [h, interior_compl, closure_ball 0 hr]
  ext w
  simp

/-- The outside of a disc has a unique differential at each of its points. -/
theorem uniqueDiffOn_ellipticDomain {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (ellipticDomain r) := by
  intro w hw
  have hw' : r ≤ ‖w‖ := hw
  rcases hw'.lt_or_eq with h | h
  · exact uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.1 (by
      rw [interior_ellipticDomain hr.ne']; exact h))
  · exact (uniqueDiffWithinAt_tangentHalfPlane hr h.symm).mono (tangentHalfPlane_subset hr h.symm)

/-- The branches of a hyperbolic crossing. -/
theorem isModelDomain_hyperbolicBranches (t : ℝ) (b : Bool) :
    IsModelDomain upperPlane (hyperbolicBranches t b) := by
  have hconv : Convex ℝ upperPlane := convex_halfSpace_ge Complex.imCLM.toLinearMap.isLinear 0
  have hne : (interior upperPlane).Nonempty := by
    rw [interior_upperPlane]; exact ⟨I, by simp⟩
  refine ⟨isClosed_le continuous_const Complex.continuous_im, uniqueDiffOn_convex hconv hne,
    (hconv.closure_interior_eq_closure_of_nonempty_interior hne).symm ▸ subset_closure, ?_,
    fun C => ⟨C, fun z _ h => ?_⟩, fun z hz hzi i => ?_⟩
  · intro z _
    cases b
    · exact ⟨![1, 0, 0], fun h => by simpa using congrFun h 0,
        hasDerivAt_vec (hasDerivAt_id z) (hasDerivAt_const z 0) (hasDerivAt_const z 0)⟩
    · exact ⟨![0, -1, 0], fun h => by simpa using congrFun h 1,
        hasDerivAt_vec (hasDerivAt_const z 0) (hasDerivAt_id z).neg (hasDerivAt_const z _)⟩
  · cases b
    · simpa [hyperbolicBranches] using (norm_le_pi_norm _ 0).trans h
    · simpa [hyperbolicBranches] using (norm_le_pi_norm _ 1).trans h
  · rw [interior_upperPlane] at hzi
    have : z.im = 0 := le_antisymm (not_lt.1 hzi) hz
    cases b <;> fin_cases i <;> simp [hyperbolicBranches, this]

/-- The smoothing of a hyperbolic crossing. -/
theorem isModelDomain_hyperbolicSmoothing {r : ℝ} (hr : 0 < r) :
    IsModelDomain hyperbolicDomain (hyperbolicSmoothing r) := by
  have hconv : Convex ℝ hyperbolicDomain :=
    (convex_Icc 0 Real.pi).linear_preimage Complex.imCLM.toLinearMap
  have hne : (interior hyperbolicDomain).Nonempty := by
    rw [interior_hyperbolicDomain]
    exact ⟨((Real.pi / 2 : ℝ) : ℂ) * I, by simp [Real.pi_pos]⟩
  refine ⟨isClosed_Icc.preimage Complex.continuous_im, uniqueDiffOn_convex hconv hne,
    (hconv.closure_interior_eq_closure_of_nonempty_interior hne).symm ▸ subset_closure, ?_,
    fun C => ⟨C / r + Real.pi, fun z hz h => ?_⟩, fun z hz hzi i => ?_⟩
  · intro z _
    refine ⟨![r * exp z, r * (exp (-z) * -1), 0], fun h => ?_, hasDerivAt_vec
      ((Complex.hasDerivAt_exp z).const_mul _) ((hasDerivAt_id z).neg.cexp.const_mul _)
      (hasDerivAt_const z 0)⟩
    simpa [hr.ne', exp_ne_zero] using congrFun h 0
  · have h0 : r * Real.exp z.re ≤ C := by
      simpa [hyperbolicSmoothing, norm_mul, Complex.norm_exp, abs_of_pos hr] using
        (norm_le_pi_norm _ 0).trans h
    have h1 : r * Real.exp (-z.re) ≤ C := by
      simpa [hyperbolicSmoothing, norm_mul, Complex.norm_exp, abs_of_pos hr] using
        (norm_le_pi_norm _ 1).trans h
    have hre : |z.re| ≤ C / r := by
      rw [le_div_iff₀ hr, mul_comm]
      rcases abs_cases z.re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
      · exact le_trans (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hr.le) h0
      · exact le_trans (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) hr.le) h1
    refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre ?_)
    rw [abs_of_nonneg hz.1]
    exact hz.2
  · rw [interior_hyperbolicDomain] at hzi
    have : z.im = 0 ∨ z.im = Real.pi := by
      rcases eq_or_lt_of_le (hz.1 : 0 ≤ z.im) with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le (hz.2 : z.im ≤ Real.pi) with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ hzi
    rcases this with h | h <;> fin_cases i <;> simp [hyperbolicSmoothing, exp_im, exp_re, h]

/-- The smoothing of an elliptic crossing. -/
theorem isModelDomain_ellipticSmoothing {r : ℝ} (hr : 0 < r) :
    IsModelDomain (ellipticDomain r) (ellipticSmoothing r) := by
  refine ⟨isClosed_le continuous_const continuous_norm, uniqueDiffOn_ellipticDomain hr,
    fun w hw => ?_, fun w hw => ?_, fun C => ⟨C, fun w _ h => ?_⟩, fun w hw hwi i => ?_⟩
  · rw [interior_ellipticDomain hr.ne']
    have ht : Tendsto (fun a : ℝ => a • w) (𝓝[>] 1) (𝓝 w) := by
      have : Continuous fun a : ℝ => a • w := continuous_id.smul continuous_const
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun a ha => ?_)
    show r < ‖a • w‖
    have ha : (1 : ℝ) < a := ha
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans ha)]
    have hw' : r ≤ ‖w‖ := hw
    have hw0 : 0 < ‖w‖ := hr.trans_le hw'
    nlinarith
  · have hw0 : w ≠ 0 := fun h => by
      have : r ≤ ‖w‖ := hw
      rw [h, norm_zero] at this
      linarith
    exact ⟨_, deriv_ellipticSmoothing_ne_zero, hasDerivAt_ellipticSmoothing hw0⟩
  · have h2 : (2 : ℂ) * w = ellipticSmoothing r w 0 + I * ellipticSmoothing r w 1 := by
      simp only [ellipticSmoothing, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (w - (r : ℂ) ^ 2 / w) * Complex.I_sq
    have hn : 2 * ‖w‖ ≤ C + C := by
      rw [show (2 : ℝ) = ‖(2 : ℂ)‖ by simp, ← norm_mul, h2]
      refine (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm _ 0).trans h) ?_)
      rw [norm_mul, norm_I, one_mul]
      exact (norm_le_pi_norm _ 1).trans h
    linarith
  · rw [interior_ellipticDomain hr.ne'] at hwi
    have hn : ‖w‖ = r := le_antisymm (not_lt.1 hwi) hw
    have hc := sq_div_eq_conj hr hn
    fin_cases i <;> simp [ellipticSmoothing, hc]

/-- The curves becoming tangent to the third axis. -/
theorem isModelDomain_tangencyCurve {e : ℝ} (he : e ≠ 0) (s : ℝ) :
    IsModelDomain upperPlane (tangencyCurve e s) := by
  obtain ⟨hclosed, hdiff, hclosure, -, -, -⟩ := isModelDomain_hyperbolicBranches 0 false
  refine ⟨hclosed, hdiff, hclosure, fun z _ => ?_, fun C => ⟨C / |e|, fun z _ h => ?_⟩,
    fun z hz hzi i => ?_⟩
  · exact ⟨_, fun h => he (by simpa using congrFun h 2), hasDerivAt_vec
      ((hasDerivAt_id z).pow 2) ((hasDerivAt_id z).mul (((hasDerivAt_id z).pow 2).add_const _))
      ((hasDerivAt_id z).const_mul (e : ℂ))⟩
  · have h2 : |e| * ‖z‖ ≤ C := by
      simpa [tangencyCurve, norm_mul] using (norm_le_pi_norm _ 2).trans h
    rw [le_div_iff₀ (abs_pos.2 he)]
    linarith
  · rw [interior_upperPlane] at hzi
    have : z.im = 0 := le_antisymm (not_lt.1 hzi) hz
    fin_cases i <;> simp [tangencyCurve, this, pow_two]

end SkeinsOnBranes

end
