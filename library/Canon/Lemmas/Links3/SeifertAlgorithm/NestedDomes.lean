/-
Domes over two concentric circles.
-/
import Canon.Lemmas.Diagram.PlaneNested
import Canon.Lemmas.Links3.SeifertAlgorithm.Window

/-!
# Domes over two concentric circles

The circles of the diagram `Diagram.Example.nestedPlane` are capped by pieces of paraboloids, whose
tops may be placed at any heights above or below the plane.

## Main definition

* `Published3.NestedDomes.dome h l`: the cap of the `l`-th circle with its top at the height `h l`.
-/

namespace Published3.NestedDomes

open Set Diagram Diagram.Example
open Diagram.PlaneDiagram (lift)
open Published3.Window

/-- The cap of the circle of radius `l + 1` about the origin, a piece of a paraboloid with its top
at the height `h l`. -/
noncomputable def dome (h : Fin 2 → ℝ) (l : Fin 2) (z : Metric.closedBall (0 : ℂ) 1) :
    EuclideanSpace ℝ (Fin 3) :=
  lift (((l : ℝ) + 1) • !₂[(z : ℂ).re, (z : ℂ).im]) (h l * (1 - ‖(z : ℂ)‖ ^ 2))

variable {h : Fin 2 → ℝ}

/-- The caps are closed discs. -/
theorem isEmbedding_dome (l : Fin 2) : Topology.IsEmbedding (dome h l) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine (Continuous.isClosedEmbedding ?_ fun a b e => ?_).isEmbedding
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have e1 := smul_right_injective _ (by positivity : (l : ℝ) + 1 ≠ 0) (lift_inj.1 e).1
    exact Subtype.ext (Complex.ext (congrFun (congrArg WithLp.ofLp e1) 0)
      (congrFun (congrArg WithLp.ofLp e1) 1))

/-- The rim of a cap is the circle. -/
theorem dome_rim (l : Fin 2) :
    dome h l '' {z | ‖(z : ℂ)‖ = 1} = (fun q => lift q 0) '' range (nestedPlane l) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz : ‖(z : ℂ)‖ = 1 := hz
    have h0 : (z : ℂ) ≠ 0 := fun h0 => by simp [h0] at hz
    refine ⟨_, ⟨Complex.arg z, rfl⟩, lift_inj.2 ⟨?_, by rw [hz]; norm_num⟩⟩
    ext i
    fin_cases i <;> simp [nestedPlane, nestedCurve, roundCurve, hz, Complex.sin_arg,
      Complex.cos_arg h0]
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    have hn : ‖(⟨Real.cos t, Real.sin t⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    exact ⟨⟨_, mem_closedBall_zero_iff.2 hn.le⟩, hn, lift_inj.2 ⟨rfl, by rw [hn]; norm_num⟩⟩

/-- Two caps at different heights over each point are disjoint. -/
theorem pairwise_disjoint_dome
    (hh : ∀ r ∈ Icc (0 : ℝ) 1, h 0 * (1 - r ^ 2) ≠ h 1 * (1 - (r / 2) ^ 2)) :
    Pairwise fun k l => Disjoint (range (dome h k)) (range (dome h l)) := by
  have key : Disjoint (range (dome h 0)) (range (dome h 1)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, e⟩
    obtain ⟨e1, e2⟩ := lift_inj.1 e
    have h0 : (w : ℂ) = ((z : ℂ) / 2) := by
      have h1 := congrFun (congrArg WithLp.ofLp e1) 0
      have h2 := congrFun (congrArg WithLp.ofLp e1) 1
      apply Complex.ext <;> simp at h1 h2 ⊢ <;> linarith
    rw [h0, norm_div, Complex.norm_ofNat] at e2
    exact hh ‖(z : ℂ)‖ ⟨norm_nonneg _, mem_closedBall_zero_iff.1 z.2⟩ e2.symm
  intro k l hkl
  fin_cases k <;> fin_cases l
  exacts [absurd rfl hkl, key, key.symm, absurd rfl hkl]

end Published3.NestedDomes
