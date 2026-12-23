/-
Curves in the slab and the tangent spaces of its boundary.
-/
import Canon.Lemmas.RibbonGraph.SlabManifold
import Canon.Manifold.PointsInward
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Curves in the slab

The velocity of a curve in the slab is the velocity of the curve in space, and a vector at a point
of the boundary is tangent to the boundary exactly when it is horizontal.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB

/-- A smooth curve of space that stays in the slab on `[0, 1]` is smooth there as a curve of the
slab. -/
theorem contMDiffOn_slabCurve {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, (c u).2.2 ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) slabModel ∞ (fun u => slabClamp (c u)) (Icc 0 1) :=
  contMDiffOn_slabClamp.comp (contMDiff_iff_contDiff.2 hc).contMDiffOn hh

/-- The velocity of a curve of the slab. -/
theorem mfderivWithin_slabCurve {c : ℝ → ℝ × ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, (c u).2.2 ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) slabModel (fun u => slabClamp (c u)) (Icc 0 1) u (1 : ℝ) =
      deriv c u := by
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) slabModel (fun u => slabClamp (c u)) (Icc 0 1) u :=
    ((contMDiffOn_slabCurve hc hh).mdifferentiableOn (by simp)) u hu
  rw [hd.mfderivWithin]
  have h1 : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) slabModel u fun u => slabClamp (c u))
      ((extChartAt 𝓘(ℝ, ℝ) u).symm ⁻¹' Icc 0 1 ∩ range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) u u) =
      fderivWithin ℝ c (Icc 0 1) u := by
    simp only [writtenInExtChartAt, mfld_simps]
    exact fderivWithin_congr (fun q hq => coe_slabClamp_of_mem (hh q hq))
      (coe_slabClamp_of_mem (hh u hu))
  rw [h1, (hc.differentiable (by simp) u).fderivWithin ((uniqueDiffOn_Icc zero_lt_one) u hu)]
  rfl

/-- A vector tangent to the boundary of the slab is horizontal. -/
theorem height_eq_zero_of_mem_boundaryTangentSpace {x : SlabSpace}
    {v : TangentSpace slabModel x} (hv : v ∈ Manifold.boundaryTangentSpace slabModel x) :
    (show ℝ × ℝ × ℝ from v).2.2 = 0 := by
  induction hv using Submodule.span_induction with
  | zero => rfl
  | add a b _ _ ha hb => exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
  | smul c a _ ha => exact (congrArg (c * ·) ha).trans (mul_zero c)
  | mem w hw =>
    obtain ⟨ε, hε, p, hp, hb, hp0, rfl⟩ := hw
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
    have hn : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h0
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) slabModel p 0 :=
      ((hp.mdifferentiableOn (by simp)) 0 h0).mdifferentiableAt hn
    have hq : DifferentiableAt ℝ (fun t => (p t : ℝ × ℝ × ℝ)) 0 := by
      have h := ((mdifferentiableAt_iff _ _).1 hd).2
      simp only [writtenInExtChartAt, mfld_simps] at h
      exact differentiableWithinAt_univ.1 h
    have he : mfderiv 𝓘(ℝ, ℝ) slabModel p 0 (1 : ℝ) =
        deriv (fun t => (p t : ℝ × ℝ × ℝ)) 0 := by
      rw [hd.mfderiv]
      simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
      rfl
    show (show ℝ × ℝ × ℝ from mfderiv 𝓘(ℝ, ℝ) slabModel p 0 (1 : ℝ)).2.2 = 0
    rw [he]
    have hh : HasDerivAt (fun t => (p t : ℝ × ℝ × ℝ).2.2)
        (deriv (fun t => (p t : ℝ × ℝ × ℝ)) 0).2.2 0 :=
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt 0 hq.hasDerivAt
    have hk : ∀ᶠ t in 𝓝 (0 : ℝ), (p t : ℝ × ℝ × ℝ).2.2 = (p 0 : ℝ × ℝ × ℝ).2.2 := by
      have hc := hh.continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)
      filter_upwards [hn, hc] with t ht htc
      have a := (mem_boundary_slab_iff _).1 (hb t ht)
      have b := (mem_boundary_slab_iff _).1 (hb 0 h0)
      rw [Real.dist_eq] at htc
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at htc ⊢ <;> norm_num at htc
    exact hh.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hk)

/-- A horizontal vector at a point of the boundary of the slab is tangent to the boundary. -/
theorem mem_boundaryTangentSpace_of_height_eq_zero {x : SlabSpace}
    (hx : x ∈ slabModel.boundary SlabSpace) {v : ℝ × ℝ × ℝ} (hv : v.2.2 = 0) :
    (v : TangentSpace slabModel x) ∈ Manifold.boundaryTangentSpace slabModel x := by
  have hline : ∀ t : ℝ, ((x : ℝ × ℝ × ℝ) + t • v).2.2 = (x : ℝ × ℝ × ℝ).2.2 := fun t => by
    simp [hv]
  have hmem : ∀ t : ℝ, ((x : ℝ × ℝ × ℝ) + t • v).2.2 ∈ Icc (0 : ℝ) 1 := fun t => by
    rw [hline]; exact x.2
  have hc : ContDiff ℝ ∞ fun t : ℝ => (x : ℝ × ℝ × ℝ) + t • v :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hp : ContMDiff 𝓘(ℝ, ℝ) slabModel ∞ fun t => slabClamp ((x : ℝ × ℝ × ℝ) + t • v) :=
    contMDiffOn_univ.1 (contMDiffOn_slabClamp.comp (contMDiff_iff_contDiff.2 hc).contMDiffOn
      fun t _ => hmem t)
  refine Submodule.subset_span ⟨1, one_pos, fun t => slabClamp ((x : ℝ × ℝ × ℝ) + t • v),
    hp.contMDiffOn, fun t _ => ?_, ?_, ?_⟩
  · rw [mem_boundary_slab_iff, coe_slabClamp_of_mem (hmem t), hline]
    exact (mem_boundary_slab_iff x).1 hx
  · simp [slabClamp_coe]
  · rw [((hp.mdifferentiable (by simp)) 0).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    have e : (slabModel ∘ fun t => slabClamp ((x : ℝ × ℝ × ℝ) + t • v)) =
        fun t : ℝ => (x : ℝ × ℝ × ℝ) + t • v := funext fun t => coe_slabClamp_of_mem (hmem t)
    refine (congrArg (fun F => fderiv ℝ F 0 (1 : ℝ)) e).trans ?_
    show deriv (fun t : ℝ => (x : ℝ × ℝ × ℝ) + t • v) 0 = v
    have hd : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    exact (hd.const_add (x : ℝ × ℝ × ℝ)).deriv.trans (one_smul ℝ v)

end RibbonGraphB
