import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positive charts of the plane

Examples for curve systems: the standard orientation of the plane and positive product charts.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.Examples

/-- The plane. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The standardly oriented plane. -/
noncomputable abbrev plane : ManifoldOrientation (𝓡 2) E2 := standardOrientation 2

/-- Product of two increasing homeomorphisms between open subsets of the line. -/
noncomputable def boxChart (f g : OpenPartialHomeomorph ℝ ℝ) : OpenPartialHomeomorph E2 E2 where
  toFun v := !₂[f (v 0), g (v 1)]
  invFun v := !₂[f.symm (v 0), g.symm (v 1)]
  source := {v | v 0 ∈ f.source ∧ v 1 ∈ g.source}
  target := {v | v 0 ∈ f.target ∧ v 1 ∈ g.target}
  map_source' v hv := by simpa using ⟨f.map_source hv.1, g.map_source hv.2⟩
  map_target' v hv := by simpa using ⟨f.map_target hv.1, g.map_target hv.2⟩
  left_inv' v hv := by ext i; fin_cases i <;> simp [f.left_inv hv.1, g.left_inv hv.2]
  right_inv' v hv := by ext i; fin_cases i <;> simp [f.right_inv hv.1, g.right_inv hv.2]
  open_source := (f.open_source.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (g.open_source.preimage (PiLp.continuous_apply 2 _ 1))
  open_target := (f.open_target.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (g.open_target.preimage (PiLp.continuous_apply 2 _ 1))
  continuousOn_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact f.continuousOn.comp (PiLp.continuous_apply 2 _ 0).continuousOn fun v hv => hv.1
    · exact g.continuousOn.comp (PiLp.continuous_apply 2 _ 1).continuousOn fun v hv => hv.2
  continuousOn_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact f.continuousOn_symm.comp (PiLp.continuous_apply 2 _ 0).continuousOn fun v hv => hv.1
    · exact g.continuousOn_symm.comp (PiLp.continuous_apply 2 _ 1).continuousOn fun v hv => hv.2

theorem boxChart_apply (f g : OpenPartialHomeomorph ℝ ℝ) (v : E2) :
    boxChart f g v = !₂[f (v 0), g (v 1)] := rfl

theorem boxChart_symm_apply (f g : OpenPartialHomeomorph ℝ ℝ) (v : E2) :
    (boxChart f g).symm v = !₂[f.symm (v 0), g.symm (v 1)] := rfl

theorem contDiffOn_boxChart {f g : OpenPartialHomeomorph ℝ ℝ}
    (hf : ContDiffOn ℝ ∞ f f.source) (hg : ContDiffOn ℝ ∞ g g.source) :
    ContDiffOn ℝ ∞ (boxChart f g) (boxChart f g).source := by
  rw [contDiffOn_piLp]
  intro i
  fin_cases i
  · exact hf.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).contDiffOn fun v hv => hv.1
  · exact hg.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).contDiffOn fun v hv => hv.2

theorem boxChart_symm (f g : OpenPartialHomeomorph ℝ ℝ) :
    (boxChart f g).symm = boxChart f.symm g.symm := rfl

theorem isPositiveChart_boxChart {f g : OpenPartialHomeomorph ℝ ℝ}
    (hf : ContDiffOn ℝ ∞ f f.source) (hg : ContDiffOn ℝ ∞ g g.source)
    (hf' : ContDiffOn ℝ ∞ f.symm f.target) (hg' : ContDiffOn ℝ ∞ g.symm g.target)
    (hfd : ∀ t ∈ f.source, ∃ a, 0 < a ∧ HasDerivAt f a t)
    (hgd : ∀ t ∈ g.source, ∃ a, 0 < a ∧ HasDerivAt g a t) :
    IsPositiveChart plane (boxChart f g) := by
  refine ⟨?_, fun z hz => ?_⟩
  · refine (contDiffGroupoid ∞ (𝓡 2)).mem_maximalAtlas_of_mem_groupoid ?_
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using contDiffOn_boxChart hf hg
    · have h := contDiffOn_boxChart (f := f.symm) (g := g.symm) hf' hg'
      rw [← boxChart_symm] at h
      simpa [contDiffPregroupoid] using h
  · obtain ⟨a, ha, hfa⟩ := hfd _ hz.1
    obtain ⟨b, hb, hgb⟩ := hgd _ hz.2
    let D : E2 →L[ℝ] E2 :=
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi
          ![a • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0, b • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1])
    have hD : HasFDerivAt (boxChart f g) D z := by
      rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
      intro i
      fin_cases i
      · have h := hfa.comp_hasFDerivAt z (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z (0 : Fin 2))
        rw [hasFDerivWithinAt_univ]
        have hp : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : E2 →L[ℝ] ℝ).comp D =
            a • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 := by
          ext v; simp [D]
        exact h.congr_fderiv hp.symm
      · have h := hgb.comp_hasFDerivAt z (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z (1 : Fin 2))
        rw [hasFDerivWithinAt_univ]
        have hp : (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 : E2 →L[ℝ] ℝ).comp D =
            b • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 := by
          ext v; simp [D]
        exact h.congr_fderiv hp.symm
    have : differential (𝓡 2) (𝓡 2) (boxChart f g) z = D :=
      (mfderiv_eq_fderiv).trans hD.fderiv
    rw [this]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, D]
    positivity

end Canon.Floer.Heegaard.Examples
