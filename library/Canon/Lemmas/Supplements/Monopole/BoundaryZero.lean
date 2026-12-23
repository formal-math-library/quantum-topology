/-
A section of the basepoint bundle that is transverse to zero on a moduli space with boundary but
vanishes on the boundary, which has dimension one.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossPath
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Values
import Canon.Lemmas.MonopoleFloer.GaugeBlowUp
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# A zero on the boundary

On the flat torus the Dirac operator of the connection gives sections of the basepoint bundle.  One
of them vanishes at time zero of the path along an edge of the cube.  If the rate grows along the
edge, then this path is in the boundary of a moduli space of dimension two, and on this space the
section is transverse to zero.

## Main definition

* `Monopole.diracSection`: the section.

## Main results

* `Monopole.isBasepointSection_diracSection`: it is a section.
* `Monopole.diracSection_crossPath`: it vanishes at time zero of the path.
* `Monopole.isTransverseAt_diracSection`: it is transverse to zero there.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherTheory.TorusCube

noncomputable section

namespace Supplements.Monopole

/-- The section `⟨D φ, 1⟩ + i r ⟨φ, 1⟩` at the origin, with `D` the Dirac operator of the
connection. -/
def diracSection (c : BlownUp (FlatTorus 3)) : ℂ :=
  pairing 1 (diracOperator isLocalFrameOn_torus (torusFrame 0) c.form c.spinor 0) +
    Complex.I * (c.radius * valueSection 1 c)

/-- It is a section of the line bundle of the origin. -/
theorem isBasepointSection_diracSection :
    IsBasepointSection torusFrame (direction isLocalFrameOn_torus (torusFrame 0)) 0
      diracSection := by
  refine (isBasepointSection_direction_iff isLocalFrameOn_torus (torusFrame 0)).2
    ⟨fun c g hg hc => ?_, fun k F hF => ?_⟩
  · have h1 := (isBasepointSection_valueSection 1).apply_gauge hg hc
    have h2 := diracOperator_gauge (he := isLocalFrameOn_torus) (torusFrame_ne_zero 0)
      (by rw [direction_torus_eq]; exact contMDiff_const) hg hc 0
    have h3 (ψ : ℍ[ℝ]) : spinorSMul (direction isLocalFrameOn_torus (torusFrame 0) 0) (g 0) ψ =
        ψ * phase (g 0) := by
      simp [spinorSMul, direction_torus, phase, unitI]
    simp only [diracSection]
    rw [h1, h2, h3, pairing_mul_phase]
    simp only [BlownUp.gauge]
    ring
  · have h0 : ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓘(ℝ, Fin k → ℝ).prod (𝓡 3)) ∞
        fun x : Fin k → ℝ => (x, (0 : FlatTorus 3)) := contMDiff_id.prodMk contMDiff_const
    have h1 := (hF.1.1.comp h0).contDiff
    have h2 := (hF.1.2.comp h0).contDiff
    have h3 (i : Fin 3) := ((contMDiff_frameDeriv_family isLocalFrameOn_torus i
      (F := fun x => (F x).spinor) hF.1.2).comp h0).contDiff
    refine ((pairing 1).contDiff.comp ?_).add (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp hF.2).mul ((isBasepointSection_valueSection 1).2 k F hF)))
    simp only [diracOperator_torus]
    exact (ContDiff.sum fun i _ => contDiff_const.mul (h3 i)).neg.add
      ((((imQCLM.contDiff.comp h1).mul h2).mul contDiff_const).const_smul _)

/-- The value of the section at constant data. -/
theorem diracSection_cubePoint (x r : ℝ) :
    diracSection (cubePoint (Function.update 1 0 x) r 1) = ⟨-(x / 2), r⟩ := by
  rw [diracSection, diracOperator_torus, valueSection_eq, pairing_apply, pairing_apply]
  apply Complex.ext <;>
    simp [cubePoint, frameDeriv_fun_const, Quaternion.inner_def, unitI, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
  ring

/-- It vanishes at time zero of the path along the edge. -/
theorem diracSection_crossPath : diracSection (crossPath 1 0 1 0) = 0 := by
  rw [crossPath, crossForm_zero, diracSection_cubePoint]
  apply Complex.ext <;> simp

/-- The path moves in time and away from the boundary. -/
private theorem isCubeVariation_edge (A B : ℝ) :
    IsCubeVariation (Pi.single 0 4) 1 (fun t => Function.update 1 0 (crossForm t)) (fun _ => 0)
      (fun _ => 1) (fun t => Pi.single 0 (A * (flowUnstable t * flowStable t) ^ 2))
      (fun t => B * (flowUnstable t * flowStable t) ^ 2) fun _ => 0 where
  contDiff := by
    have h := (contDiff_flowUnstable.mul contDiff_flowStable).pow 2
    refine ⟨contDiff_pi.2 fun j => ?_, contDiff_const.mul h, contDiff_const⟩
    by_cases hj : j = 0
    · subst hj
      simpa using contDiff_const.mul h
    · simpa [Pi.single_eq_of_ne hj] using contDiff_const
  inner_eq_zero _ := inner_zero_right _
  hasDerivAt_form t j := by
    by_cases hj : j = 0
    · subst hj
      simp only [Pi.single_eq_same, Function.update_self]
      exact ((hasDerivAt_crossVelocity t).const_mul A).congr_deriv (by ring)
    · simpa [Pi.single_eq_of_ne hj] using hasDerivAt_const t (0 : ℝ)
  hasDerivAt_radius t := ((hasDerivAt_crossVelocity t).const_mul B).congr_deriv (by
    simp [unitI_mul_unitI]
    ring)
  hasDerivAt_spinor t := (hasDerivAt_const t 0).congr_deriv (by simp)

/-- **On the moduli space** the section is transverse to zero at the path. -/
theorem isTransverseAt_diracSection :
    IsTransverseAt isLocalFrameOn_torus (torusFrame 0) (cubePerturbation (Pi.single 0 4) 1)
      diracSection univ (crossPath 1 0 1) := by
  intro z
  set f : ℝ := (flowUnstable 0 * flowStable 0) ^ 2 with hf
  have hf0 : f ≠ 0 := (pow_pos (mul_pos (flowUnstable_pos 0) (flowStable_pos 0)) 2).ne'
  have hend {l : Filter ℝ} {P S c A B : ℝ} (hP : Tendsto flowUnstable l (𝓝 P))
      (hS : Tendsto flowStable l (𝓝 S)) (h : P * S = 0) (hc : Tendsto crossForm l (𝓝 c)) :
      HasOrbitEnd l (fun t => Function.update 1 0 (crossForm t)) (fun _ => 0) (fun _ => 1)
        (fun t => Pi.single 0 (A * (flowUnstable t * flowStable t) ^ 2))
        (fun t => B * (flowUnstable t * flowStable t) ^ 2) fun _ => 0 := by
    have h1 := (hP.mul hS).pow 2
    rw [h, zero_pow two_ne_zero] at h1
    refine ⟨_, 0, 1, 0, tendsto_update 1 0 hc, tendsto_const_nhds, tendsto_const_nhds, ?_,
      by simpa using h1.const_mul B, by simpa using tendsto_const_nhds⟩
    simpa [Pi.single, Function.update_eq_self_iff] using tendsto_update 0 0 (h1.const_mul A)
  obtain ⟨hd, h0⟩ := (isCubeVariation_edge (-(2 * z.re / f)) (z.im / f)).isDecaying
    (isCubePath_crossForm (s := -1) (fun _ => one_pow 2) norm_one (by simp [unitI_mul_unitI]))
    (hend tendsto_flow_atBot.1 tendsto_flow_atBot.2 (by simp) tendsto_crossForm.1)
    (hend tendsto_flow_atTop.1 tendsto_flow_atTop.2 (by simp) tendsto_crossForm.2)
  refine ⟨_, mem_univ _, hd, h0, ?_⟩
  have h1 (s : ℝ) : diracSection ((crossPath 1 0 1 0).move s (cubeTangent
      (Pi.single 0 (-(2 * z.re / f) * (flowUnstable 0 * flowStable 0) ^ 2))
      (z.im / f * (flowUnstable 0 * flowStable 0) ^ 2) 0)) = s * z := by
    rw [← hf, neg_mul, div_mul_cancel₀ _ hf0, div_mul_cancel₀ _ hf0]
    have h2 : (crossPath 1 0 1 0).move s (cubeTangent (Pi.single 0 (-(2 * z.re))) z.im 0) =
        cubePoint (Function.update 1 0 (-(2 * s * z.re))) (s * z.im) 1 := by
      refine BlownUp.ext (funext fun y => funext fun j => ?_) ?_ (funext fun y => ?_)
      · by_cases hj : j = 0
        · subst hj
          simp [crossPath, cubePoint, cubeTangent, BlownUp.move, crossForm_zero]
          ring
        · simp [crossPath, cubePoint, cubeTangent, BlownUp.move, hj]
      · simp [crossPath, cubePoint, cubeTangent, BlownUp.move]
      · simp [crossPath, cubePoint, cubeTangent, BlownUp.move]
    rw [h2, diracSection_cubePoint]
    apply Complex.ext
    · simp
      ring
    · simp
  rw [sectionDeriv, funext h1]
  simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const z).deriv

end Supplements.Monopole
