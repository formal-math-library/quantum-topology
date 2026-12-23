/-
First lemmas: smooth coefficients of the linearised operator.
-/
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.Generic.Coefficients.Core.Basic
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra

/-!
# Smooth coefficients of the linearised operator: first lemmas
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

section Smooth

variable (he : IsLocalFrameOn I E ∞ e univ)

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
include hu in
/-- The value of the operator of the trivial configuration on a constant jet is smooth. -/
theorem contMDiff_linearizationSymbol_zero (J : V₈ × (Fin 3 → V₈)) :
    ContMDiff I 𝓘(ℝ, V₈) ∞ fun x => linearizationSymbol he u x 0 0 J := by
  have hn := contMDiff_direction he u hu.1 hu.2
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (direction he u x) := imQCLM.contMDiff.comp hn
  have hdn : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i fun y => imQ (direction he u y)) :=
    fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hq
  have hmul : ∀ {p q : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x * q x := fun hp hq' =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hp hq'
  have h0 : ∀ v : Fin 3 → ℝ, clifford v 0 = 0 := fun v => mul_zero _
  refine ContMDiff.prodMk_space ?_ (ContMDiff.prodMk_space (contMDiff_pi_space.2 fun k => ?_) ?_)
  · simp only [linearizationSpinor, dirac, spinorDeriv, clifford, spinorSMul, zero_mul, mul_zero,
      smul_zero, sub_zero, add_zero]
    refine ContMDiff.sum fun i _ => hmul contMDiff_const ?_
    refine ((ContMDiff.add (contMDiff_const (c := (J.2 i).1))
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        (hmul (contMDiff_spinCoeff (he := he) i) (contMDiff_const (c := J.1.1))))).sub
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
        (hmul (hmul (contMDiff_const (c := J.1.1)) (hdn i)) hq))).congr fun x => ?_
    simp
  · have hzero : ∀ x, (quadraticPolar (direction he u x) (0 : ℍ[ℝ]) J.1.1 (Pi.single k 1)).im = 0 :=
      fun x => by simp [quadraticPolar_im, h0, spinorInner, spinorSMul]
    simp only [linearizationForm, hzero]
    exact ((contMDiff_const.sub (contMDiff_const.sub (ContMDiff.sum fun m _ =>
      (contMDiff_structureFunction he _ _ m).mul contMDiff_const))).add contMDiff_const)
  · have hzero : ∀ x, (spinorInner (direction he u x) J.1.1 (0 : ℍ[ℝ])).im = 0 := fun x => by
      simp [spinorInner, spinorSMul]
    simp only [linearizationFunction, hzero, sub_zero]
    exact contMDiff_const.mul (ContMDiff.sum fun i _ =>
      contMDiff_const.add ((contMDiff_frameDivergence he i).mul contMDiff_const))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] in
include hu in
/-- The bilinear expression of the operator is smooth. -/
theorem contMDiff_linearizationCross_direction :
    ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] V₈) ∞ fun x => linearizationCross (direction he u x) := by
  refine contMDiff_clm_of_apply fun p => contMDiff_clm_of_apply fun q => ?_
  have hs : ContDiff ℝ ∞ fun n : Fin 3 → ℝ => linearizationCrossFun n p q := by
    have hq : ContDiff ℝ ∞ fun n : Fin 3 → ℝ => imQ n := imQCLM.contDiff
    have hre : ContDiff ℝ ∞ fun w : ℍ[ℝ] => w.re := by
      have h : ContDiff ℝ ∞ fun w : ℍ[ℝ] => innerSL ℝ (1 : ℍ[ℝ]) w :=
        (innerSL ℝ (1 : ℍ[ℝ])).contDiff
      simpa [Quaternion.inner_def] using h
    have hstar : ContDiff ℝ ∞ fun w : ℍ[ℝ] => star w := by
      have h : ContDiff ℝ ∞ fun w : ℍ[ℝ] => (2 * w.re) • (1 : ℍ[ℝ]) - w :=
        ((contDiff_const.mul hre).smul contDiff_const).sub contDiff_id
      convert h using 2 with w
      ext <;> simp
      ring
    simp only [linearizationCrossFun, quadraticPolar_im, spinorInner, spinorSMul, clifford]
    fun_prop
  exact (hs.comp_contMDiff (contMDiff_direction he u hu.1 hu.2)).congr fun x => rfl

end Smooth

end SeibergWitten
