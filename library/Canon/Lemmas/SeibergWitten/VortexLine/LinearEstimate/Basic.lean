/-
First lemmas: the linear estimate along a line.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.PlaneVortex.LowerBound
import Canon.Lemmas.SeibergWitten.VortexLine.Basic
import Canon.Lemmas.SeibergWitten.VortexLine.Family

/-!
# The linear estimate along a line: first lemmas
-/

open Complex MeasureTheory Metric Set SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {q α : ℂ → ℂ} {n : ℕ} {x y : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {R : ℝ}

section Parameters

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {x y : P → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- The components of a smooth family of pairs. -/
theorem contDiff_apply_family (hx : ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2) (i : Fin 2) :
    ContDiff ℝ ∞ fun p : P × ℂ => x p.1 p.2 i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hx

/-- Two smooth functions are a smooth family of pairs. -/
theorem contDiff_pair_family {f g : P × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => (!₂[f p, g p] : EuclideanSpace ℂ (Fin 2)) := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff).comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i <;> assumption

end Parameters

/-- The formal adjoint commutes with the derivative in the time. -/
theorem hasDerivAt_adjointLinearised (hy : ContDiff ℝ ∞ fun p : ℝ × ℂ => y p.1 p.2) (t : ℝ)
    (z : ℂ) : HasDerivAt (fun s => adjointLinearised κ q α (y s) z)
      (adjointLinearised κ q α (fun w => deriv (fun s => y s w) t) z) t := by
  have h := contDiff_apply_family hy
  have hd : ∀ i w, deriv (fun s => y s w i) t = deriv (fun s => y s w) t i := fun i w =>
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hy t w).differentiableAt.hasDerivAt |>.deriv
  have h0 := hasDerivAt_wirtinger (η := fun t z => y t z 0) (h 0) t z
  have h1 := hasDerivAt_wirtinger (η := fun t z => y t z 1) (h 1) t z
  have h2 : ∀ i, HasDerivAt (fun s => y s z i) (deriv (fun s => y s z) t i) t := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hy t z).differentiableAt.hasDerivAt
  simp only [hd] at h0 h1
  have h3 : HasDerivAt (fun s i => adjointLinearised κ q α (y s) z i)
      (fun i => adjointLinearised κ q α (fun w => deriv (fun s => y s w) t) z i) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (h0.2.const_mul 2).neg.add ((h2 1).const_mul _)
    · exact ((h1.1.const_mul 2).sub ((h2 1).const_mul _)).neg.sub ((h2 0).const_mul _)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.hasFDerivAt.comp_hasDerivAt t h3

/-- Near a point around which the pair is zero the operators give zero. -/
theorem linearised_of_eventuallyEq_zero {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}
    (hx : x =ᶠ[𝓝 z] 0) : linearised κ q α x z = 0 ∧ adjointLinearised κ q α x z = 0 := by
  have h : ∀ i, (fun w => x w i) =ᶠ[𝓝 z] fun _ => 0 := fun i => by
    filter_upwards [hx] with w hw
    rw [hw]
    rfl
  have h0 : wirtinger (fun _ => 0) z = 0 ∧ wirtingerBar (fun _ => 0) z = 0 := by
    simp [wirtinger, wirtingerBar]
  have h1 := fun i => wirtinger_congr (h i)
  have h2 : ∀ i, x z i = 0 := fun i => (h i).eq_of_nhds
  constructor <;> ext i <;> fin_cases i <;>
    simp [linearised, adjointLinearised, dbar, del, h1, h0, h2]

/-- The real derivative is bounded by the Wirtinger derivatives. -/
theorem norm_fderiv_sq_le (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ 2 * (‖wirtinger f z‖ ^ 2 + ‖wirtingerBar f z‖ ^ 2) := by
  have h1 : ‖fderiv ℝ f z‖ ≤ ‖wirtinger f z‖ + ‖wirtingerBar f z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_apply_eq]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, add_mul]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖wirtinger f z‖ - ‖wirtingerBar f z‖)]

end SeibergWitten.VortexLine
