/-
The terms of an admissible path of interactions.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Quantum.Lattice.Interaction
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Order.ProjIcc

/-!
# Paths of interactions

The terms of an admissible path, their derivatives and their images in a C⋆-algebra; extended
to all parameters by clamping to `[0, 1]`, they are bounded and continuous.

* `Quantum.Lattice.IsAdmissibleFamily`: bounded `C¹` paths of finite-range interactions.
* `Quantum.Lattice.clamp`: the retraction of the line onto `[0, 1]`.
* `Quantum.Lattice.IsAdmissibleFamily.hasDerivWithinAt`: differentiability of a term.
* `Quantum.SpectralFlow.generator_eq_smearedEvolution`: the generator as an averaged evolution.
-/

open Set MeasureTheory
open scoped CStarAlgebra

namespace Quantum.SpectralFlow

/-- The generator is the averaged evolution. -/
theorem generator_eq_smearedEvolution {A : Type*} [CStarAlgebra A] (W : ℝ → ℝ) (H H' : A) :
    generator W H H' = LatticeDynamics.smearedEvolution W H H' := by
  simp only [generator, LatticeDynamics.smearedEvolution, LatticeDynamics.heisenberg,
    Complex.coe_smul]

/-- The derivative of a propagator in the two notations. -/
theorem neg_I_smul_mul_eq_generatorField {A : Type*} [CStarAlgebra A] (D : ℝ → A) (t : ℝ)
    (x : A) : (-Complex.I) • (D t * x) = LatticeDynamics.generatorField D t x := by
  rw [LatticeDynamics.generatorField, neg_smul]

end Quantum.SpectralFlow

namespace Quantum.Lattice

/-- The retraction of the line onto the unit interval. -/
noncomputable def clamp (r : ℝ) : ℝ := projIcc 0 1 zero_le_one r

/-- The retraction takes values in the interval. -/
theorem clamp_mem (r : ℝ) : clamp r ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one r).2

/-- The retraction fixes the interval. -/
theorem clamp_of_mem {r : ℝ} (h : r ∈ Icc (0 : ℝ) 1) : clamp r = r := by
  rw [clamp, projIcc_of_mem _ h]

/-- The retraction is continuous. -/
theorem continuous_clamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The derivative in the parameter, taken inside `[0, 1]`, of a path of interactions, term by
term. -/
noncomputable def derivInteraction (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) (s : ℝ) (X : Finset V) :
    VolumeOp d X :=
  derivWithin (fun r => Φ r X) (Icc 0 1) s

/-- The standing hypotheses on a path of interactions: on `[0, 1]` every term is self-adjoint,
continuously differentiable in norm, zero when its set has two sites at distance more than `R`,
and bounded by `C` together with its derivative. -/
structure IsAdmissibleFamily (ρ : V → V → ℝ) (R C : ℝ)
    (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) : Prop where
  isSelfAdjoint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)
  eq_zero_of_lt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset V,
    (∃ x ∈ X, ∃ y ∈ X, R < ρ x y) → Φ s X = 0
  contDiffOn : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)
  norm_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖Φ s X‖ ≤ C
  norm_deriv_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, ‖derivInteraction Φ s X‖ ≤ C

namespace IsAdmissibleFamily

variable {ρ : V → V → ℝ} {R C : ℝ}
  {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}

/-- Each term is differentiable inside the interval with the derivative `derivInteraction`. -/
theorem hasDerivWithinAt (h : IsAdmissibleFamily ρ R C Φ) (X : Finset V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => Φ r X) (derivInteraction Φ s X) (Icc 0 1) s :=
  (((h.contDiffOn X).differentiableOn one_ne_zero) s hs).hasDerivWithinAt

/-- The derivatives are continuous. -/
theorem continuousOn_derivInteraction (h : IsAdmissibleFamily ρ R C Φ) (X : Finset V) :
    ContinuousOn (fun s => derivInteraction Φ s X) (Icc 0 1) :=
  (h.contDiffOn X).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- The derivatives are self-adjoint. -/
theorem isSelfAdjoint_derivInteraction (h : IsAdmissibleFamily ρ R C Φ) (X : Finset V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsSelfAdjoint (derivInteraction Φ s X) := by
  refine UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one s hs) ?_
    (h.hasDerivWithinAt X hs)
  refine (h.hasDerivWithinAt X hs).star.congr (fun r hr => ?_) ?_
  · exact ((h.isSelfAdjoint r hr X).star_eq).symm
  · exact ((h.isSelfAdjoint s hs X).star_eq).symm

/-- The derivatives vanish on the sets beyond the range. -/
theorem derivInteraction_eq_zero (h : IsAdmissibleFamily ρ R C Φ) {X : Finset V}
    (hX : ∃ x ∈ X, ∃ y ∈ X, R < ρ x y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivInteraction Φ s X = 0 := by
  refine UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc zero_lt_one s hs)
    (h.hasDerivWithinAt X hs) ?_
  exact (hasDerivWithinAt_const s _ (0 : VolumeOp d X)).congr
    (fun r hr => h.eq_zero_of_lt r hr X hX) (h.eq_zero_of_lt s hs X hX)

variable {A : Type*} [CStarAlgebra A] {X : Finset V} (f : VolumeOp d X →⋆ₐ[ℂ] A)

/-- The image of a term is a continuous function of the clamped parameter. -/
theorem continuous_map_clamp (h : IsAdmissibleFamily ρ R C Φ) :
    Continuous fun r => f (Φ (clamp r) X) :=
  (map_continuous f).comp (((h.contDiffOn X).continuousOn).comp_continuous continuous_clamp
    clamp_mem)

/-- The image of a derivative is a continuous function of the clamped parameter. -/
theorem continuous_map_deriv_clamp (h : IsAdmissibleFamily ρ R C Φ) :
    Continuous fun r => f (derivInteraction Φ (clamp r) X) :=
  (map_continuous f).comp ((h.continuousOn_derivInteraction X).comp_continuous continuous_clamp
    clamp_mem)

/-- The images of the terms are bounded. -/
theorem norm_map_le (h : IsAdmissibleFamily ρ R C Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖f (Φ s X)‖ ≤ C :=
  (NonUnitalStarAlgHom.norm_apply_le f _).trans (h.norm_le s hs X)

/-- The images of the derivatives are bounded. -/
theorem norm_map_deriv_le (h : IsAdmissibleFamily ρ R C Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖f (derivInteraction Φ s X)‖ ≤ C :=
  (NonUnitalStarAlgHom.norm_apply_le f _).trans (h.norm_deriv_le s hs X)

/-- The image of a term is differentiable. -/
theorem hasDerivWithinAt_map (h : IsAdmissibleFamily ρ R C Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun r => f (Φ r X)) (f (derivInteraction Φ s X)) (Icc 0 1) s :=
  (({ f.toAlgHom.toLinearMap.restrictScalars ℝ with cont := map_continuous f } :
    VolumeOp d X →L[ℝ] A).hasFDerivAt).comp_hasDerivWithinAt s (h.hasDerivWithinAt X hs)

end IsAdmissibleFamily

end Quantum.Lattice
