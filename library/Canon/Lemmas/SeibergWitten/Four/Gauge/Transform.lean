/-
The image of a configuration under a gauge transformation in dimension four.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.SpincFour.Operator.Connection
import Canon.Lemmas.SeibergWitten.Four.GaugeRelation

/-!
# Gauge images of configurations

A smooth map `u` to the unit circle carries `(A, ψ)` to the configuration whose connection forms
are moved by `4 π` times the angular form `(1/2π) Im (conj u du)` and whose spinor is `conj u ψ`.
Every configuration gauge equivalent to `(A, ψ)` agrees with one of these on the open sets of the
frames.

## Main definitions and results

* `Manifold.SpincStructureFour.Configuration.gaugeTransform c u hu h1`: the image.
* `Manifold.SpincStructureFour.Configuration.gaugeEquivalent_gaugeTransform`.
* `Manifold.SpincStructureFour.Configuration.GaugeEquivalent.exists_gaugeTransform`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Twice the imaginary part of `u⁻¹ du` is `4 π` times the angular form of `u`. -/
theorem two_mul_im_inv_mul_mfderiv {u : M → ℂ} {x : M} (h1 : ‖u x‖ = 1)
    (v : TangentSpace (𝓡 4) x) :
    2 * ((u x)⁻¹ * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im =
      4 * Real.pi * angularForm (𝓡 4) u x ![v] := by
  have hinv : (u x)⁻¹ = conj (u x) :=
    (Complex.inv_def _).trans (by rw [Complex.normSq_eq_norm_sq, h1]; simp)
  rw [hinv]
  show 2 * (conj (u x) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im =
    4 * Real.pi * ((2 * Real.pi)⁻¹ * (conj (u x) * (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x v)).im)
  field_simp
  ring

/-- A smooth complex function times a smooth positive spinor is smooth. -/
theorem mem_plusSections_smul {f : M → ℂ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (ψ : S.plusSections) : (fun x => f x • ψ.1 x) ∈ S.plusSections := fun i => by
  have hsm : ContDiff ℝ ∞ fun p : ℂ × (Fin 2 → ℂ) => p.1 • p.2 := contDiff_fst.smul contDiff_snd
  exact (hsm.contMDiff.comp_contMDiffOn (hf.contMDiffOn.prodMk_space (ψ.2 i))).congr fun x _ => by
    simp [plusCoord, mulVec_smul]

/-- A smooth complex function times a smooth negative spinor is smooth. -/
theorem mem_minusSections_smul {f : M → ℂ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f)
    (ψ : S.minusSections) : (fun x => f x • ψ.1 x) ∈ S.minusSections := fun i => by
  have hsm : ContDiff ℝ ∞ fun p : ℂ × (Fin 2 → ℂ) => p.1 • p.2 := contDiff_fst.smul contDiff_snd
  exact (hsm.contMDiff.comp_contMDiffOn (hf.contMDiffOn.prodMk_space (ψ.2 i))).congr fun x _ => by
    simp [minusCoord, mulVec_smul]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The conjugate of a smooth complex function is smooth. -/
theorem contMDiff_conj_comp {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun x => conj (u x) :=
  Complex.conjCLE.contDiff.comp_contMDiff hu

namespace Configuration

variable (c : Configuration S) (u : M → ℂ) (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
  (h1 : ∀ x, ‖u x‖ = 1)

/-- The image `(A + 2 u⁻¹ du, u⁻¹ ψ)` of a configuration under the gauge transformation `u`. -/
def gaugeTransform : Configuration S where
  connection := c.connection.addForm (fun x => (4 * Real.pi) • angularForm (𝓡 4) u x)
    ((CircleLattice.smooth_closed_angularForm hu h1).1.const_smul (4 * Real.pi))
  spinor := ⟨fun x => conj (u x) • c.spinor.1 x,
    mem_plusSections_smul (contMDiff_conj_comp hu) c.spinor⟩

/-- The connection forms of the gauge image. -/
theorem gaugeTransform_form_apply (i : S.Index) (x : M) :
    (c.gaugeTransform u hu h1).connection.form i x =
      c.connection.form i x + (4 * Real.pi) • angularForm (𝓡 4) u x :=
  rfl

/-- The spinor of the gauge image. -/
theorem gaugeTransform_spinor_apply (x : M) :
    (c.gaugeTransform u hu h1).spinor.1 x = conj (u x) • c.spinor.1 x :=
  rfl

/-- The gauge image is gauge equivalent to the configuration. -/
theorem gaugeEquivalent_gaugeTransform : GaugeEquivalent c (c.gaugeTransform u hu h1) := by
  refine ⟨u, hu, h1, fun x => ?_, fun i x _ v => ?_⟩
  · rw [gaugeTransform_spinor_apply,
      show (u x)⁻¹ = conj (u x) from
        (Complex.inv_def _).trans (by rw [Complex.normSq_eq_norm_sq, h1]; simp)]
  · rw [two_mul_im_inv_mul_mfderiv (h1 x), gaugeTransform_form_apply]
    rfl

/-- Configurations with the same spinor and the same connection forms on the open sets of the
frames. -/
def Agree (c c' : Configuration S) : Prop :=
  c.spinor = c'.spinor ∧ ∀ i, ∀ x ∈ S.baseSet i, c.connection.form i x = c'.connection.form i x

variable {c} {c' : Configuration S}

/-- A configuration gauge equivalent to `c` agrees with a gauge image of `c`. -/
theorem GaugeEquivalent.exists_gaugeTransform (h : GaugeEquivalent c c') :
    ∃ (u : M → ℂ) (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) (h1 : ∀ x, ‖u x‖ = 1),
      Agree (c.gaugeTransform u hu h1) c' := by
  obtain ⟨u, hu, h1, hψ, hθ⟩ := h
  refine ⟨u, hu, h1, Subtype.ext (funext fun x => ?_), fun i x hx =>
    ContinuousAlternatingMap.ext_fin_one fun v => ?_⟩
  · rw [gaugeTransform_spinor_apply, hψ x,
      show (u x)⁻¹ = conj (u x) from
        (Complex.inv_def _).trans (by rw [Complex.normSq_eq_norm_sq, h1]; simp)]
  · rw [hθ i x hx v, two_mul_im_inv_mul_mfderiv (h1 x), gaugeTransform_form_apply]
    rfl

/-- Configurations that agree are gauge equivalent. -/
theorem Agree.gaugeEquivalent (h : Agree c c') : GaugeEquivalent c c' := by
  refine ⟨fun _ => 1, contMDiff_const, fun _ => norm_one, fun x => by simp [h.1],
    fun i x hx v => ?_⟩
  rw [h.2 i x hx, mfderiv_const]
  change _ = _ + 2 * ((1 : ℂ)⁻¹ * 0).im
  simp

end Configuration

end Manifold.SpincStructureFour
