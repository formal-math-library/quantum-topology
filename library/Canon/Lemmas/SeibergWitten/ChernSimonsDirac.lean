/-
The first variation of the Chern-Simons-Dirac functional in the frame model: the Seiberg-Witten
map is its gradient.
-/
import Canon.SeibergWitten.Monopole
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.Spinor
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Canon.Lemmas.SeibergWitten.DiracAdjoint
import Canon.Lemmas.SeibergWitten.ImaginaryMap
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac.Basic

/-!
# The first variation of the Chern-Simons-Dirac functional

In the frame model of `Canon/SeibergWitten/Monopole.lean` the perturbed Chern-Simons-Dirac
functional of a configuration `(ψ, A₀ + i a)` is one half of the integral of the density
`Re ⟨ψ, D_A ψ⟩ - ∑ k, a k * (F_A + F_{A₀} + 2 i η) (e (k+1), e (k+2)) / i`, the second term
being the three-form `(A - A₀) ∧ (F_A + F_{A₀} + 2 i η)` on the frame.

At every point the density is a cubic polynomial along a line `J + t K` of first-order jets,
and its derivative at `t = 0` is twice the scalar product of the Seiberg-Witten map at `J` with
the value of `K`, plus the divergence, for the volume of the frame, of the vector field with
components `X i = Re ⟨ψ, c(e i) φ⟩ + (a × b) i` in the frame: the sum over `i` of the derivative
of `X i` along `e i` and of `(div e i) X i` (`SeibergWitten.chernSimonsDiracDensity_add_smul`).
This uses the formal self-adjointness of the Dirac operator, where the term
`-(1/2) ψ (e i n) n` of the connection is symmetric because the direction `n` of the field has
constant length and the spin connection of the frame contributes the divergences of the frame
fields, the identity `Re ⟨ψ, (1/2) c(i b) ψ⟩ = ⟨q(ψ), i b⟩`, and the fact that the curvature of
the base gauge field does not depend on the one-form.

On a compact Hausdorff manifold without boundary the divergence integrates to zero, so for
continuously differentiable configurations the derivative of the functional along a line is the
integral of the scalar product of the Seiberg-Witten map with the direction of the line
(`SeibergWitten.hasDerivAt_integral_chernSimonsDiracDensity`), and a configuration at which all
these derivatives vanish solves the Seiberg-Witten equations
(`SeibergWitten.ae_seibergWittenAt_eq_zero_of_integral_configurationPairing_eq_zero`).

## Main definitions and results

* `Manifold.contMDiff_structureFunction`: the structure functions of a smooth frame are smooth.
* `SeibergWitten.chernSimonsDiracDensity`: the density of the functional at a jet.
* `SeibergWitten.configurationPairing`: the scalar product on pairs of a spinor and a one-form.
* `SeibergWitten.chernSimonsDiracDivergence`: the derivative part of the divergence term.
* `SeibergWitten.chernSimonsDiracDensity_add_smul`: the density along a line of jets.
* `SeibergWitten.integral_chernSimonsDiracDivergence`: the divergence term integrates to zero.
* `SeibergWitten.hasDerivAt_integral_chernSimonsDiracDensity`: the first variation on a compact
  manifold without boundary.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix

noncomputable section

namespace Manifold

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

end Structure

end Manifold

namespace SeibergWitten

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The density of the perturbed Chern-Simons-Dirac functional at the point `x`, as a function
of the first-order jet `J = ((ψ, a), (dψ, da))` of a configuration `(ψ, A₀ + i a)`:
`Re ⟨ψ, D_A ψ⟩ - ∑ k, a k * (F_A + F_{A₀} + 2 i η) (e (k+1), e (k+2)) / i`, where the sum is the
value on the frame of the three-form `(A - A₀) ∧ (F_A + F_{A₀} + 2 i η)`. -/
def chernSimonsDiracDensity (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  (spinorInner (direction he u x) J.1.1 (dirac he u x J.1.2 J.1.1 (fun i => (J.2 i).1))).re
    - ∑ k, J.1.2 k * (curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2)
        + curvature he u x 0 0 (k + 1) (k + 2) + 2 * η x ![e (k + 1) x, e (k + 2) x])

/-- The scalar product of two pairs of a spinor and a one-form, the second given by its
components in an orthonormal frame: `Re ⟨ψ, φ⟩ + ∑ k, a k * b k`. -/
def configurationPairing (v w : ℍ[ℝ] × (Fin 3 → ℝ)) : ℝ :=
  (v.1 * star w.1).re + v.2 ⬝ᵥ w.2

/-- The bilinear form `Re ⟨ψ, c(e i) φ⟩ + (a × b) i` on pairs of a spinor and a one-form: the
`i`-th component in the frame of the vector field whose divergence is the boundary term in the
first variation of the Chern-Simons-Dirac density. -/
def chernSimonsDiracBoundary (i : Fin 3) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) →ₗ[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w => (v.1 * star (imQ (Pi.single i 1) * w.1)).re
      + (v.2 (i + 1) * w.2 (i + 2) - v.2 (i + 2) * w.2 (i + 1)))
    (fun v v' w => by simp [add_mul]; ring)
    (fun c v w => by simp; ring)
    (fun v w w' => by simp [mul_add]; ring)
    (fun c v w => by simp; ring)

/-- The value of the boundary form. -/
theorem chernSimonsDiracBoundary_apply (i : Fin 3) (v w : ℍ[ℝ] × (Fin 3 → ℝ)) :
    chernSimonsDiracBoundary i v w = (v.1 * star (imQ (Pi.single i 1) * w.1)).re
      + (v.2 (i + 1) * w.2 (i + 2) - v.2 (i + 2) * w.2 (i + 1)) := rfl

/-- The derivative part of the divergence term in the first variation of the Chern-Simons-Dirac
density, on two first-order jets `J` and `K`: the sum over `i` of the derivative along `e i` of
the boundary form `SeibergWitten.chernSimonsDiracBoundary i` on the values of `J` and `K`, by the
product rule. -/
def chernSimonsDiracDivergence (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  ∑ i, (chernSimonsDiracBoundary i (J.2 i) K.1 + chernSimonsDiracBoundary i J.1 (K.2 i))

/-- The density for the perturbation `η` is the unperturbed density minus twice the value on the
frame of the three-form `a ∧ η`. -/
theorem chernSimonsDiracDensity_eq_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    chernSimonsDiracDensity he u η x J =
      chernSimonsDiracDensity he u 0 x J
        - 2 * ∑ k, J.1.2 k * η x ![e (k + 1) x, e (k + 2) x] := by
  simp only [chernSimonsDiracDensity, Fin.sum_univ_three]
  simp
  ring

/-- The scalar product with the perturbed Seiberg-Witten map is the one with the unperturbed map
minus the scalar product of the one-form with `∗η`. -/
theorem configurationPairing_seibergWittenAt_eq_sub (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (w : ℍ[ℝ] × (Fin 3 → ℝ)) :
    configurationPairing (seibergWittenAt he u η x J) w =
      configurationPairing (seibergWittenAt he u 0 x J) w
        - ∑ k, w.2 k * η x ![e (k + 1) x, e (k + 2) x] := by
  simp only [configurationPairing, seibergWittenAt, dotProduct, Fin.sum_univ_three]
  simp
  ring

/-- The structure functions of a frame are antisymmetric in the first two indices. -/
theorem structureFunction_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : Fin 3) (x : M) :
    structureFunction he i j k x = -structureFunction he j i k x := by
  unfold structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

/-- **The first variation of the Chern-Simons-Dirac density** at a point `x` of a manifold with
a frame.  Let the direction of `u` have the derivatives `dn i` along the frame at `x`,
orthogonal to the direction.  Along the line `J + t K` of first-order jets the density is a
cubic polynomial in `t`; its coefficient of `t` is twice the scalar product of the
Seiberg-Witten map at `J` with the value of `K`, plus the divergence of the vector field with
components `SeibergWitten.chernSimonsDiracBoundary i` on the values of `J` and `K`: the
derivative part `SeibergWitten.chernSimonsDiracDivergence` and the sum of the components times
the divergences of the frame fields.  The other coefficients are written through the values of
the density at `J`, `J + K` and `J - K`. -/
theorem chernSimonsDiracDensity_add_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (dn : Fin 3 → Fin 3 → ℝ)
    (hdq : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x = imQ (dn i))
    (hk : ∀ i, direction he u x ⬝ᵥ dn i = 0)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (t : ℝ) :
    chernSimonsDiracDensity he u η x (J + t • K) =
      chernSimonsDiracDensity he u η x J
        + t * (2 * configurationPairing (seibergWittenAt he u η x J) K.1
          + (chernSimonsDiracDivergence J K
            + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i J.1 K.1))
        + t ^ 2 * ((chernSimonsDiracDensity he u η x (J + K)
          + chernSimonsDiracDensity he u η x (J - K)) / 2 - chernSimonsDiracDensity he u η x J)
        + t ^ 3 * ((chernSimonsDiracDensity he u η x (J + K)
          - chernSimonsDiracDensity he u η x (J - K)) / 2
            - (2 * configurationPairing (seibergWittenAt he u η x J) K.1
              + (chernSimonsDiracDivergence J K
                + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i J.1 K.1))) := by
  set p := 2 * configurationPairing (seibergWittenAt he u η x J) K.1
    + (chernSimonsDiracDivergence J K
      + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i J.1 K.1) with hp
  suffices h : ∃ c₂ c₃ : ℝ, ∀ s : ℝ, chernSimonsDiracDensity he u η x (J + s • K) =
      chernSimonsDiracDensity he u η x J + s * p + s ^ 2 * c₂ + s ^ 3 * c₃ by
    obtain ⟨c₂, c₃, h⟩ := h
    have h1 := h 1
    have h2 := h (-1)
    rw [one_smul] at h1
    rw [neg_one_smul, ← sub_eq_add_neg] at h2
    rw [h t, h1, h2]
    ring
  obtain ⟨⟨ψ, a⟩, dJ⟩ := J
  obtain ⟨⟨φ, b⟩, dK⟩ := K
  set n := direction he u x with hn
  set dψ : Fin 3 → ℍ[ℝ] := fun i => (dJ i).1
  set dφ : Fin 3 → ℍ[ℝ] := fun i => (dK i).1
  set da : Fin 3 → Fin 3 → ℝ := fun i => (dJ i).2
  set db : Fin 3 → Fin 3 → ℝ := fun i => (dK i).2
  have hp' : p = (φ * star (dirac he u x a ψ dψ)).re + (ψ * star (dirac he u x a φ dφ)).re
      - (ψ * star (imQ b * (ψ * imQ n))).re / 2
      - ∑ k, (b k * (curvature he u x a da (k + 1) (k + 2) + curvature he u x 0 0 (k + 1) (k + 2)
          + 2 * η x ![e (k + 1) x, e (k + 2) x])
        + a k * (curvature he u x b db (k + 1) (k + 2)
          - curvature he u x 0 0 (k + 1) (k + 2))) := by
    have h1 := re_mul_star_dirac_sub he u x dn hdq hk a ψ φ dψ dφ
    have h2 := sum_mul_curvature_sub he u x a b da db
    have h3 := re_mul_star_imQ_mul n b ψ
    have h4 : (φ * star (dirac he u x a ψ dψ)).re = (dirac he u x a ψ dψ * star φ).re := by
      rw [← Quaternion.re_star, star_mul, star_star]
    rw [hp, h4, h3]
    simp only [configurationPairing, seibergWittenAt, chernSimonsDiracDivergence,
      chernSimonsDiracBoundary_apply, dotProduct, Fin.sum_univ_three] at h1 h2 ⊢
    linear_combination -h1 - h2
  have hd : ∀ s : ℝ, dirac he u x (a + s • b) (ψ + s • φ) (dψ + s • dφ) =
      dirac he u x a ψ dψ + s • dirac he u x a φ dφ
        - (s / 2) • (imQ b * (ψ * imQ n) + s • (imQ b * (φ * imQ n))) := fun s => by
    rw [dirac_add_smul_form, dirac_add, dirac_smul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm]
  refine ⟨(φ * star (dirac he u x a φ dφ)).re - (ψ * star (imQ b * (φ * imQ n))).re / 2
      - (φ * star (imQ b * (ψ * imQ n))).re / 2
      - ∑ k, b k * (curvature he u x b db (k + 1) (k + 2) - curvature he u x 0 0 (k + 1) (k + 2)),
    -(φ * star (imQ b * (φ * imQ n))).re / 2, fun s => ?_⟩
  have hs : chernSimonsDiracDensity he u η x (((ψ, a), dJ) + s • ((φ, b), dK)) =
      ((ψ + s • φ) * star (dirac he u x (a + s • b) (ψ + s • φ) (dψ + s • dφ))).re
        - ∑ k, (a k + s * b k) * (curvature he u x (a + s • b) (da + s • db) (k + 1) (k + 2)
          + curvature he u x 0 0 (k + 1) (k + 2) + 2 * η x ![e (k + 1) x, e (k + 2) x]) := rfl
  have h0 : chernSimonsDiracDensity he u η x ((ψ, a), dJ) =
      (ψ * star (dirac he u x a ψ dψ)).re
        - ∑ k, a k * (curvature he u x a da (k + 1) (k + 2)
          + curvature he u x 0 0 (k + 1) (k + 2) + 2 * η x ![e (k + 1) x, e (k + 2) x]) := rfl
  rw [hs, h0, hd, hp']
  simp only [curvature_add_smul_jet, Fin.sum_univ_three, star_add, star_sub, Quaternion.star_smul,
    add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, Quaternion.re_add,
    Quaternion.re_sub, Quaternion.re_smul, smul_eq_mul]
  ring

/-- The value of the continuous linear map `SeibergWitten.imQCLM`. -/
theorem imQCLM_apply (v : Fin 3 → ℝ) : imQCLM v = imQ v := rfl

/-- The imaginary quaternion of a vector depends continuously on the vector. -/
theorem continuous_imQ : Continuous imQ := imQCLM.continuous

/-- The spin connection of a smooth frame is continuous. -/
theorem continuous_spinCoeff [CompleteSpace E] (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) :
    Continuous (spinCoeff he i) := by
  have hc : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  have h : spinCoeff he i = fun x => imQ ![frameLeviCivitaCoeff he i 1 2 x,
      frameLeviCivitaCoeff he i 2 0 x, frameLeviCivitaCoeff he i 0 1 x] := rfl
  rw [h]
  refine continuous_imQ.comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp only [frameLeviCivitaCoeff] <;> fun_prop

/-- The derivative of the imaginary quaternion of a continuously differentiable direction is
the imaginary quaternion of the derivative of the direction. -/
theorem frameDeriv_imQ_direction_of_contMDiff (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u)) (i : Fin 3) (x : M) :
    frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) :=
  frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt one_ne_zero)

end Pointwise

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- On a manifold with a smooth frame, for a field with continuously differentiable direction,
the unperturbed Chern-Simons-Dirac density along a continuous field of jets is continuous. -/
theorem continuous_chernSimonsDiracDensity (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    {J : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))} (hJ : Continuous J) :
    Continuous fun x => chernSimonsDiracDensity he u 0 x (J x) := by
  have hn : Continuous (direction he u) := hdir.continuous
  have hdn : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hdir le_rfl
  have hs := continuous_spinCoeff he
  have hc : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  have hre : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
  have him := continuous_imQ
  simp only [chernSimonsDiracDensity, dirac, spinorDeriv, curvature,
    frameDeriv_imQ_direction_of_contMDiff he hdir, spinorInner, clifford, spinorSMul, dotProduct,
    cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
    ContinuousAlternatingMap.coe_zero]
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- On a manifold with a smooth frame, for a field with continuously differentiable direction,
the scalar product of the unperturbed Seiberg-Witten map along a continuous field of jets with a
continuous field of pairs is continuous. -/
theorem continuous_configurationPairing_seibergWittenAt (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    {J : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))} (hJ : Continuous J)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : Continuous w) :
    Continuous fun x => configurationPairing (seibergWittenAt he u 0 x (J x)) (w x) := by
  have hn : Continuous (direction he u) := hdir.continuous
  have hdn : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hdir le_rfl
  have hs := continuous_spinCoeff he
  have hc : ∀ i j k, Continuous (structureFunction he i j k) := fun i j k =>
    (contMDiff_structureFunction he i j k).continuous
  have hre : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
  have him := continuous_imQ
  simp only [configurationPairing, seibergWittenAt, dirac, spinorDeriv, curvature,
    frameDeriv_imQ_direction_of_contMDiff he hdir, quadratic, spinorInner, clifford,
    spinorSMul, dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Pi.zero_apply, ContinuousAlternatingMap.coe_zero]
  fun_prop

omit [BoundarylessManifold I M] in
/-- On a compact manifold with a smooth frame, for a field with continuously differentiable
direction and a perturbation with integrable components, the Chern-Simons-Dirac density along a
continuous field of jets is integrable for the volume of the frame. -/
theorem integrable_chernSimonsDiracDensity [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {J : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))} (hJ : Continuous J) :
    Integrable (fun x => chernSimonsDiracDensity he u η x (J x)) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 := (continuous_chernSimonsDiracDensity he hdir hJ).integrable_of_hasCompactSupport
    (μ := frameVolume e) (HasCompactSupport.of_compactSpace _)
  have hk : ∀ k, Integrable (fun x => (J x).1.2 k * η x ![e (k + 1) x, e (k + 2) x])
      (frameVolume e) := fun k => by
    have hc : Continuous fun x => (J x).1.2 k := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (hη k).bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun x => hC x (mem_univ x))
  refine (h0.sub ((((hk 0).add (hk 1)).add (hk 2)).const_mul 2)).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [chernSimonsDiracDensity_eq_sub _ u η, Fin.sum_univ_three]

omit [BoundarylessManifold I M] in
/-- On a compact manifold with a smooth frame, for a field with continuously differentiable
direction and a perturbation with integrable components, the scalar product of the
Seiberg-Witten map along a continuous field of jets with a continuous field of pairs is
integrable for the volume of the frame. -/
theorem integrable_configurationPairing_seibergWittenAt [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {J : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))} (hJ : Continuous J)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : Continuous w) :
    Integrable (fun x => configurationPairing (seibergWittenAt he u η x (J x)) (w x))
      (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h0 := (continuous_configurationPairing_seibergWittenAt he hdir hJ
    hw).integrable_of_hasCompactSupport (μ := frameVolume e) (HasCompactSupport.of_compactSpace _)
  have hk : ∀ k, Integrable (fun x => (w x).2 k * η x ![e (k + 1) x, e (k + 2) x])
      (frameVolume e) := fun k => by
    have hc : Continuous fun x => (w x).2 k := by fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact (hη k).bdd_mul hc.aestronglyMeasurable (ae_of_all _ fun x => hC x (mem_univ x))
  refine (h0.sub (((hk 0).add (hk 1)).add (hk 2))).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [configurationPairing_seibergWittenAt_eq_sub _ u η, Fin.sum_univ_three]

/-- On a compact Hausdorff manifold without boundary with a smooth frame, the divergence term of
two continuously differentiable pairs of a spinor and a one-form is integrable with integral
zero, by the divergence theorem for the frame. -/
theorem integral_chernSimonsDiracDivergence [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {f g : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 f)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 g) :
    Integrable (fun x => chernSimonsDiracDivergence
        (f x, fun i => frameDeriv e i f x) (g x, fun i => frameDeriv e i g x)
      + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (f x) (g x)) (frameVolume e) ∧
    ∫ x, (chernSimonsDiracDivergence (f x, fun i => frameDeriv e i f x)
        (g x, fun i => frameDeriv e i g x)
      + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (f x) (g x)) ∂frameVolume e
        = 0 := by
  set B : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun i =>
    (chernSimonsDiracBoundary i).toContinuousBilinearMap with hB
  have hh : ∀ i, ContMDiff I 𝓘(ℝ) 1 fun x => B i (f x) (g x) := fun i =>
    contMDiff_bilin (B i) hf hg
  have hd : ∀ i x, frameDeriv e i (fun y => B i (f y) (g y)) x =
      chernSimonsDiracBoundary i (frameDeriv e i f x) (g x)
        + chernSimonsDiracBoundary i (f x) (frameDeriv e i g x) := fun i x =>
    frameDeriv_fun_bilin e i (B i) (hf.mdifferentiableAt one_ne_zero)
      (hg.mdifferentiableAt one_ne_zero)
  have hi : ∀ i, Integrable (fun x => frameDeriv e i (fun y => B i (f y) (g y)) x
      + frameDivergence he i x • B i (f x) (g x)) (frameVolume e) := fun i =>
    integrable_frameDeriv_add_frameDivergence_smul he i (hh i)
      (HasCompactSupport.of_compactSpace _)
  have h0 : ∀ i, ∫ x, (frameDeriv e i (fun y => B i (f y) (g y)) x
      + frameDivergence he i x • B i (f x) (g x)) ∂frameVolume e = 0 := fun i =>
    integral_frameDeriv_add_frameDivergence_smul he i (hh i)
      (HasCompactSupport.of_compactSpace _)
  have hsum : (fun x => chernSimonsDiracDivergence (f x, fun i => frameDeriv e i f x)
      (g x, fun i => frameDeriv e i g x)
      + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (f x) (g x)) = fun x =>
        ∑ i : Fin 3, (frameDeriv e i (fun y => B i (f y) (g y)) x
          + frameDivergence he i x • B i (f x) (g x)) := by
    funext x
    simp only [chernSimonsDiracDivergence, hd, Finset.sum_add_distrib, smul_eq_mul]
    rfl
  rw [hsum]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => h0 i

/-- The derivative at `0` of the integral of a cubic polynomial in the parameter with integrable
coefficients is the integral of the coefficient of degree one. -/
theorem hasDerivAt_integral_cubic {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A0 A1 A2 A3 : α → ℝ} (h0 : Integrable A0 μ) (h1 : Integrable A1 μ) (h2 : Integrable A2 μ)
    (h3 : Integrable A3 μ) {F : ℝ → α → ℝ}
    (hF : ∀ t x, F t x = A0 x + t * A1 x + t ^ 2 * A2 x + t ^ 3 * A3 x) :
    HasDerivAt (fun t : ℝ => ∫ x, F t x ∂μ) (∫ x, A1 x ∂μ) 0 := by
  have e : ∀ t : ℝ, ∫ x, F t x ∂μ =
      ∫ x, A0 x ∂μ + t * ∫ x, A1 x ∂μ + t ^ 2 * ∫ x, A2 x ∂μ + t ^ 3 * ∫ x, A3 x ∂μ := by
    intro t
    have j1 : Integrable (fun x => A0 x + t * A1 x) μ := h0.add (h1.const_mul t)
    have j2 : Integrable (fun x => A0 x + t * A1 x + t ^ 2 * A2 x) μ :=
      j1.add (h2.const_mul (t ^ 2))
    simp_rw [hF]
    rw [integral_add j2 (h3.const_mul (t ^ 3)), integral_add j1 (h2.const_mul (t ^ 2)),
      integral_add h0 (h1.const_mul t), integral_const_mul, integral_const_mul,
      integral_const_mul]
  have h := (((hasDerivAt_const (0 : ℝ) (∫ x, A0 x ∂μ)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, A1 x ∂μ))).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (∫ x, A2 x ∂μ))).add
      (((hasDerivAt_id (0 : ℝ)).pow 3).mul_const (∫ x, A3 x ∂μ))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · exact (e t).trans (by simp)
  · simp

/-- **The first variation of the Chern-Simons-Dirac functional** on a compact Hausdorff manifold
without boundary with a smooth frame, for the spin-c structure of a field whose direction is
continuously differentiable, with derivatives orthogonal to it, and a perturbation with
integrable components.  For continuously differentiable pairs `f`, `g` of a spinor and a
one-form, the derivative at `t = 0` of one half of the integral of the density at the jet of
`f + t g` is the integral of the scalar product of the Seiberg-Witten map at the jet of `f` with
`g`. -/
theorem hasDerivAt_integral_chernSimonsDiracDensity [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    (hk : ∀ i x, direction he u x ⬝ᵥ frameDeriv e i (direction he u) x = 0)
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {f g : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 f)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) 1 g) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∫ x,
        chernSimonsDiracDensity he u η x
          ((f x, fun i => frameDeriv e i f x) + t • (g x, fun i => frameDeriv e i g x))
        ∂frameVolume e)
      (∫ x, configurationPairing (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x))
        (g x) ∂frameVolume e) 0 := by
  have hei : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
  have cJf : Continuous fun x => (f x, fun i => frameDeriv e i f x) :=
    hf.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv (hei i) hf le_rfl)
  have cJg : Continuous fun x => (g x, fun i => frameDeriv e i g x) :=
    hg.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv (hei i) hg le_rfl)
  have i0 := integrable_chernSimonsDiracDensity he hdir hη cJf
  have ip := integrable_chernSimonsDiracDensity he hdir hη (cJf.add cJg)
  have im := integrable_chernSimonsDiracDensity he hdir hη (cJf.sub cJg)
  have iP := integrable_configurationPairing_seibergWittenAt he hdir hη cJf hg.continuous
  obtain ⟨iV, hV⟩ := integral_chernSimonsDiracDivergence he hf hg
  have i1 : Integrable (fun x => 2 * configurationPairing
      (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)) (g x)
      + (chernSimonsDiracDivergence (f x, fun i => frameDeriv e i f x)
          (g x, fun i => frameDeriv e i g x)
        + ∑ i, frameDivergence he i x * chernSimonsDiracBoundary i (f x) (g x)))
      (frameVolume e) := (iP.const_mul 2).add iV
  have i2 := ((ip.add im).div_const 2).sub i0
  have i3 := ((ip.sub im).div_const 2).sub i1
  have h := (hasDerivAt_integral_cubic i0 i1 i2 i3 (F := fun t x =>
    chernSimonsDiracDensity he u η x
      ((f x, fun i => frameDeriv e i f x) + t • (g x, fun i => frameDeriv e i g x)))
    fun t x => chernSimonsDiracDensity_add_smul he u η x
      (fun i => frameDeriv e i (direction he u) x)
      (fun i => frameDeriv_imQ_direction_of_contMDiff he hdir i x)
      (fun i => hk i x) (f x, fun i => frameDeriv e i f x)
      (g x, fun i => frameDeriv e i g x) t).const_mul (1 / 2 : ℝ)
  refine h.congr_deriv ?_
  rw [integral_add (iP.const_mul 2) iV, integral_const_mul, hV]
  ring

/-- The scalar product is homogeneous in its second argument. -/
theorem configurationPairing_smul (v w : ℍ[ℝ] × (Fin 3 → ℝ)) (c : ℝ) :
    configurationPairing v (c • w) = c * configurationPairing v w := by
  simp [configurationPairing, dotProduct, Fin.sum_univ_three]
  ring

/-- A pair of a spinor and a one-form which is orthogonal to the spinors `1`, `i`, `j`, `k` and to
the three basis one-forms is zero. -/
theorem eq_zero_of_configurationPairing_eq_zero {v : ℍ[ℝ] × (Fin 3 → ℝ)}
    (h1 : configurationPairing v (1, 0) = 0)
    (h2 : ∀ j, configurationPairing v (imQ (Pi.single j 1), 0) = 0)
    (h3 : ∀ k, configurationPairing v (0, Pi.single k 1) = 0) : v = 0 := by
  have hI := h2 0
  have hJ := h2 1
  have hK := h2 2
  simp [configurationPairing, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 hI hJ hK h3
  refine Prod.ext ?_ (funext fun k => ?_)
  · ext
    · simpa using h1
    · simpa using hI
    · simpa using hJ
    · simpa using hK
  · simpa using h3 k

omit [BoundarylessManifold I M] in
/-- **Critical points solve the equations.**  On a compact Hausdorff manifold with a smooth
frame, if the integral of the scalar product of the Seiberg-Witten map along a continuous field
of jets with every smooth pair of a spinor and a one-form vanishes, then the Seiberg-Witten map
vanishes almost everywhere along the field of jets. -/
theorem ae_seibergWittenAt_eq_zero_of_integral_configurationPairing_eq_zero [T2Space M]
    [CompactSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u))
    (hη : ∀ k, Integrable (fun x => η x ![e (k + 1) x, e (k + 2) x]) (frameVolume e))
    {J : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))} (hJ : Continuous J)
    (h : ∀ g : M → ℍ[ℝ] × (Fin 3 → ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ g →
      ∫ x, configurationPairing (seibergWittenAt he u η x (J x)) (g x) ∂frameVolume e = 0) :
    ∀ᵐ x ∂frameVolume e, seibergWittenAt he u η x (J x) = 0 := by
  have key : ∀ v : ℍ[ℝ] × (Fin 3 → ℝ), ∀ᵐ x ∂frameVolume e,
      configurationPairing (seibergWittenAt he u η x (J x)) v = 0 := by
    intro v
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (integrable_configurationPairing_seibergWittenAt he hdir hη hJ
        (continuous_const (y := v))).locallyIntegrable fun w hw _ => ?_
    have hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun x => w x • v :=
      hw.smul contMDiff_const
    rw [← h _ hg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [configurationPairing_smul, smul_eq_mul]
  have h1 := key (1, 0)
  have h2 : ∀ᵐ x ∂frameVolume e, ∀ j : Fin 3, configurationPairing
      (seibergWittenAt he u η x (J x)) (imQ (Pi.single j 1), 0) = 0 := ae_all_iff.2 fun j => key _
  have h3 : ∀ᵐ x ∂frameVolume e, ∀ k : Fin 3, configurationPairing
      (seibergWittenAt he u η x (J x)) (0, Pi.single k 1) = 0 := ae_all_iff.2 fun k => key _
  filter_upwards [h1, h2, h3] with x x1 x2 x3
  exact eq_zero_of_configurationPairing_eq_zero x1 x2 x3

end Integral

end SeibergWitten
