/-
The values of a polar kernel along the fibres of a Berger metric.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.BergerFrame
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DevelopedForms

/-!
# A polar kernel along the fibres of a Berger metric

On a quotient of the three-sphere with a Berger metric, a polar kernel extends smoothly to angle
zero along the fibres `e^{iθ} x`, with a value that depends on the length of the fibres.

* `StatementNotions.Berger.exists_contDiffAt_fibre`.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Filter Gauge Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The circle as a combination of quaternions. -/
theorem coe_circle_eq (θ : ℝ) : (circle θ : ℍ[ℝ]) =
    Real.cos θ • (1 : ℍ[ℝ]) + Real.sin θ • imag (EuclideanSpace.single 0 1) := by
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle]

/-- The speed of the circle as a curve of quaternions. -/
theorem hasDerivAt_circle (θ : ℝ) : HasDerivAt (fun θ => (circle θ : ℍ[ℝ]))
    (imag (EuclideanSpace.single 0 1) * circle θ) θ := by
  rw [funext coe_circle_eq]
  refine (((Real.hasDerivAt_cos θ).smul_const (1 : ℍ[ℝ])).add
    ((Real.hasDerivAt_sin θ).smul_const (imag (EuclideanSpace.single 0 1)))).congr_deriv ?_
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;> simp [coe_circle]

/-- The circle is smooth. -/
theorem contMDiff_circle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ circle := by
  have h : ContDiff ℝ ∞ fun θ => (circle θ : ℍ[ℝ]) := by
    rw [funext coe_circle_eq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  exact h.contMDiff.codRestrict_sphere fun θ => (circle θ).2

/-- **The speed of the fibres.** -/
theorem mfderiv_circle_mul (x : S3) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => circle θ * x) 0 (1 : ℝ) =
      rightFrame (circle 0 * x) (EuclideanSpace.single 0 1) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun θ => circle θ * x :=
    contMDiff_circle.mul contMDiff_const
  refine ext_deriv ?_
  have h1 := Manifold.mvfderiv_comp_mfderiv (f := fun θ => circle θ * x)
    (mdifferentiableAt_coe (circle 0 * x)) ((hc 0).mdifferentiableAt (by simp))
  have h2 : mvfderiv 𝓘(ℝ, ℝ) ((Subtype.val : S3 → ℍ[ℝ]) ∘ fun θ => circle θ * x) 0 (1 : ℝ) =
      imag (EuclideanSpace.single 0 1) * (circle 0 * x : S3) := by
    have h3 := ((hasDerivAt_circle 0).mul_const (x : ℍ[ℝ])).hasFDerivAt
    exact (congrArg (fun T : ℝ →L[ℝ] ℍ[ℝ] => T 1) h3.hasMFDerivAt.mfderiv).trans
      ((one_smul ℝ _).trans (mul_assoc _ _ _))
  rw [deriv_rightFrame, ← h2, h1]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The two vectors of a pair of points of the sphere over which a kernel is read: the vector with
coordinates `a` at `x` and its image under left multiplication by `z` at `z x`. -/
def pairVector (π : S3 → M) (x z : S3) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a),
    mfderiv (𝓡 3) (𝓡 3) π (z * x) (rightFrame (z * x) (turn z a)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a map after a left translation, in the right-invariant frame. -/
theorem mfderiv_comp_mul_left {π : S3 → M} (hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π) (z x : S3)
    (a : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) (fun y => π (z * y)) x (rightFrame x a) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) π (z * x) (rightFrame (z * x) (turn z a)) := by
  rw [← mfderiv_mul_left_rightFrame]
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    T (rightFrame x a)) (mfderiv_comp x ((hπ (z * x)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := 𝓡 3) (n := ∞) (a := z) x).mdifferentiableAt (by simp)))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **A polar kernel along the fibres of a Berger metric**: on the images of two vectors it extends
smoothly to angle zero, where it is the diagonal part less the inner product times the curvature of
the frame. -/
theorem exists_contDiffAt_pairVector (hτ : IsOrthonormalFraming g o τ)
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
    {ρ' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
    (hL : IsPolarKernel Θ bilin τ hτ.smooth L ρ')
    {Γ : Subgroup S3} {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E} (hd : IsDevelopment Θ Γ ρ π σ)
    {t : ℝ} (ht : 0 < t)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (x : S3) (a b ξ ζ : EuclideanSpace ℝ (Fin 3)) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h 0 ∧
      h 0 = ρ' (σ x) ![mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a),
          mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x b)] ξ ζ -
        bilin ξ ζ * (Manifold3.KKT.anomalyConstant * Manifold.extDeriv (𝓡 3)
          (directionForm (isLocalFrameOn_bergerFrame ht) (EuclideanSpace.single 0 t)) x
          ![rightFrame x a, rightFrame x b]) ∧
      ∀ᶠ θ in 𝓝[>] 0, L (σ x) (σ (circle θ * x)) ![pairVector π x (circle θ) a,
        pairVector π x (circle θ) b] ξ ζ = h θ := by
  obtain ⟨U, ψ, hs, hxU, -, -, hψ⟩ := hd.exists_section x
  have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π := fun y => hd.isLocalDiffeomorph.contMDiff y
  have hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) π y).IsInvertible := fun y =>
    ⟨hd.derivEquiv y, rfl⟩
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => π (circle p.1 * p.2) :=
    hπ.comp ((contMDiff_circle.comp contMDiff_fst).mul contMDiff_snd)
  have hdet : ∀ y : S3, 0 < LinearMap.det ((turnEquiv y⁻¹).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := fun y =>
    (det_turn y⁻¹).symm ▸ one_pos
  have hrel : ∀ y a, mfderiv (𝓡 3) (𝓡 3) π y (bergerFrame ht y a) =
      τ (π y) (turnEquiv y⁻¹ a) := fun y a => by
    rw [hτπ, turnEquiv_apply, ← turn_mul, mul_inv_cancel, turn_one]
    rfl
  have hu : EuclideanSpace.single (0 : Fin 3) t ≠ 0 := by simp [ht.ne']
  have hspeed : ∀ y, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => π (circle θ * y)) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) = (mfderiv (𝓡 3) (𝓡 3) π y (bergerFrame ht y
        (EuclideanSpace.single 0 t)) : EuclideanSpace ℝ (Fin 3)) := fun y => by
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun θ => circle θ * y :=
      contMDiff_circle.mul contMDiff_const
    have h1 := mfderiv_comp (f := fun θ => circle θ * y) (0 : ℝ)
      ((hπ (circle 0 * y)).mdifferentiableAt (by simp)) ((hc 0).mdifferentiableAt (by simp))
    have h2 : bergerFrame ht y (EuclideanSpace.single 0 t) =
        rightFrame y (EuclideanSpace.single 0 1) :=
      congrArg (rightFrame y) (by ext i; fin_cases i <;> simp [shrinkEquiv, shrink, ht.ne'])
    have h3 : ∀ z : S3, z = y → (mfderiv (𝓡 3) (𝓡 3) π z
        (rightFrame z (EuclideanSpace.single 0 1)) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv (𝓡 3) (𝓡 3) π y (rightFrame y (EuclideanSpace.single 0 1)) := by
      rintro z rfl
      rfl
    rw [h2, ← h3 (circle 0 * y) (by rw [circle_zero, one_mul]), ← mfderiv_circle_mul]
    exact congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) h1
  obtain ⟨h, h1, h2, h3⟩ := exists_isotopy_value hτ hL hπ hinv (isLocalFrameOn_bergerFrame ht)
    hdet hrel hf (fun y => by rw [circle_zero, one_mul]) hu hspeed hs hxU ξ ζ
    (rightFrame x a) (rightFrame x b)
  refine ⟨h, h1, ?_, ?_⟩
  · rw [h3]
    show ρ' (σ (ψ (π x))) _ ξ ζ - _ = _
    rw [hψ.self_of_nhds]
  · have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun θ => circle θ * x :=
      contMDiff_circle.mul contMDiff_const
    have hlim : Tendsto (fun θ => circle θ * x) (𝓝[>] 0) (𝓝 x) := by
      have := hc.continuous.tendsto 0
      rw [circle_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [h2, hlim.eventually hψ] with θ hθ hθψ
    have hvec : ∀ a, pairVector π x (circle θ) a = (mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x a),
        mfderiv (𝓡 3) (𝓡 3) (fun y => π (circle θ * y)) x (rightFrame x a)) := fun a =>
      Prod.ext rfl (mfderiv_comp_mul_left hπ (circle θ) x a).symm
    rw [← hθ, hvec, hvec]
    show _ = L (σ (ψ (π x))) (σ (ψ (π (circle θ * x)))) _ ξ ζ
    rw [hψ.self_of_nhds, hθψ]
    rfl

/-- **The value at angle zero** of a polar kernel along the fibres of a Berger metric, for one
index. -/
theorem exists_contDiffAt_fibre (hτ : IsOrthonormalFraming g o τ)
    {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
    {ρ' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)}
    (hL : IsPolarKernel Θ bilin τ hτ.smooth L ρ')
    {Γ : Subgroup S3} {ρ : S3 → S3} {π : S3 → M} {σ : S3 → P.E} (hd : IsDevelopment Θ Γ ρ π σ)
    {t : ℝ} (ht : 0 < t)
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (shrink t (turn x a))))
    (x : S3) (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h 0 ∧ h 0 = (2 * Real.pi)⁻¹ * (t ^ 2 - 2) * bilin ξ ξ ∧
      ∀ᶠ θ in 𝓝[>] 0, L (σ x) (σ (circle θ * x)) ![pairVector π x (circle θ)
        (EuclideanSpace.single 1 1), pairVector π x (circle θ) (EuclideanSpace.single 2 1)] ξ ξ =
          h θ := by
  obtain ⟨h, h1, h2, h3⟩ := exists_contDiffAt_pairVector hτ hL hd ht hτπ x
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) ξ ξ
  refine ⟨h, h1, ?_, h3⟩
  have hρ : ∀ v, ρ' (σ x) v ξ ξ = 0 := fun v => by linarith [hL.antisymm_rho (σ x) v ξ ξ]
  rw [h2, hρ, extDeriv_directionForm, Manifold3.KKT.anomalyConstant]
  field_simp
  ring

end StatementNotions.Berger

end
