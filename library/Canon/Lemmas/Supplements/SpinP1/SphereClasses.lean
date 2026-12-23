/-
Two p₁-structures on the three-sphere which are not homotopic.
-/
import Canon.Lemmas.Bordism.P1.DefectData
import Canon.Lemmas.Bordism.P1.SphereTwist

/-!
# Two p₁-structures on the three-sphere

Let `τ` be a framing of a closed oriented three-manifold and `g` a smooth map to the automorphisms
of `ℂ³`.  On one filling the Pontryagin integrals for the trivialisations `τ` and `g τ` of the
boundary differ by a multiple of the integral of `Re tr (a ∧ a ∧ a)`, `a = g⁻¹ dg`, and they agree
when the two p₁-structures are homotopic.  So the quaternion framing of the three-sphere and the
same framing turned by the unit quaternions are p₁-structures which are not homotopic.

## Main results

* `Supplements.SpinP1.integral_cubeForm_eq_of_homotopic`: homotopic turns of one framing have the
  same integral.
* `Supplements.SpinP1.exists_not_homotopic_sphereThree`: the two p₁-structures on the sphere.
-/

open Set Module Manifold BordismB Manifold3.KKT
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SpinP1

section Turn

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {p : ℝ}

/-- **Homotopic turns of one framing** have the same integral of `Re tr (g⁻¹ dg)³`. -/
theorem integral_cubeForm_eq_of_homotopic (hp : IsFramingNumber o τ p) {g h : M → ComplexEnd 3}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
    (hgc : ∀ x, Commute (BordismB.mulI 3) (g x))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ h) (hhu : ∀ x, IsUnit (h x))
    (hhc : ∀ x, Commute (BordismB.mulI 3) (h x)) {α β : P1Lift o 0}
    (hα : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
      α.toFun x (0, τ x v) = g x fun i => (v i : ℂ))
    (hβ : ∀ (x : M) (v : EuclideanSpace ℝ (Fin 3)),
      β.toFun x (0, τ x v) = h x fun i => (v i : ℂ)) (hαβ : α.Homotopic β) :
    Manifold.integral (𝓡 3) o (cubeForm g) = Manifold.integral (𝓡 3) o (cubeForm h) := by
  borelize BoundingModel
  obtain ⟨-, hτ, W, s, cov, -, hcov, ⟨δ, hδ, hpar⟩, -⟩ := hp
  obtain ⟨ε, hε, hP⟩ := isParallelP1_twist W hτ hg hgu hgc hδ hpar hα
  obtain ⟨ε', hε', hP'⟩ := isParallelP1_twist W hτ hh hhu hhc hδ hpar hβ
  obtain ⟨m, D, hD⟩ := exists_isAdapted W (isSmoothFamily_const (isSmoothP1_twist hτ hg hα)) ε
  obtain ⟨m', D', hD'⟩ := exists_isAdapted W (isSmoothFamily_const (isSmoothP1_twist hτ hh hβ)) ε'
  have e := IsParallelUpTo.integral_complexPontryaginForm_eq hP hε hD
    (contMDiff_twistConnection hcov hτ hg hgu hδ) (isSmoothBilinear_twistField W hτ hg hgu _ hδ)
  have e' := IsParallelUpTo.integral_complexPontryaginForm_eq hP' hε' hD'
    (contMDiff_twistConnection hcov hτ hh hhu hδ) (isSmoothBilinear_twistField W hτ hh hhu _ hδ)
  rw [hD.integral_form_eq_of_homotopic hαβ hε hε' hD', ← e',
    integral_complexPontryaginForm_twist hcov hτ hg hgu hgc hδ hpar,
    integral_complexPontryaginForm_twist hcov hτ hh hhu hhc hδ hpar] at e
  exact mul_left_cancel₀ (by positivity) (add_left_cancel e)

end Turn

/-- **Two p₁-structures on the three-sphere which are not homotopic**: the quaternion framing and
its turn by the unit quaternions. -/
theorem exists_not_homotopic_sphereThree {s : ℝ}
    (hs : IsFramingNumber (sphereOrientation 3) quatFrame s) :
    ∃ α β : P1Lift (sphereOrientation 3) 0, ¬ α.Homotopic β := by
  obtain ⟨α, hα, -⟩ := exists_isHirzebruchDefect_twist_quatFrame hs
  have hm : (fun p => matrixEnd 3 (sphereMatrix p)) = fun p => unitEnd (sphereQuaternion p) :=
    funext fun p => by rw [sphereMatrix_eq, unitEnd]
  have hu (p : RoundThree) : IsUnit (matrixEnd 3 (sphereMatrix p)) := by
    rw [congrFun hm p]
    exact (IsUnit.mk0 (sphereQuaternion p) (norm_ne_zero_iff.1
      (norm_sphereQuaternion p ▸ one_ne_zero))).map
        (⟨⟨unitEnd, unitEnd_one⟩, unitEnd_mul⟩ : Quaternion ℝ →* ComplexEnd 3)
  have h1 : Manifold.integral (𝓡 3) (sphereOrientation 3)
      (cubeForm fun _ : RoundThree => (1 : ComplexEnd 3)) = 0 := by
    rw [show cubeForm (fun _ : RoundThree => (1 : ComplexEnd 3)) = fun _ => 0 from
      funext fun x => cubeForm_eventually_const (.of_forall fun _ => rfl), Manifold.integral,
      dif_pos finrank_euclideanSpace_fin.symm]
    exact finsum_eq_zero_of_forall_eq_zero fun c =>
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
  refine ⟨α, P1Lift.ofFraming hs.1, fun h => ?_⟩
  have e := integral_cubeForm_eq_of_homotopic hs (contMDiff_matrixEnd contMDiff_sphereMatrix) hu
    (fun _ => commute_mulI_matrixEnd _) contMDiff_const (fun _ => isUnit_one)
    (fun _ => Commute.one_right _) (β := P1Lift.ofFraming hs.1) hα (fun p v => funext fun i =>
      congrArg (fun w : EuclideanSpace ℝ (Fin 3) => (w i : ℂ)) ((quatFrame p).symm_apply_apply v)) h
  rw [hm, integral_cubeForm_sphereQuaternion, h1] at e
  exact absurd e (neg_ne_zero.2 (by positivity))

end Supplements.SpinP1

end
