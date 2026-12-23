/-
Integrals of three-forms that are constant on the right-invariant frame.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.FrameConnection
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuaternionFrame

/-!
# Integrals of forms that are constant on the right-invariant frame

On a quotient of the three-sphere the integral of a three-form with a constant value on the image of
the right-invariant frame is this value times a number that is not zero.

* `StatementNotions.Berger.HasFrameValue`: the value.
* `StatementNotions.Berger.exists_integral_eq_mul`: the integral.

This file contains lemmas and auxiliary definitions only.
-/

open Metric Module Set Gauge Gauge.AxelrodSinger
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- A top form on a frame turned by a linear map. -/
theorem apply_comp_eq_det_mul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (β : V [⋀^Fin 3]→L[ℝ] ℝ) (F : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] V)
    (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    β (fun i => F (A (EuclideanSpace.single i 1))) =
      LinearMap.det A * β fun i => F (EuclideanSpace.single i 1) := by
  have h := AlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (β.toAlternatingMap.compLinearMap F)
  have h2 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp A
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [Basis.det_self, mul_one] at h2
  have h1 := congrArg
    (fun f => f (A ∘ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)) h
  rw [AlternatingMap.smul_apply, h2, smul_eq_mul, mul_comm] at h1
  have h3 : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis : Fin 3 → EuclideanSpace ℝ (Fin 3)) =
      fun i => EuclideanSpace.single i 1 := funext fun i => by simp
  rw [h3] at h1
  exact h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The three-form `β` has the value `c` on the image of the right-invariant frame. -/
def HasFrameValue (π : S3 → M) (β : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ) (c : ℝ) :
    Prop :=
  ∀ x, β (π x) (fun i => mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (EuclideanSpace.single i 1))) = c

variable {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {π : S3 → M}
  {β β' : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ} {c : ℝ}

/-- The value on the framing. -/
theorem HasFrameValue.apply_framing (h : HasFrameValue π β c)
    {A : S3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (A x a))) (x : S3) :
    (β (π x) fun i => τ (π x) (EuclideanSpace.single i 1)) = LinearMap.det (A x) * c := by
  simp only [hτπ]
  rw [← h x]
  exact apply_comp_eq_det_mul (β (π x))
    ((mfderiv (𝓡 3) (𝓡 3) π x).toLinearMap ∘ₗ (rightFrame x).toLinearMap) (A x)

/-- The value determines the form. -/
theorem HasFrameValue.unique (h : HasFrameValue π β c) (h' : HasFrameValue π β' c)
    (hπ : Function.Surjective π)
    {A : S3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (A x a))) : β = β' := by
  funext p
  obtain ⟨x, rfl⟩ := hπ p
  have h3 : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (τ (π x)) :
      Fin 3 → TangentSpace (𝓡 3) (π x)) = fun i => τ (π x) (EuclideanSpace.single i 1) :=
    funext fun i => by simp
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  rw [AlternatingMap.eq_smul_basis_det ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (τ (π x)))
    (β (π x)).toAlternatingMap, AlternatingMap.eq_smul_basis_det
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (τ (π x))) (β' (π x)).toAlternatingMap, h3]
  exact congrArg (· • _) ((h.apply_framing hτπ x).trans (h'.apply_framing hτπ x).symm)

variable [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A three-form that is not negative on a positive framing is not negative on positive bases. -/
theorem nonneg_of_framing (hτ : IsOrthonormalFraming g o τ) {p : M}
    (h : 0 ≤ β p fun i => τ p (EuclideanSpace.single i 1))
    (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p))
    (hv : v.orientation = o.toFun p) :
    0 ≤ β p fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i) := by
  obtain ⟨b, hb, -, hbo⟩ := hτ.isPosOrthoFrame p
  rw [← hv] at hbo
  have hdet := (Basis.orientation_eq_iff_det_pos _ _).1 hbo
  have h1 := congrArg
    (fun f => f fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i))
    (AlternatingMap.eq_smul_basis_det b (β p).toAlternatingMap)
  have h2 : (b.det fun i => v (Fin.cast finrank_euclideanSpace_fin.symm i)) =
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).det v := by
    rw [Basis.det_reindex]
    rfl
  have h3 : (b : Fin 3 → TangentSpace (𝓡 3) p) = fun i => τ p (EuclideanSpace.single i 1) :=
    funext fun i => by
      rw [← hb i, Parametrix.stdBasis_three]
      rfl
  refine le_of_le_of_eq ?_ h1.symm
  rw [AlternatingMap.smul_apply, h2, h3]
  exact mul_nonneg h hdet.le

variable [T2Space M] [CompactSpace M]

/-- **The integral of a three-form with a constant value on the right-invariant frame.** -/
theorem exists_integral_eq_mul (hτ : IsOrthonormalFraming g o τ) (hπ : Function.Surjective π)
    {A : S3 → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ x, 0 < LinearMap.det (A x))
    (hτπ : ∀ x a, τ (π x) a = mfderiv (𝓡 3) (𝓡 3) π x (rightFrame x (A x a))) :
    ∃ V : ℝ, V ≠ 0 ∧ ∀ (β : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ) (c : ℝ),
      Manifold.IsSmoothForm (𝓡 3) β → HasFrameValue π β c →
        Manifold.integral (𝓡 3) o β = c * V := by
  have hfin : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  have hsmul : ∀ {β : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ} {c : ℝ} (r : ℝ),
      HasFrameValue π β c → HasFrameValue π (r • β) (r * c) := fun r h x =>
    congrArg (r * ·) (h x)
  by_cases hex : ∃ (β₀ : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 3]→L[ℝ] ℝ) (c₀ : ℝ),
      c₀ ≠ 0 ∧ Manifold.IsSmoothForm (𝓡 3) β₀ ∧ HasFrameValue π β₀ c₀
  · obtain ⟨β₀, c₀, hc₀, hβ₀, h₀⟩ := hex
    have h₁ : HasFrameValue π (c₀⁻¹ • β₀) 1 := by
      have h := hsmul c₀⁻¹ h₀
      rwa [inv_mul_cancel₀ hc₀] at h
    refine ⟨Manifold.integral (𝓡 3) o (c₀⁻¹ • β₀), fun hV => ?_, fun β c _ h => ?_⟩
    · have hz := Manifold.eq_zero_of_integral_eq_zero o (by simp) hfin (fun p v hv => by
        obtain ⟨x, rfl⟩ := hπ p
        refine nonneg_of_framing hτ ?_ v hv
        rw [h₁.apply_framing hτπ, mul_one]
        exact (hA x).le) (hβ₀.const_smul _).continuousInCharts hV
      have h2 := h₁ 1
      rw [hz] at h2
      exact zero_ne_one h2
    · rw [← Manifold.LocalCohomology.integral_smul_form o c _ hfin]
      refine congrArg _ (h.unique ?_ hπ hτπ)
      have h2 := hsmul c h₁
      rwa [mul_one] at h2
  · refine ⟨1, one_ne_zero, fun β c hβ h => ?_⟩
    have hc : c = 0 := by
      by_contra hc
      exact hex ⟨β, c, hc, hβ, h⟩
    subst hc
    have h2 := hsmul 0 h
    rw [mul_zero] at h2
    rw [h.unique h2 hπ hτπ, Manifold.LocalCohomology.integral_smul_form o 0 _ hfin, zero_mul,
      zero_mul]

end StatementNotions.Berger

end
