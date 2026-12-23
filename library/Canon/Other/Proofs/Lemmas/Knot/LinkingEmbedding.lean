import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linking numbers under embeddings of space

An injective smooth map of space with positive Jacobian determinant at the origin keeps the Gauss
integral of disjoint loops: shrinking the loops towards the origin joins it to its differential
there, and that to the identity through invertible linear maps.
-/

noncomputable section

open Set Function
open scoped Matrix ContDiff

namespace Canon

variable {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- An invertible linear map of positive determinant keeps the Gauss integral. -/
theorem gaussLinkingIntegral_comp_linear (h : AreDisjointLoops γ δ)
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : 0 < (Matrix.of fun i j => A (EuclideanSpace.single j 1) i).det) :
    gaussLinkingIntegral (fun t => A (γ t)) (fun t => A (δ t)) = gaussLinkingIntegral γ δ := by
  set M := Matrix.of fun i j => A (EuclideanSpace.single j 1) i
  obtain ⟨P, hP⟩ := joinedIn_det_ne_zero_one hA
  let C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hC : ∀ N v, C N v = WithLp.toLp 2 (N *ᵥ v.ofLp) := fun N v =>
    congrArg (WithLp.toLp 2) (Matrix.ofLp_toEuclideanCLM N v)
  have hCc : Continuous fun x => C (P x) :=
    C.continuous_of_finiteDimensional.comp P.continuous
  have hd : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 η → ∀ (x : unitInterval) t,
      deriv (fun u => C (P x) (η u)) t = C (P x) (deriv η t) := fun hη x t =>
    ((C (P x)).hasFDerivAt.comp_hasDerivAt t
      ((hη.differentiable one_ne_zero) t).hasDerivAt).deriv
  have hf : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 η →
      (Continuous fun p : unitInterval × ℝ => C (P p.1) (η p.2)) ∧
        Continuous fun p : unitInterval × ℝ => deriv (fun u => C (P p.1) (η u)) p.2 := fun hη => by
    simp only [hd hη]
    exact ⟨(hCc.comp continuous_fst).clm_apply (hη.continuous.comp continuous_snd),
      (hCc.comp continuous_fst).clm_apply
        ((hη.continuous_deriv le_rfl).comp continuous_snd)⟩
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (x : unitInterval) t => C (P x) (γ t)) (Δ := fun x t => C (P x) (δ t))
    (hf h.contDiff_left).1 (hf h.contDiff_left).2 (hf h.contDiff_right).1 (hf h.contDiff_right).2
    (fun x => ⟨(C (P x)).contDiff.comp h.contDiff_left, (C (P x)).contDiff.comp h.contDiff_right,
      h.periodic_left.comp _, h.periodic_right.comp _, fun s t e => h.apply_ne s t (by
        simp only [hC] at e
        exact WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.2
          ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hP x)))
          (WithLp.toLp_injective 2 e)))⟩) 0 1
  have hA' : ∀ v, C M v = A v := fun v => by
    rw [hC]
    ext i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [Fin.sum_univ_three, mul_comm]
  simpa [P.source, P.target, hA', hC] using key

/-- An injective smooth map with positive Jacobian determinant at the origin keeps the Gauss
integral of disjoint loops. -/
theorem gaussLinkingIntegral_comp_embedding (h : AreDisjointLoops γ δ)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : ContDiff ℝ ∞ φ)
    (hinj : Injective φ)
    (hdet : 0 < (Matrix.of fun i j => fderiv ℝ φ 0 (EuclideanSpace.single j 1) i).det) :
    gaussLinkingIntegral (fun t => φ (γ t)) (fun t => φ (δ t)) = gaussLinkingIntegral γ δ := by
  let A := fderiv ℝ φ 0
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p =>
    ∫ τ in (0 : ℝ)..1, fderiv ℝ φ ((τ * s) • p) p
  have hD : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hΨ : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ z.1 z.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : ℝ × EuclideanSpace ℝ (Fin 3)) τ => fderiv ℝ φ ((τ * z.1) • z.2) z.2)
      ((hD.comp (by fun_prop)).clm_apply (by fun_prop)) 0 1
  have h0 : Ψ 0 = A := funext fun p => by simp [Ψ, A]
  have hs : ∀ {s}, s ≠ 0 → Ψ s = fun p => s⁻¹ • (φ (s • p) - φ 0) := fun {s} hs =>
      funext fun p => by
    have hd : ∀ τ, HasDerivAt (fun τ : ℝ => φ ((τ * s) • p))
        (s • fderiv ℝ φ ((τ * s) • p) p) τ := fun τ => by
      have h1 : HasDerivAt (fun τ : ℝ => (τ * s) • p) (s • p) τ := by
        simpa using ((hasDerivAt_id τ).mul_const s).smul_const p
      rw [← map_smul]
      exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt τ h1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun τ _ => hd τ)
      ((((hD.comp (by fun_prop)).clm_apply continuous_const).const_smul s).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul, one_mul, zero_mul, zero_smul] at this
    simp only [Ψ]
    rw [← this, inv_smul_smul₀ hs]
  have hd : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 η → ∀ s t,
      HasDerivAt (fun u => Ψ s (η u)) (fderiv ℝ φ (s • η t) (deriv η t)) t := fun {η} hη s t => by
    have h1 := ((hη.differentiable one_ne_zero) t).hasDerivAt
    rcases eq_or_ne s 0 with rfl | hs0
    · simpa [h0, A, Function.comp_def] using (fderiv ℝ φ 0).hasFDerivAt.comp_hasDerivAt t h1
    · simp only [hs hs0]
      have h2 := (((hφ.differentiable (by simp) (s • η t)).hasFDerivAt.comp_hasDerivAt t
        (h1.const_smul s)).sub_const (φ 0)).const_smul s⁻¹
      rwa [map_smul, inv_smul_smul₀ hs0] at h2
  have hf : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 η →
      (Continuous fun p : Icc (0 : ℝ) 1 × ℝ => Ψ p.1 (η p.2)) ∧
        Continuous fun p : Icc (0 : ℝ) 1 × ℝ => deriv (fun u => Ψ p.1 (η u)) p.2 := fun hη => by
    simp only [(hd hη _ _).deriv]
    exact ⟨hΨ.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hη.continuous.comp continuous_snd)),
      (hD.comp ((continuous_subtype_val.comp continuous_fst).smul
        (hη.continuous.comp continuous_snd))).clm_apply
          ((hη.continuous_deriv le_rfl).comp continuous_snd)⟩
  have hAinj : Injective A := by
    have hu : IsUnit (Matrix.of fun i j => A (EuclideanSpace.single j 1) i).det :=
      isUnit_iff_ne_zero.2 hdet.ne'
    intro v w e
    refine WithLp.ofLp_injective 2 (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 hu) (funext fun i => ?_))
    have key : ∀ v,
        (Matrix.of fun i j => A (EuclideanSpace.single j 1) i) *ᵥ v.ofLp = (A v).ofLp :=
      fun v => funext fun i => by
        conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [key v, key w, e]
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (s : Icc (0 : ℝ) 1) t => Ψ s (γ t)) (Δ := fun s t => Ψ s (δ t))
    (hf h.contDiff_left).1 (hf h.contDiff_left).2 (hf h.contDiff_right).1 (hf h.contDiff_right).2
    (fun s => by
      have hc : ContDiff ℝ 1 (Ψ s) := by
        rcases eq_or_ne (s : ℝ) 0 with e | e
        · rw [e, h0]; exact A.contDiff
        · rw [hs e]
          exact (((hφ.comp (contDiff_const_smul _)).sub contDiff_const).const_smul _).of_le
            (by simp)
      refine ⟨hc.comp h.contDiff_left, hc.comp h.contDiff_right, h.periodic_left.comp (Ψ s),
        h.periodic_right.comp (Ψ s), fun a b e => h.apply_ne a b ?_⟩
      rcases eq_or_ne (s : ℝ) 0 with e0 | e0
      · rw [e0, h0] at e; exact hAinj e
      · rw [hs e0] at e
        simpa [e0] using hinj (sub_left_injective (smul_right_injective _ (inv_ne_zero e0) e)))
    ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  simp only [h0, hs one_ne_zero, inv_one, one_smul] at key
  rw [gaussLinkingIntegral_comp_linear h A hdet] at key
  refine Eq.trans ?_ key
  simp only [gaussLinkingIntegral, deriv_sub_const, sub_sub_sub_cancel_right]

end Canon
