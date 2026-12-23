/-
Round balls about the zeros of an exact field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedField


/-!
# Round balls about the zeros

Near a zero of a Heegaard plug the one-form is a multiple of `y` times the angle form of `w` in
coordinates `(w, y)`. If a frame is a multiple of the coordinate frame in a small ball, the field is
linear there.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isFlatZero`: these balls.
-/

open Complex Filter Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {σ r ρ u : ℝ}
  {f : OpenPartialHomeomorph (ℂ × ℝ) M} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The exterior derivative of a multiple of `y` times the angle form of `w` in the coordinates
`(w, y)`. -/
theorem extDeriv_apply_mfderiv (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f) (hη : IsSmoothForm (𝓡 3) η)
    (h : ∀ p ∈ f.source, ∀ v : ℂ × ℝ, η (f p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v) =
      σ * (p.2 * (conj p.1 * v.1).im)) {p : ℂ × ℝ} (hp : p ∈ f.source) (u v : ℂ × ℝ) :
    extDeriv (𝓡 3) η (f p)
      ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p u, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v] =
        σ * (u.2 * (conj p.1 * v.1).im - v.2 * (conj p.1 * u.1).im +
          2 * (p.2 * (conj u.1 * v.1).im)) := by
  set ξ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f η
  have h1 (v : ℂ × ℝ) : (fun q => ξ q ![v]) =ᶠ[𝓝 p] fun q => σ * (q.2 * (conj q.1 * v.1).im) := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq
    refine Eq.trans (congrArg (η (f q)) (funext fun i => ?_)) (h q hq v)
    rw [Subsingleton.elim i 0]
    rfl
  have h2 : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f q := by
    filter_upwards [f.open_source.mem_nhds hp] with q hq using
      hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hq)
  have h3 : DifferentiableAt ℝ ξ p := by
    have h := contDiffWithinAt_formInChart_pullback h2 (hη.contDiffWithinAt (f p))
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at h
    exact h.differentiableAt (by simp)
  have h4 (u v : ℂ × ℝ) : fderiv ℝ (fun q => ξ q ![v]) p u =
      σ * (u.2 * (conj p.1 * v.1).im + p.2 * (conj u.1 * v.1).im) := by
    rw [(h1 v).fderiv_eq]
    set L : ℂ →L[ℝ] ℝ := Complex.imCLM ∘L
      ((ContinuousLinearMap.mul ℝ ℂ).flip v.1 ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    have h4 : HasFDerivAt (fun q : ℂ × ℝ => σ * (q.2 * (conj q.1 * v.1).im))
        (σ • (p.2 • (L ∘L .fst ℝ ℂ ℝ) + L p.1 • .snd ℝ ℂ ℝ)) p :=
      (hasFDerivAt_snd.fun_mul (L.hasFDerivAt.comp p hasFDerivAt_fst)).const_mul σ
    rw [h4.fderiv]
    change σ * (p.2 * L u.1 + L p.1 * u.2) = σ * (u.2 * L p.1 + p.2 * L u.1)
    ring
  refine Eq.trans ?_ ((extDeriv_oneForm_apply h3 u v).trans ?_)
  · refine Eq.trans (congrArg (extDeriv (𝓡 3) η (f p)) (funext fun i => ?_))
      (congrArg (fun ζ : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => ζ ![u, v])
        (extDeriv_pullback_apply h2 (hη.differentiableWithinAt (f p)))).symm
    fin_cases i <;> rfl
  · rw [h4, h4]
    have h5 : (conj v.1 * u.1).im = -(conj u.1 * v.1).im := by
      simp
      ring
    rw [h5]
    ring

/-- **Round balls about the zeros.** If a frame is a multiple of the coordinate frame in a small
ball, and the two-form is a multiple of the one of a saddle, then the field is linear in this ball.
-/
theorem exists_isFlatZero (F : ExactField o) (hf : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f)
    (hη : IsSmoothForm (𝓡 3) η)
    (h : ∀ p ∈ f.source, ∀ v : ℂ × ℝ, η (f p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v) =
      σ * (p.2 * (conj p.1 * v.1).im)) (hr : 0 < r) (hρ : 0 < ρ) (hu : ρ ^ 2 = 2 * u * r ^ 3)
    (hF : ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < r ^ 2 → p ∈ f.source ∧
      extDeriv (𝓡 3) F.form (f p) = u • extDeriv (𝓡 3) η (f p) ∧
      ∀ k, F.frame k (f p) =
        (r / ρ) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (![(1, 0), (I, 0), (0, 1)] k)) :
    ∃ g : OpenPartialHomeomorph (ℂ × ℝ) M, F.IsFlatZero (-σ) ρ g ∧
      ∀ p ∈ g.source, r • p ∈ f.source ∧ g p = f (r • p) := by
  have hr' (p : ℂ × ℝ) : ‖(r • p).1‖ ^ 2 + (r • p).2 ^ 2 = r ^ 2 * (‖p.1‖ ^ 2 + p.2 ^ 2) := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hr.le, smul_eq_mul]
    ring
  have hF' (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) := hF (r • p) (by
    rw [hr']
    exact mul_lt_of_lt_one_right (pow_pos hr 2) hp)
  obtain ⟨g, hg, hgs, hgf⟩ := exists_isSmoothChart (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3)
    (f := fun p => f (r • p)) (U := {p : ℂ × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1})
    (isOpen_lt (by fun_prop) continuous_const) (fun p hp q hq h =>
      smul_right_injective _ hr.ne' (f.injOn (hF' p hp).1 (hF' q hq).1 h)) fun p hp =>
        ((ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')).toDiffeomorph.isLocalDiffeomorph
          p).comp (𝓡 3) M (hf.isLocalDiffeomorphAt (hF' p hp).1)
  have hv (p : ℂ × ℝ) (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) (v : ℂ × ℝ) :
      r • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (r • p) v =
        F.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f (r • p)) := by
    let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (r • p)
    have h1 : v = v.1.re • ((1, 0) : ℂ × ℝ) + v.1.im • ((I, 0) : ℂ × ℝ) +
        v.2 • ((0, 1) : ℂ × ℝ) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    have h2 : D v = v.1.re • D (1, 0) + v.1.im • D (I, 0) + v.2 • D (0, 1) := by
      conv_lhs => rw [h1]
      simp only [map_add, map_smul]
    have h3 (x : ℝ) : ρ * x * (r / ρ) = r * x := by field_simp
    have h4 : F.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f (r • p)) =
        r • (v.1.re • D (1, 0) + v.1.im • D (I, 0) + v.2 • D (0, 1)) := by
      rw [ExactField.vector, Fin.sum_univ_three, (hF' p hp).2.2, (hF' p hp).2.2, (hF' p hp).2.2]
      simp only [smul_smul, smul_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h3]
      rfl
    exact (congrArg (r • ·) h2).trans h4.symm
  refine ⟨g, ⟨hg, hgs, fun p hp v => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [hgs] at hp
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (r • p) :=
      hf.mdifferentiable.mdifferentiableAt (hF' p hp).1
    have h2 : HasFDerivAt (fun p : ℂ × ℝ => r • p) (r • ContinuousLinearMap.id ℝ (ℂ × ℝ)) p :=
      (hasFDerivAt_id p).const_smul r
    have h3 := mfderiv_comp p h1 h2.differentiableAt.mdifferentiableAt
    rw [hgf]
    refine ((congrArg (fun A => A v) h3).trans ?_).trans (hv p hp v)
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (r • p))
      (congrArg (fun A => A v) h2.hasMFDerivAt.mfderiv)).trans (map_smul _ r v)
  · rw [hgs] at hp
    rw [hgf]
    let b : Fin 3 → ℂ × ℝ := ![(1, 0), (I, 0), (0, 1)]
    have h1 (k : Fin 3) : F.frame k (f (r • p)) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (r • p) ((r / ρ) • b k) :=
      ((hF' p hp).2.2 k).trans (map_smul _ (r / ρ) (b k)).symm
    have h2 (k : Fin 3) : F.field (f (r • p)) k = u * (σ * (((r / ρ) • b (k + 1)).2 *
        (conj (r • p).1 * ((r / ρ) • b (k + 2)).1).im - ((r / ρ) • b (k + 2)).2 *
          (conj (r • p).1 * ((r / ρ) • b (k + 1)).1).im + 2 * ((r • p).2 *
            (conj ((r / ρ) • b (k + 1)).1 * ((r / ρ) • b (k + 2)).1).im))) := by
      rw [F.field_apply, (hF' p hp).2.1, h1, h1]
      exact congrArg (u * ·) (extDeriv_apply_mfderiv hf hη h (hF' p hp).1 _ _)
    have h3 : u * (r / ρ) ^ 2 * r = 1 / 2 := by
      field_simp
      linarith
    funext k
    rw [h2]
    fin_cases k
    · simp [b]
      linear_combination (-σ * p.1.re) * h3
    · simp [b]
      linear_combination (-σ * p.1.im) * h3
    · simp [b]
      linear_combination (2 * σ * p.2) * h3
  · rw [hgs] at hp
    exact ⟨(hF' p hp).1, congrFun hgf p⟩

end SeibergWitten.HeegaardPlug
