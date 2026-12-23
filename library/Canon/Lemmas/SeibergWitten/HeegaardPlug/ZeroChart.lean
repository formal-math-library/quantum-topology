/-
Flat coordinates at the zeros of a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PushedFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpaceFrames

/-!
# Flat coordinates at the zeros

At its zeros a field of the plug has coordinates in which the metric is flat. We write them as
coordinates of three-space.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_zeroChart`
-/

open Complex Manifold Matrix Metric Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The coordinates of the points of three-space. -/
private def coordinates : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (⟨p 0, p 1⟩, p 2)
      map_add' := fun _ _ => rfl
      map_smul' := fun c p => Prod.ext (Complex.ext (by simp) (by simp)) rfl
      invFun := spacePoint
      left_inv := fun p => by
        ext k
        fin_cases k <;> rfl
      right_inv := fun _ => rfl }

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

private theorem ExactField.IsFlatZero.exists_zeroChart {F : ExactField o} {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) (hρ : 0 < ρ) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M, IsSmoothChart (𝓡 3) (𝓡 3) φ ∧
      φ.source = ball 0 1 ∧ (∀ p : ℂ × ℝ, φ (spacePoint p) = f p) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k,
        mfderiv (𝓡 3) (𝓡 3) φ p (EuclideanSpace.single k (1 : ℝ)) = ρ • F.frame k (φ p)) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ u v : EuclideanSpace ℝ (Fin 3),
        extDeriv (𝓡 3) F.form (φ p) ![mfderiv (𝓡 3) (𝓡 3) φ p u, mfderiv (𝓡 3) (𝓡 3) φ p v] =
          σ * ρ ^ 2 * (![p 0 / 2, p 1 / 2, -p 2] ⬝ᵥ (u.ofLp ⨯₃ v.ofLp))) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, F.vector (F.field (φ p)) (φ p) =
        (σ / (2 * ρ)) • mfderiv (𝓡 3) (𝓡 3) φ p !₂[p 0, p 1, -2 * p 2]) ∧
      ∀ e, IsPositiveFrame (Manifold.Orientation.euclidean 3) e → ∀ x ∈ φ.target,
        0 < (frameMatrix F.isFrame (pushedFrame (𝓡 3) (𝓡 3) φ e) x).det := by
  let A := coordinates
  have hA (p : EuclideanSpace ℝ (Fin 3)) : A p = (⟨p 0, p 1⟩, p 2) := rfl
  have hs : A ⁻¹' f.source = ball 0 1 := by
    ext p
    have h1 : ‖(A p).1‖ ^ 2 + (A p).2 ^ 2 = ‖p‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, normSq_apply, hA,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [hf.source_eq, mem_preimage, mem_ofPred_eq, h1, mem_ball_zero_iff,
      sq_lt_one_iff₀ (norm_nonneg _)]
  let φ := A.toHomeomorph.transOpenPartialHomeomorph f
  have hφ (p) (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (u : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) φ p u = F.vector (ρ • u.ofLp) (φ p) := by
    have hp' : A p ∈ f.source := hs.ge hp
    have h1 := mfderiv_comp p (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp')
      A.differentiable.differentiableAt.mdifferentiableAt
    refine (congrArg (fun B => B u) h1).trans ?_
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (A p)) ?_)
      ((hf.mfderiv_apply _ hp' (A u)).trans (congrArg (fun a => F.vector a (f (A p))) ?_))
    · rw [mfderiv_eq_fderiv, A.fderiv]
      rfl
    · ext k
      fin_cases k <;> rfl
  refine ⟨φ, ⟨?_, ?_⟩, hs, fun _ => rfl, fun p hp k => ?_, fun p hp u v => ?_, fun p hp => ?_,
    fun e he x hx => ?_⟩
  · exact hf.isSmoothChart.contMDiffOn.comp A.contDiff.contMDiff.contMDiffOn fun p hp => hp
  · exact A.symm.contDiff.contMDiff.comp_contMDiffOn hf.isSmoothChart.contMDiffOn_symm
  · rw [hφ p hp]
    simp [ExactField.vector, Pi.single_apply, ite_smul]
  · have h1 := F.extDeriv_apply (φ p) (ρ • u.ofLp) (ρ • v.ofLp)
    have h2 : F.field (φ p) = _ := hf.field_apply (A p) (hs.ge hp)
    rw [hφ p hp, hφ p hp]
    refine h1.trans ?_
    rw [h2]
    simp only [hA, cross_apply, vec3_dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have h1 : F.field (φ p) = _ := hf.field_apply (A p) (hs.ge hp)
    rw [hφ p hp, h1, ← F.coord_symm_apply, ← F.coord_symm_apply, ← map_smul]
    congr 1
    ext k
    fin_cases k <;> simp [hA] <;> field_simp
  · obtain ⟨p, hp, rfl⟩ := φ.image_source_eq_target.ge hx
    let v (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := e i p
    rw [frameMatrix_eq_of_forall_eq_sum_smul F.isFrame (A := .of fun i => ρ • (v i).ofLp) fun i =>
      (pushedFrame_apply hp i).trans (hφ p (hs.le hp) _)]
    refine (mul_pos (pow_pos hρ 3) (he.det_pos p)).trans_eq ?_
    simp only [det_fin_three, of_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Flat coordinates at a zero.** -/
theorem PlugField.exists_zeroChart (F : PlugField o ι a b c thin T L) (j : Fin g ⊕ Fin g) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M, IsSmoothChart (𝓡 3) (𝓡 3) φ ∧
      φ.source = ball 0 1 ∧ (∀ p : ℂ × ℝ, φ (spacePoint p) = Sum.elim F.lower F.upper j p) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k,
        mfderiv (𝓡 3) (𝓡 3) φ p (EuclideanSpace.single k (1 : ℝ)) = F.scale • F.frame k (φ p)) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ u v : EuclideanSpace ℝ (Fin 3),
        extDeriv (𝓡 3) F.form (φ p) ![mfderiv (𝓡 3) (𝓡 3) φ p u, mfderiv (𝓡 3) (𝓡 3) φ p v] =
          zeroSign j * F.scale ^ 2 * (![p 0 / 2, p 1 / 2, -p 2] ⬝ᵥ (u.ofLp ⨯₃ v.ofLp))) ∧
      (∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, F.vector (F.field (φ p)) (φ p) =
        (zeroSign j / (2 * F.scale)) • mfderiv (𝓡 3) (𝓡 3) φ p !₂[p 0, p 1, -2 * p 2]) ∧
      ∀ e, IsPositiveFrame (Manifold.Orientation.euclidean 3) e → ∀ x ∈ φ.target,
        0 < (frameMatrix F.isFrame (pushedFrame (𝓡 3) (𝓡 3) φ e) x).det :=
  match j with
  | .inl i => (F.isFlatZero_lower i).exists_zeroChart F.scale_pos
  | .inr i => (F.isFlatZero_upper i).exists_zeroChart F.scale_pos

end SeibergWitten.HeegaardPlug
