import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Exchanging two one-dimensional factors

Exchanging the last two factors of `(M × A) × B`, both one-dimensional, reverses the product
orientation.
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The exchange of the last two factors of `(E × ℝ¹) × ℝ¹`. -/
def shuffleLinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((E × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (E × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) :=
  ((((ContinuousLinearMap.fst ℝ E _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ E _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The exchange has determinant `-1`. -/
theorem det_shuffleLinear :
    LinearMap.det (shuffleLinear E).toLinearMap = -1 := by
  let R := EuclideanSpace ℝ (Fin 1)
  let a : ((E × R) × R) ≃ₗ[ℝ] E × (R × R) := LinearEquiv.prodAssoc ℝ E R R
  let s : (R × R) →ₗ[ℝ] (R × R) := (LinearEquiv.prodComm ℝ R R).toLinearMap
  have hconj : (shuffleLinear E).toLinearMap =
      (a.symm : E × (R × R) →ₗ[ℝ] (E × R) × R) ∘ₗ ((LinearMap.id : E →ₗ[ℝ] E).prodMap s) ∘ₗ
        (a.symm.symm : ((E × R) × R) →ₗ[ℝ] E × (R × R)) := rfl
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  let b : Basis (Fin 1 ⊕ Fin 1) ℝ (R × R) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hm : LinearMap.toMatrix b b s =
      Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 0 := by
    ext (i | i) (j | j) <;>
      simp [b, s, LinearMap.toMatrix_apply, Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
      exact (EuclideanSpace.basisFun_repr (Fin 1) ℝ _ _).trans (by simp)
  rw [hm, ← Matrix.det_reindex_self finSumFinEquiv, Matrix.det_fin_two]
  simp [finSumFinEquiv, Matrix.fromBlocks, Fin.addCases]

/-- Two orientations of a line are equal or opposite; products with them change accordingly, so
exchanging two lines reverses the product with any orientations of them. -/
theorem preservesOrientation_shuffleLinear (o : Orientation ℝ E (Fin (finrank ℝ E)))
    (a b : Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
    PreservesOrientation (shuffleLinear E).toLinearMap (prodOrientation (prodOrientation o a) b)
      (-prodOrientation (prodOrientation o b) a) := by
  have key : ∀ e, PreservesOrientation (shuffleLinear E).toLinearMap
      (prodOrientation (prodOrientation o e) e) (-prodOrientation (prodOrientation o e) e) := by
    intro e
    have hb : Function.Bijective (shuffleLinear E).toLinearMap :=
      ⟨fun p q h ↦ by
        obtain ⟨⟨p₁, p₂⟩, p₃⟩ := p; obtain ⟨⟨q₁, q₂⟩, q₃⟩ := q
        simp [shuffleLinear] at h; simp [h],
      fun p ↦ ⟨((p.1.1, p.2), p.1.2), rfl⟩⟩
    refine (preservesOrientation_or_neg hb _ _).resolve_left fun h ↦ ?_
    rw [preservesOrientation_self_iff_det_pos, det_shuffleLinear] at h
    linarith
  rcases Orientation.eq_or_eq_neg a b (Fintype.card_fin _) with rfl | rfl
  · exact key a
  · have h := key b
    rw [prodOrientation_neg_right o b, prodOrientation_neg_left,
      prodOrientation_neg_right (prodOrientation o b) b]
    exact preservesOrientation_neg_iff.2 h

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 1) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 1) B]

variable (I M A B) in
/-- The exchange of the last two factors, as a diffeomorphism. -/
def shuffleDiffeomorph :
    ((M × A) × B) ≃ₘ^∞⟮(I.prod (𝓡∂ 1)).prod (𝓡∂ 1), (I.prod (𝓡∂ 1)).prod (𝓡∂ 1)⟯
      ((M × B) × A) where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
    (contMDiff_snd.comp contMDiff_fst)
  contMDiff_invFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
    (contMDiff_snd.comp contMDiff_fst)

variable [IsManifold I 1 M] [IsManifold (𝓡∂ 1) 1 A] [IsManifold (𝓡∂ 1) 1 B]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold (𝓡∂ 1) 1 A] [IsManifold (𝓡∂ 1) 1 B] in
theorem differential_shuffleDiffeomorph (p : (M × A) × B) :
    differential ((I.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((I.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      (shuffleDiffeomorph I M A B) p = shuffleLinear E := by
  have h₁ := (hasMFDerivAt_fst (I := I) (I' := 𝓡∂ 1) p.1).comp p
    (hasMFDerivAt_fst (I := I.prod (𝓡∂ 1)) (I' := 𝓡∂ 1) p)
  have h₂ := hasMFDerivAt_snd (I := I.prod (𝓡∂ 1)) (I' := 𝓡∂ 1) p
  have h₃ := (hasMFDerivAt_snd (I := I) (I' := 𝓡∂ 1) p.1).comp p
    (hasMFDerivAt_fst (I := I.prod (𝓡∂ 1)) (I' := 𝓡∂ 1) p)
  exact ((h₁.prodMk h₂).prodMk h₃).mfderiv

/-- Exchanging two one-dimensional factors reverses orientation. -/
theorem isOrientationReversing_shuffleDiffeomorph (o : ManifoldOrientation I M)
    (a : ManifoldOrientation (𝓡∂ 1) A) (b : ManifoldOrientation (𝓡∂ 1) B) :
    IsOrientationReversing ((o.prod a).prod b) ((o.prod b).prod a)
      (shuffleDiffeomorph I M A B) := fun p ↦ by
  show PreservesOrientation (differential ((I.prod (𝓡∂ 1)).prod (𝓡∂ 1))
    ((I.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (shuffleDiffeomorph I M A B) p).toLinearMap _ _
  rw [differential_shuffleDiffeomorph]
  exact preservesOrientation_shuffleLinear (o.orient p.1.1) (a.orient p.1.2) (b.orient p.2)

end Canon
