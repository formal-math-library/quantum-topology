import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Skein.Grading
import Canon.Lemmas.Port.Skein.SpaceWindow
import Canon.Lemmas.Port.Skein.Torus.Squash
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map

/-!
# Positive embeddings from maps defined near the origin

An open embedding of space is positive when it preserves orientations, and one point suffices. A
map with bijective differential near the origin gives positive embeddings by bringing space into
a small window, after reversing the third coordinate if need be.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Port.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- An orientation preserving smooth injective map of space is a positive embedding. -/
lemma isPositiveEmbedding_of_isOrientationPreserving (hsm : ContMDiff (𝓡 3) I ∞ φ)
    (hinj : Injective φ) (ho : IsOrientationPreserving (standardOrientation 3) o φ) :
    IsPositiveEmbedding o φ := by
  have h := IsPositiveEmbedding.comp (o := standardOrientation 3) (φ := id)
    ⟨Topology.IsOpenEmbedding.id, contDiff_id.contMDiff, finrank_euclideanSpace_fin,
      Closure.isPositiveFrame_id _⟩ hsm hinj ho
  exact h

/-- The window of half width about `3 δ` horizontally and `3 |μ|` vertically, which is linear on
the model cube. -/
def boxMap (δ μ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[δ * Torus.squash (p 0), δ * Torus.squash (p 1), μ * Torus.squash (p 2)]

lemma abs_boxMap_lt {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    |boxMap δ μ p 0| < 3 * |δ| ∧ |boxMap δ μ p 1| < 3 * |δ| ∧ |boxMap δ μ p 2| < 3 * |μ| := by
  have h : ∀ {c : ℝ}, c ≠ 0 → ∀ x, |c * Torus.squash x| < 3 * |c| := fun hc x => by
    rw [abs_mul, mul_comm (3 : ℝ)]
    exact mul_lt_mul_of_pos_left (Torus.squash_abs_lt x) (abs_pos.2 hc)
  exact ⟨h hδ _, h hδ _, h hμ _⟩

lemma injective_boxMap {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) : Injective (boxMap δ μ) := by
  intro p q h
  have e : ∀ i, boxMap δ μ p i = boxMap δ μ q i := fun i => by rw [h]
  ext i
  fin_cases i
  · exact Torus.squash_injective (mul_left_cancel₀ hδ (by simpa [boxMap] using e 0))
  · exact Torus.squash_injective (mul_left_cancel₀ hδ (by simpa [boxMap] using e 1))
  · exact Torus.squash_injective (mul_left_cancel₀ hμ (by simpa [boxMap] using e 2))

lemma contDiff_boxMap (δ μ : ℝ) : ContDiff ℝ ∞ (boxMap δ μ) := by
  have h : ∀ (c : ℝ) (i : Fin 3), ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      c * Torus.squash (p i) := fun c i =>
    contDiff_const.mul (Torus.contDiff_squash.comp (by fun_prop))
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  exacts [h δ 0, h δ 1, h μ 2]

lemma fderiv_boxMap_apply (δ μ : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (boxMap δ μ) p v = !₂[δ * deriv Torus.squash (p 0) * v 0,
      δ * deriv Torus.squash (p 1) * v 1, μ * deriv Torus.squash (p 2) * v 2] := by
  have hd := ((contDiff_boxMap δ μ).differentiable (by simp) p).hasFDerivAt
  ext i
  have hi : HasFDerivAt (fun q => boxMap δ μ q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (boxMap δ μ) p)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have key : ∀ (c : ℝ) (j : Fin 3), HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) =>
      c * Torus.squash (q j)) ((c * deriv Torus.squash (p j)) • EuclideanSpace.proj (𝕜 := ℝ)
        j) p := by
    intro c j
    have := ((Torus.contDiff_squash.differentiable (by simp) (p j)).hasDerivAt.const_mul c)
    exact this.comp_hasFDerivAt (f := fun q : EuclideanSpace ℝ (Fin 3) => q j) p
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  fin_cases i
  · exact DFunLike.congr_fun (hi.unique (by simpa [boxMap] using key δ 0)) v
  · exact DFunLike.congr_fun (hi.unique (by simpa [boxMap] using key δ 1)) v
  · exact DFunLike.congr_fun (hi.unique (by simpa [boxMap] using key μ 2)) v

lemma bijective_fderiv_boxMap {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : μ ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (fderiv ℝ (boxMap δ μ) p) := by
  have hinj : Injective (fderiv ℝ (boxMap δ μ) p) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [fderiv_boxMap_apply] at hv
    ext i
    have e : ∀ j, (!₂[δ * deriv Torus.squash (p 0) * v 0, δ * deriv Torus.squash (p 1) * v 1,
        μ * deriv Torus.squash (p 2) * v 2] : EuclideanSpace ℝ (Fin 3)) j = 0 := fun j => by
      rw [hv]; rfl
    fin_cases i
    · simpa [hδ, (Torus.deriv_squash_pos _).ne'] using e 0
    · simpa [hδ, (Torus.deriv_squash_pos _).ne'] using e 1
    · simpa [hμ, (Torus.deriv_squash_pos _).ne'] using e 2
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (boxMap δ μ) p).toLinearMap) hinj⟩

lemma preservesOrientationAt_boxMap {δ μ : ℝ} (hδ : δ ≠ 0) (hμ : 0 < μ) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (boxMap δ μ) 0 := by
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, fderiv_boxMap_apply, b,
    Torus.deriv_squash_eq_one]
  nlinarith [mul_pos (mul_self_pos.2 hδ) hμ]

end Port.Skein
