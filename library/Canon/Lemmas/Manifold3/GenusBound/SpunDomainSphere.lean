/-
The spun disc is the 3-sphere.
-/
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainSlice

/-!
# The spun disc is the 3-sphere

For no holes the spun domain is the unit sphere `x² + y² + ‖v‖² = 1` of `ℝ² × ℝ²`, so it is
diffeomorphic to the unit sphere of `ℝ⁴` by listing the coordinates.

## Main results

* `Manifold3.GenusBound.spunDiscDiffeomorph g`: this diffeomorphism.
-/

open scoped Manifold ContDiff
open Module Manifold Manifold.SpunDomain

noncomputable section

namespace Manifold3.GenusBound

/-- The four coordinates of a point of `ℝ² × ℝ²`. -/
def listCoord (q : Ambient) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q.1 0, q.1 1, q.2 0, q.2 1]

/-- The point of `ℝ² × ℝ²` with four given coordinates. -/
def splitCoord (w : EuclideanSpace ℝ (Fin 4)) : Ambient :=
  (!₂[w 0, w 1], !₂[w 2, w 3])

/-- Listing the coordinates is smooth. -/
theorem contDiff_listCoord : ContDiff ℝ ∞ listCoord := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [listCoord, Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  · simpa [listCoord, Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  · simpa [listCoord, Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  · simpa [listCoord, Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd

/-- Splitting the coordinates is smooth. -/
theorem contDiff_splitCoord : ContDiff ℝ ∞ splitCoord := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 4) => w i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ContDiff.prodMk ?_ ?_ <;> refine (contDiff_piLp 2).2 fun i => ?_ <;> fin_cases i
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2
  · simpa using h 3

/-- A point of the spun disc has unit length. -/
theorem norm_listCoord_val {g : ℕ} (x : (isDefining_profileFun g ∅).Carrier) :
    ‖listCoord ((isDefining_profileFun g ∅).val x)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [listCoord, Real.norm_eq_abs, sq_abs]
  simpa using sum_sq_val x

/-- A point of the unit sphere of `ℝ⁴` lies on the spun disc. -/
theorem spinFun_splitCoord (g : ℕ) (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    spinFun (profileFun g ∅) (splitCoord w) = 0 := by
  have h := mem_sphere_zero_iff_norm.1 w.2
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp only [spinFun, profileFun_empty, splitCoord, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs]
  simp
  linarith

/-- **The spun disc is the unit sphere of `ℝ⁴`.** -/
def spunDiscDiffeomorph (g : ℕ) :
    (isDefining_profileFun g ∅).Carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4))
        1 where
  toFun x := ⟨listCoord ((isDefining_profileFun g ∅).val x),
    mem_sphere_zero_iff_norm.2 (norm_listCoord_val x)⟩
  invFun w := (isDefining_profileFun g ∅).point (splitCoord w) (spinFun_splitCoord g w)
  left_inv x := (isDefining_profileFun g ∅).val_injective (by
    rw [IsDefining.val_point]
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> rfl)
  right_inv w := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
  contMDiff_toFun := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact (contDiff_listCoord.contMDiff.comp
      (isDefining_profileFun g ∅).contMDiff_val).codRestrict_sphere _
  contMDiff_invFun := by
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    exact (isDefining_profileFun g ∅).contMDiff_of_comp_val
      (contDiff_splitCoord.contMDiff.comp contMDiff_coe_sphere)

end Manifold3.GenusBound
