/-
Translated and reflected open subsets of the oriented plane.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Translated and reflected open subsets of the oriented plane

An open subset `U` of a real normed space is a manifold, and a smooth map `f` of the space
restricts to a smooth map of `U` whose differential at a point is the derivative of `f`.  For
the standard orientation of `ℝⁿ` and an orientation of `U` for which the inclusion preserves
orientation, the restriction of `f` preserves orientation at a point exactly when the
determinant of the derivative of `f` there is positive.  This is worked out for the translations
`p ↦ p + c`, which preserve orientation, and, in the plane `ℝ²`, for the reflection
`p ↦ (p₀, -p₁)` in the horizontal axis, which reverses it.

## Main definitions and results

* `PlaneDiscs.preservesAt_comp_val_iff`, `PlaneDiscs.preservesAt_neg_comp_val_iff`: the
  restriction to `U` of a differentiable map of `ℝⁿ` preserves orientation at a point, to the
  standard orientation or to its opposite, exactly when the determinant of the derivative is
  positive or negative.
* `PlaneDiscs.shift U c`: the translation `p ↦ p + c` on the open subset `U`; it is smooth
  (`contMDiff_shift`), a topological embedding (`isEmbedding_shift`), preserves orientation
  (`preserves_shift`), and carries the ball of radius `r` about the origin to the ball of
  radius `r` about `c` (`range_shift_ball`).
* `PlaneDiscs.reflect U`: the reflection of the plane in its horizontal axis, on `U`; it is smooth
  (`contMDiff_reflect`) and a topological embedding (`isEmbedding_reflect`), its differential
  has determinant `-1` (`det_mfderiv_reflect`), it preserves orientation at no point
  (`not_preservesAt_reflect`) and it preserves orientation to the plane with the opposite
  orientation (`preserves_neg_reflect`).
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace PlaneDiscs

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (U : TopologicalSpace.Opens E)

/-- A smooth map of a normed space restricts to a smooth map of an open subset. -/
theorem contMDiff_comp_val {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun p : U ↦ f p :=
  hf.contMDiff.comp contMDiff_subtype_val

/-- The differential of the restriction to an open subset of a differentiable map of a normed
space is the derivative of the map. -/
theorem mfderiv_comp_val {f : E → E} (p : U) (hf : DifferentiableAt ℝ f p) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun p : U ↦ f p) p = fderiv ℝ f p := by
  have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) p
    hf.mdifferentiableAt
    ((contMDiff_subtype_val (n := 1) (U := U)).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h
  exact h.trans (ContinuousLinearMap.comp_id _)

/-- The translation `p ↦ p + c` of a normed space, on the open subset `U`. -/
def shift (c : E) : U → E := fun p ↦ (p : E) + c

omit [NormedSpace ℝ E] in
@[simp]
theorem shift_apply (c : E) (p : U) : shift U c p = (p : E) + c := rfl

theorem contMDiff_shift (c : E) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (shift U c) :=
  contMDiff_comp_val U (contDiff_id.add contDiff_const)

omit [NormedSpace ℝ E] in
theorem isEmbedding_shift (c : E) : Topology.IsEmbedding (shift U c) :=
  (Homeomorph.addRight c).isEmbedding.comp Topology.IsEmbedding.subtypeVal

theorem mfderiv_shift (c : E) (p : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (shift U c) p = ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_comp_val U (f := fun q ↦ q + c) p (differentiableAt_id.add_const c)
  rw [fderiv_add_const, fderiv_fun_id] at h
  exact h

omit [NormedSpace ℝ E] in
/-- The translate by `c` of the open ball of radius `r` about the origin is the open ball of
radius `r` about `c`. -/
theorem range_shift_ball (c : E) {r : ℝ} :
    range (shift ⟨ball 0 r, isOpen_ball⟩ c) = ball c r := by
  ext q
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    have hp' : ‖p‖ < r := by simpa using hp
    simpa [shift, mem_ball, dist_eq_norm] using hp'
  · intro hq
    have hq' : ‖q - c‖ < r := by simpa [mem_ball, dist_eq_norm] using hq
    exact ⟨⟨q - c, by simpa using hq'⟩, by simp [shift]⟩

end Translate

section Orientation

variable {n : ℕ}

/-- A map of `ℝⁿ` preserves the standard orientation at a point exactly when the determinant of
its derivative there is positive. -/
theorem euclidean_preservesAt_iff
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n) g x ↔
      0 < LinearMap.det
        (fderiv ℝ g x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff g x _ _).trans ?_
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h (Module.Ray.ne_neg_self _)
  · exact fun h => Or.inl ⟨h, rfl⟩

variable (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
  (oU : Manifold.Orientation (𝓡 n) U)

/-- For an orientation of an open subset `U` of `ℝⁿ` for which the inclusion preserves
orientation, the restriction to `U` of a differentiable map `g` of `ℝⁿ` preserves orientation
at a point exactly when the determinant of the derivative of `g` there is positive. -/
theorem preservesAt_comp_val_iff
    (hU : oU.Preserves (Manifold.Orientation.euclidean n)
      (Subtype.val : U → EuclideanSpace ℝ (Fin n)))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (p : U)
    (hg : DifferentiableAt ℝ g p) :
    oU.PreservesAt (Manifold.Orientation.euclidean n) (fun q : U ↦ g q) p ↔
      0 < LinearMap.det
        (fderiv ℝ g p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  have hval : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : U → EuclideanSpace ℝ (Fin n)) p :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [← euclidean_preservesAt_iff]
  constructor
  · intro h
    exact Manifold.Orientation.PreservesAt.of_comp_right (hU p) h hg.mdifferentiableAt hval
  · intro h
    exact Manifold.Orientation.PreservesAt.comp h (hU p) hg.mdifferentiableAt hval

/-- For an orientation of an open subset `U` of `ℝⁿ` for which the inclusion preserves
orientation, the restriction to `U` of a differentiable map `g` of `ℝⁿ` preserves orientation
at a point, to `ℝⁿ` with the opposite of its standard orientation, exactly when the determinant
of the derivative of `g` there is negative. -/
theorem preservesAt_neg_comp_val_iff
    (hU : oU.Preserves (Manifold.Orientation.euclidean n)
      (Subtype.val : U → EuclideanSpace ℝ (Fin n)))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (p : U)
    (hg : DifferentiableAt ℝ g p) :
    oU.PreservesAt (-Manifold.Orientation.euclidean n) (fun q : U ↦ g q) p ↔
      LinearMap.det
        (fderiv ℝ g p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) < 0 := by
  have hmf : mfderiv (𝓡 n) (𝓡 n) (fun q : U ↦ g q) p = fderiv ℝ g p := mfderiv_comp_val U p hg
  constructor
  · intro h
    have hne : LinearMap.det
        (fderiv ℝ g p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      obtain ⟨A, hA, -⟩ := h
      let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := A
      have hB : (fderiv ℝ g p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
          (B : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
        ext v
        have := hA v
        rw [hmf] at this
        exact this.symm ▸ rfl
      rw [hB]
      exact (LinearEquiv.isUnit_det' B).ne_zero
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exact absurd h ((preservesAt_comp_val_iff U oU hU p hg).2 hgt).not_neg
  · intro h
    have hbij : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (fun q : U ↦ g q) p) := by
      rw [hmf]
      exact (LinearMap.equivOfDetNeZero _ h.ne).bijective
    rcases Manifold.Orientation.preservesAt_or_neg oU (Manifold.Orientation.euclidean n) hbij
      with h1 | h1
    · exact absurd ((preservesAt_comp_val_iff U oU hU p hg).1 h1) (not_lt.2 h.le)
    · exact h1

/-- A translation preserves orientation, from any orientation of `U` for which the inclusion
preserves orientation to the standard orientation of `ℝⁿ`. -/
theorem preserves_shift (c : EuclideanSpace ℝ (Fin n))
    (hU : oU.Preserves (Manifold.Orientation.euclidean n)
      (Subtype.val : U → EuclideanSpace ℝ (Fin n))) :
    oU.Preserves (Manifold.Orientation.euclidean n) (shift U c) := by
  intro p
  refine (preservesAt_comp_val_iff U oU hU (g := fun q ↦ q + c) p
    (differentiableAt_id.add_const c)).2 ?_
  rw [fderiv_add_const, fderiv_fun_id]
  simp

end Orientation

section Reflect

/-- The reflection `p ↦ (p₀, -p₁)` of the plane in its horizontal axis, as a linear map. -/
def reflectL : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 !![1, 0; 0, -1])

@[simp]
theorem reflectL_apply_zero (p : EuclideanSpace ℝ (Fin 2)) : reflectL p 0 = p 0 := by
  simp [reflectL, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

@[simp]
theorem reflectL_apply_one (p : EuclideanSpace ℝ (Fin 2)) : reflectL p 1 = -p 1 := by
  simp [reflectL, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The reflection is an involution. -/
theorem reflectL_reflectL (p : EuclideanSpace ℝ (Fin 2)) : reflectL (reflectL p) = p := by
  ext i
  fin_cases i <;> simp

theorem det_reflectL : LinearMap.det reflectL.toLinearMap = -1 := by
  have h : reflectL.toLinearMap = Matrix.toLpLin 2 2 !![1, 0; 0, -1] := rfl
  rw [h, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  simp [Matrix.det_fin_two]

variable (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))

/-- The reflection of the plane in its horizontal axis, on the open subset `U`. -/
def reflect : U → EuclideanSpace ℝ (Fin 2) := fun p ↦ reflectL p

@[simp]
theorem reflect_apply (p : U) : reflect U p = reflectL p := rfl

theorem contMDiff_reflect : ContMDiff (𝓡 2) (𝓡 2) ∞ (reflect U) :=
  contMDiff_comp_val U reflectL.contDiff

theorem isEmbedding_reflect : Topology.IsEmbedding (reflect U) :=
  (Function.LeftInverse.isEmbedding reflectL_reflectL reflectL.continuous
    reflectL.continuous).comp Topology.IsEmbedding.subtypeVal

theorem mfderiv_reflect (p : U) : mfderiv (𝓡 2) (𝓡 2) (reflect U) p = reflectL := by
  have h := mfderiv_comp_val U (f := reflectL) p reflectL.differentiableAt
  rw [ContinuousLinearMap.fderiv] at h
  exact h

/-- The differential of the reflection has determinant `-1` at every point. -/
theorem det_mfderiv_reflect (p : U) :
    LinearMap.det (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 2) (𝓡 2) (reflect U) p).toLinearMap = -1 := by
  rw [mfderiv_reflect]
  exact det_reflectL

variable (oU : Manifold.Orientation (𝓡 2) U)

/-- The reflection preserves orientation at no point, from an orientation of `U` for which the
inclusion preserves orientation to the standard orientation of the plane. -/
theorem not_preservesAt_reflect
    (hU : oU.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2))) (p : U) :
    ¬ oU.PreservesAt (Manifold.Orientation.euclidean 2) (reflect U) p := by
  intro h
  have h1 := (preservesAt_comp_val_iff U oU hU (g := reflectL) p reflectL.differentiableAt).1 h
  rw [ContinuousLinearMap.fderiv, det_reflectL] at h1
  linarith

/-- The reflection preserves orientation, from an orientation of `U` for which the inclusion
preserves orientation to the plane with the opposite of its standard orientation. -/
theorem preserves_neg_reflect
    (hU : oU.Preserves (Manifold.Orientation.euclidean 2)
      (Subtype.val : U → EuclideanSpace ℝ (Fin 2))) :
    oU.Preserves (-Manifold.Orientation.euclidean 2) (reflect U) := by
  intro p
  refine (preservesAt_neg_comp_val_iff U oU hU (g := reflectL) p reflectL.differentiableAt).2 ?_
  rw [ContinuousLinearMap.fderiv, det_reflectL]
  norm_num

end Reflect

end PlaneDiscs
