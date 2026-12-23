/-
The normal of a projected surface-knot completes positive pairs to positive frames.
-/
import Canon.SurfaceKnot.Projection

/-!
# The normal and positive frames

The normal of the projected surface is determined, up to a positive factor, by the orientations: it
is orthogonal to the surface, and it makes a positive frame of three-space with the images of every
positive pair of tangent vectors.

## Main results

* `SurfaceKnot.orientation_eq_iff_det_pos`: a pair of tangent vectors is positive exactly when its
  images make a positive frame with the normal.
* `SurfaceKnot.exists_pos_smul_normal_iff`: the normal is the only orthogonal direction with this
  property.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Module

noncomputable section

namespace SurfaceKnot

section Linear

variable {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The cross product of the images of two vectors of the plane. -/
private def cross (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (crossProduct (⇑(L v)) (⇑(L w)))

/-- The determinant of the images of two vectors and a third one is the inner product of the third
with the cross product. -/
private theorem det_eq_inner_cross (v w : EuclideanSpace ℝ (Fin 2)) (n : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![L v, L w, n] = ⟪cross L v w, n⟫ := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [cross, Basis.toMatrix_apply, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The image of a vector in terms of those of the coordinate vectors. -/
private theorem map_eq (u : EuclideanSpace ℝ (Fin 2)) :
    L u = u 0 • L (EuclideanSpace.single 0 1) + u 1 • L (EuclideanSpace.single 1 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The cross product of the images is multiplied by the determinant when the vectors change. -/
private theorem cross_eq_smul (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    cross L (v 0) (v 1) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v •
      cross L (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  rw [cross, cross, map_eq (v 0), map_eq (v 1), Basis.det_apply, Matrix.det_fin_two]
  ext i
  fin_cases i <;> simp [Basis.toMatrix_apply, crossProduct] <;> ring

/-- The images of independent vectors under an injective map have a nonzero cross product. -/
private theorem cross_ne_zero (h : Function.Injective L)
    (v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    cross L (v 0) (v 1) ≠ 0 := by
  have hL : Function.Injective
      ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ₗ L.toLinearMap) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).injective.comp h
  have hv := v.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hL)
  rw [cross, ne_eq, ContinuousLinearEquiv.map_eq_zero_iff, ← ne_eq,
    crossProduct_ne_zero_iff_linearIndependent]
  have e : ![⇑(L (v 0)), ⇑(L (v 1))] =
      ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ₗ L.toLinearMap) ∘ v :=
    funext fun i => by fin_cases i <;> rfl
  exact e ▸ hv

/-- A vector orthogonal to the images is a multiple of the cross product. -/
private theorem norm_sq_smul_eq {v w : EuclideanSpace ℝ (Fin 2)}
    {n : EuclideanSpace ℝ (Fin 3)} (hv : ⟪L v, n⟫ = 0) (hw : ⟪L w, n⟫ = 0) :
    ‖cross L v w‖ ^ 2 • n = ⟪cross L v w, n⟫ • cross L v w := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hv hw ⊢
  set A := L v
  set B := L w
  have hX : ⇑(cross L v w) = ![A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2,
      A 0 * B 1 - A 1 * B 0] := cross_apply _ _
  rw [hX]
  ext i
  fin_cases i
  · simp [hX]
    linear_combination ((A 2 * B 0 - A 0 * B 2) * A 2 - (A 0 * B 1 - A 1 * B 0) * A 1) * hw -
      ((A 2 * B 0 - A 0 * B 2) * B 2 - (A 0 * B 1 - A 1 * B 0) * B 1) * hv
  · simp [hX]
    linear_combination ((A 0 * B 1 - A 1 * B 0) * A 0 - (A 1 * B 2 - A 2 * B 1) * A 2) * hw -
      ((A 0 * B 1 - A 1 * B 0) * B 0 - (A 1 * B 2 - A 2 * B 1) * B 2) * hv
  · simp [hX]
    linear_combination ((A 1 * B 2 - A 2 * B 1) * A 1 - (A 2 * B 0 - A 0 * B 2) * A 0) * hw -
      ((A 1 * B 2 - A 2 * B 1) * B 1 - (A 2 * B 0 - A 0 * B 2) * B 0) * hv

open Classical in
/-- The multiple of the cross product of the images of the coordinate vectors that fits an
orientation. -/
private def normalOf (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (if o = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation then (1 : ℝ) else -1) •
    cross L (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

private theorem exists_normalOf_eq (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ c : ℝ, (o = v.orientation ↔ 0 < c) ∧ normalOf o L = c • cross L (v 0) (v 1) := by
  classical
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hb
  have hd : b.det v ≠ 0 := (b.isUnit_det v).ne_zero
  have hv := b.orientation_eq_iff_det_pos v
  refine ⟨(if o = b.orientation then (1 : ℝ) else -1) / b.det v, ?_, ?_⟩
  · split_ifs with h
    · rw [h, hv, one_div, inv_pos]
    · rw [(b.orientation_eq_or_eq_neg o).resolve_left h, neg_div, one_div, neg_pos, inv_lt_zero,
        ← not_le, le_iff_lt_or_eq, ← hv, or_iff_left hd.symm, eq_comm,
        ← b.orientation_ne_iff_eq_neg, ne_comm]
  · rw [normalOf, cross_eq_smul v, smul_smul, ← hb, div_mul_cancel₀ _ hd]

private theorem orientation_eq_iff (h : Function.Injective L)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2))
    (v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    o = v.orientation ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![L (v 0), L (v 1), normalOf o L] := by
  obtain ⟨c, hc, hn⟩ := exists_normalOf_eq o v
  have := cross_ne_zero h v
  rw [hc, det_eq_inner_cross, hn, real_inner_smul_right, real_inner_self_eq_norm_sq,
    mul_pos_iff_of_pos_right (by positivity)]

/-- A positive multiple of the fitting normal is recognised by its positive frames. -/
private theorem exists_pos_smul_iff (h : Function.Injective L)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)) (n : EuclideanSpace ℝ (Fin 3)) :
    (∃ c : ℝ, 0 < c ∧ n = c • normalOf o L) ↔ (∀ u, ⟪L u, n⟫ = 0) ∧
      ∀ v : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)), o = v.orientation →
        0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![L (v 0), L (v 1), n] := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun u => ?_, fun v hv => ?_⟩
    · rw [normalOf, smul_smul, real_inner_smul_right, map_eq]
      refine mul_eq_zero_of_right _ ?_
      simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    · have h₁ := (orientation_eq_iff h o v).1 hv
      rw [det_eq_inner_cross] at h₁ ⊢
      rw [real_inner_smul_right]
      exact mul_pos hc h₁
  · rintro ⟨hn, hp⟩
    let v := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.adjustToOrientation o
    have hv : o = v.orientation := (Basis.orientation_adjustToOrientation _ _).symm
    obtain ⟨c, hc, he⟩ := exists_normalOf_eq o v
    have hX := cross_ne_zero h v
    have h₁ := hp v hv
    rw [det_eq_inner_cross] at h₁
    have h₂ := norm_sq_smul_eq (hn (v 0)) (hn (v 1))
    refine ⟨⟪cross L (v 0) (v 1), n⟫ / (‖cross L (v 0) (v 1)‖ ^ 2 * c),
      div_pos h₁ (mul_pos (by positivity) (hc.1 hv)), ?_⟩
    have hc' := (hc.1 hv).ne'
    rw [he, smul_smul, div_mul_eq_mul_div, mul_div_mul_right _ _ hc', div_eq_inv_mul, mul_smul,
      ← h₂, inv_smul_smul₀ (by positivity)]

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {K : SurfaceKnot M} {a : M}

variable (K a) in
/-- The differential of the projection read in the chart at a point is its intrinsic differential
there. -/
theorem mfderiv_shadow : mfderiv (𝓡 2) (𝓡 3) K.shadow a = K.shadowDeriv a := by
  have h : MDifferentiableAt (𝓡 2) (𝓡 3) K.shadow a :=
    (projection.contMDiff.comp K.contMDiff).mdifferentiableAt (by simp)
  refine h.mfderiv.trans ?_
  rw [show Set.range (𝓡 2) = Set.univ from (𝓡 2).range_eq_univ, fderivWithin_univ]
  rfl

/-- **Positive frames.**  A pair of tangent vectors is positive on the surface exactly when its
images under the projection make a positive frame of space with the normal. -/
theorem orientation_eq_iff_det_pos (h : Function.Injective (mfderiv (𝓡 2) (𝓡 3) K.shadow a))
    (v : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) a)) :
    _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a) (finCongr finrank_euclideanSpace_fin)
        (K.orientation.toFun a) = v.orientation ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![mfderiv (𝓡 2) (𝓡 3) K.shadow a (v 0), mfderiv (𝓡 2) (𝓡 3) K.shadow a (v 1),
          K.normal a] := by
  rw [mfderiv_shadow] at h ⊢
  exact orientation_eq_iff h _ v

/-- **The normal is the only such direction.**  A vector is a positive multiple of the normal
exactly when it is orthogonal to the projected surface and makes a positive frame of space with
the images of every positive pair of tangent vectors. -/
theorem exists_pos_smul_normal_iff (h : Function.Injective (mfderiv (𝓡 2) (𝓡 3) K.shadow a))
    (n : EuclideanSpace ℝ (Fin 3)) :
    (∃ c : ℝ, 0 < c ∧ n = c • K.normal a) ↔
      (∀ u, @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (mfderiv (𝓡 2) (𝓡 3) K.shadow a u) n = 0) ∧
        ∀ v : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) a),
          _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a) (finCongr finrank_euclideanSpace_fin)
              (K.orientation.toFun a) = v.orientation →
            0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
              ![mfderiv (𝓡 2) (𝓡 3) K.shadow a (v 0), mfderiv (𝓡 2) (𝓡 3) K.shadow a (v 1), n] := by
  rw [mfderiv_shadow] at h ⊢
  exact exists_pos_smul_iff h _ n

end SurfaceKnot

end
