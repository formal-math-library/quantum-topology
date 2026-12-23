import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Directions along the boundary of an oriented surface

The signs of an orientation of a surface say in which direction of its charts the boundary runs. A
map of surfaces that preserves the orientation keeps this direction.

## Main results

* `Supplements.sign_mul_sign_mul_det_pos`: the determinant of such a map.
* `Supplements.exists_pos_sign_mul_mfderiv`: directions along the boundary.
-/

open Manifold Module
open scoped Manifold ContDiff

namespace Supplements

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E H'} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {f : M → M'} {x : M}

omit [FiniteDimensional ℝ E] in
/-- The sign of an orientation is `1` or `-1`. -/
theorem orientation_sign_mul_self (o : Manifold.Orientation I M)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (x : M) : o.sign w x * o.sign w x = 1 := by
  unfold Manifold.Orientation.sign
  split_ifs <;> norm_num

/-- The determinant of a map that preserves the orientation has the sign of the orientations at the
point and at its image. -/
theorem sign_mul_sign_mul_det_pos (h : o.PreservesAt o' f x)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    0 < o.sign w x * o'.sign w (f x) * (show E →L[ℝ] E from mfderiv I I' f x).det := by
  classical
  obtain ⟨A, hA, ho⟩ := h
  let A' : E ≃ₗ[ℝ] E := A
  have hdet : (show E →L[ℝ] E from mfderiv I I' f x).det = LinearMap.det (A' : E →ₗ[ℝ] E) :=
    congrArg LinearMap.det (LinearMap.ext fun v => (hA v).symm)
  have key (A : E ≃ₗ[ℝ] E) (v v' : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
      (h : _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A v) = v') :
      0 < (if v = w then (1 : ℝ) else -1) * (if v' = w then 1 else -1) *
        LinearMap.det (A : E →ₗ[ℝ] E) := by
    rcases v'.eq_or_eq_neg v (Fintype.card_fin _) with rfl | rfl
    · have h1 := (Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A _ v').1 h
      split_ifs <;> simpa
    · have h1 := (Manifold.Orientation.PreservesAt.reindex_map_eq_neg_iff A _ v).1 h
      rcases v.eq_or_eq_neg w (Fintype.card_fin _) with rfl | rfl
      · rw [if_pos rfl, if_neg (Module.Ray.ne_neg_self v).symm]
        linarith
      · rw [if_neg (Module.Ray.ne_neg_self w).symm, if_pos (neg_neg w)]
        linarith
  rw [hdet]
  exact key A' _ _ ho

end Manifold

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) 1 X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) 1 Y] {o : Manifold.Orientation (𝓡∂ 2) X} {o' : Manifold.Orientation (𝓡∂ 2) Y}

/-- **Directions along the boundary.** A map of oriented surfaces that preserves the orientation, at
a boundary point with a boundary point as image, keeps the direction along the boundary. -/
theorem exists_pos_sign_mul_mfderiv {f : X → Y} {x : X} (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x)
    (hx : (𝓡∂ 2).IsBoundaryPoint x) (hy : (𝓡∂ 2).IsBoundaryPoint (f x)) (ho : o.PreservesAt o' f x)
    (w : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 →
      o'.sign w (f x) * (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) f x v) 1 =
        c * (o.sign w x * v 1) := by
  have hbij : Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x) := by
    obtain ⟨A, hA, -⟩ := id ho
    exact (funext hA : ⇑A = _) ▸ A.bijective
  have hdet := sign_mul_sign_mul_det_pos ho w
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) f x
  have hneg : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 < 0 → D v 0 < 0 := fun v hv =>
    ((isOutwardPointing_iff_apply_zero_neg _ _).1 (IsOutwardPointing.map_mfderiv hf hbij hy
      ((isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hx, hv⟩))).2
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hlin (r : ℝ) : r * D e₁ 0 < D e₀ 0 := by
    have h := hneg (r • e₁ - e₀) (by simp [e₀, e₁])
    rwa [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_neg] at h
  have hb : D e₁ 0 = 0 := by
    by_contra hb
    have h := hlin (D e₀ 0 / D e₁ 0)
    rw [div_mul_cancel₀ _ hb] at h
    exact h.false
  have ha : 0 < D e₀ 0 := by simpa using hlin 0
  rw [det_plane_eq_mul_of_apply_single_one_zero D hb, mul_left_comm] at hdet
  refine ⟨_, (mul_pos_iff_of_pos_left ha).1 hdet, fun v hv => ?_⟩
  have hv' : v = v 1 • e₁ := by
    ext i
    fin_cases i <;> simp [hv, e₁]
  have h : D v 1 = v 1 * D e₁ 1 := by
    conv_lhs => rw [hv', map_smul, PiLp.smul_apply, smul_eq_mul]
  change o'.sign w (f x) * D v 1 = _
  rw [h]
  linear_combination -(o'.sign w (f x) * D e₁ 1 * v 1) * orientation_sign_mul_self o w x

end Supplements
