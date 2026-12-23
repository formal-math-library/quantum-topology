/-
Fields of planes of a three-manifold that are complex line bundles.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.RefinedNotions.ChernValue.PlaneBundle
import Canon.Lemmas.SeibergWitten.ChernFormClosed.Basic
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Manifold.Orientation

/-!
# Fields of planes of a three-manifold

A field of planes transverse to a vector field `u` of an oriented three-manifold is a complex line
bundle.  In a frame of the manifold its first Chern class is the pull-back of the first Chern class
of the tangent planes of the sphere by the direction of `u`.

## Main definitions

* `RefinedNotions.IsPlaneField`: a complex line bundle is a field of planes transverse to `u`.

## Main results

* `RefinedNotions.IsPlaneField.isChernClass_eq_map`.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)]
  [TopologicalSpace (TotalSpace ℂ V)]

/-- The complex line bundle `V` is, by the real linear maps `Φ y`, a field of planes transverse to
the vector field `u`, with the orientation that `u` completes. -/
structure IsPlaneField (o : Manifold.Orientation (𝓡 3) Y) (u : (y : Y) → TangentSpace (𝓡 3) y)
    (Φ : ∀ y, V y →ₗ[ℝ] TangentSpace (𝓡 3) y) : Prop where
  /-- The maps are continuous. -/
  continuous : Continuous fun v : TotalSpace ℂ V =>
    (⟨v.proj, Φ v.proj v.snd⟩ : TangentBundle (𝓡 3) Y)
  /-- The field `u`, a vector and its product with `i` are a positive basis. -/
  exists_basis : ∀ (y : Y) (v : V y), v ≠ 0 → ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y),
    ⇑b = ![u y, Φ y v, Φ y (Complex.I • v)] ∧
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
  (hu0 : ∀ y, u y ≠ 0)

include hu0 in
/-- The direction of a field without zeros is a unit vector. -/
theorem norm_toLp_direction (y : Y) : ‖WithLp.toLp 2 (SeibergWitten.direction he u y)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simpa using SeibergWitten.sum_direction_sq he u (hu0 y)

/-- The direction of a smooth field without zeros in a frame, as a map to the sphere. -/
def directionMap : C(Y, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun y := ⟨WithLp.toLp 2 (SeibergWitten.direction he u y),
    mem_sphere_zero_iff_norm.2 (norm_toLp_direction he hu0 y)⟩
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
    (SeibergWitten.contMDiff_direction he u hu hu0).continuous).subtype_mk _

/-- The direction is smooth. -/
theorem contMDiff_directionMap : ContMDiff (𝓡 3) (𝓡 2) ∞ (directionMap he hu hu0) :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
    (SeibergWitten.contMDiff_direction he u hu hu0)).codRestrict_sphere _

/-- The coordinates of the tangent vectors in a frame. -/
def frameVector (y : Y) : TangentSpace (𝓡 3) y →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ
    (he.toBasisAt (mem_univ y)).equivFun.toLinearMap

/-- A field and two vectors are a basis with the orientation of the frame exactly when the direction
of the field and the coordinates of the vectors are a positive basis. -/
theorem det_toBasisAt_pos_iff (y : Y) (p q : TangentSpace (𝓡 3) y) :
    0 < (he.toBasisAt (mem_univ y)).det ![u y, p, q] ↔ 0 < (Matrix.of
      ![(directionMap he hu hu0 y).1, frameVector he y p, frameVector he y q]).det := by
  set B := he.toBasisAt (mem_univ y)
  have hS : 0 < ∑ i, B.repr (u y) i ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h => hu0 y ?_
    refine B.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm i (Finset.mem_univ i)))
  rw [← mul_pos_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 hS))]
  refine Eq.to_iff (congrArg _ ?_)
  rw [Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [directionMap, frameVector, SeibergWitten.direction, Basis.toMatrix_apply]
  ring

variable {o : Manifold.Orientation (𝓡 3) Y} {Φ : ∀ y, V y →ₗ[ℝ] TangentSpace (𝓡 3) y}

variable [∀ y, TopologicalSpace (V y)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]

/-- **The first Chern class of a field of planes** is the pull-back of the class of the tangent
planes of the sphere by the direction of the transverse field. -/
theorem IsPlaneField.isChernClass_eq_map (hΦ : IsPlaneField o u Φ)
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
    {c : singularCohomologyB ℤ Y ℤ 2}
    {c' : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hc : IsChernClass ℂ V 1 c) (hc' : IsChernClass ℂ sphereTangent.Fiber 1 c') :
    c = singularCohomologyB.map ℤ ℤ 2 (directionMap he hu hu0) c' := by
  refine isChernClass_eq_map_sphereTangent (directionMap he hu hu0)
    (A := fun y => frameVector he y ∘ₗ Φ y) ?_ (fun y v hv => ?_) hc hc'
  · refine (PiLp.continuous_toLp 2 _).comp (((contMDiff_frame_coeff_totalSpace he).continuous.comp
      hΦ.continuous).congr fun v => ?_)
    funext i
    simp [IsLocalFrameOn.coeff]
  · obtain ⟨b, hb, hbo⟩ := hΦ.exists_basis y v hv
    have h1 := (ho y).trans hbo.symm
    rw [Basis.orientation_reindex, Basis.orientation_reindex, EmbeddingLike.apply_eq_iff_eq,
      Basis.orientation_eq_iff_det_pos, hb] at h1
    exact (det_toBasisAt_pos_iff he hu hu0 y _ _).1 h1

end RefinedNotions
