import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The standard orientation of spheres

The unit sphere in `ℝⁿ⁺¹` is oriented as the boundary of the ball, outward normal first.
-/

noncomputable section

open Module Set Filter Metric
open scoped Manifold Topology ContDiff

namespace Port

/-- The unit sphere in `ℝⁿ⁺¹`, a smooth `n`-manifold. -/
abbrev UnitSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

section Sphere

variable {n : ℕ}

/-- The map sending `(t, v)` to `t x + dι v` at a point `x` of the sphere, `ι` the inclusion. -/
def sphereNormalMap (x : UnitSphere n) :
    ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))).coprod
    (differential (𝓡 n) (𝓡 (n + 1))
      (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) x)

theorem bijective_sphereNormalMap (x : UnitSphere n) : Function.Bijective (sphereNormalMap x) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hinj : Function.Injective (sphereNormalMap x).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨t, v⟩ h
    have hx : (x : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hv : differential (𝓡 n) (𝓡 (n + 1))
        (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) x v ∈
        (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) x]
      exact ⟨v, rfl⟩
    have h' : t • (x : EuclideanSpace ℝ (Fin (n + 1))) + differential (𝓡 n) (𝓡 (n + 1))
        (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) x v = 0 := h
    have ht : t = 0 := by
      have := congrArg (inner ℝ (x : EuclideanSpace ℝ (Fin (n + 1)))) h'
      rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv] at this
      simpa [real_inner_smul_right, inner_self_eq_zero, hx] using this
    rw [ht, zero_smul, zero_add] at h'
    have : v = 0 := injective_mvfderiv_subtypeVal_sphere x (h'.trans (map_zero _).symm)
    simp [ht, this]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, add_comm])).1 hinj⟩

open scoped Classical in
/-- The orientation of the tangent space at a point of the sphere: a frame is positive when the
outward normal followed by its image is positive in `ℝⁿ⁺¹`. -/
def sphereTangentOrientation (x : UnitSphere n) :
    Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  if PreservesOrientation (sphereNormalMap x).toLinearMap
      (prodOrientation realOrientation (euclideanOrientation n)) (euclideanOrientation (n + 1))
  then euclideanOrientation n else -euclideanOrientation n

theorem preservesOrientation_sphereNormalMap (x : UnitSphere n) :
    PreservesOrientation (sphereNormalMap x).toLinearMap
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (euclideanOrientation (n + 1)) := by
  classical
  unfold sphereTangentOrientation
  split_ifs with h
  · exact h
  · rw [prodOrientation_neg_right]
    have h' := preservesOrientation_neg_iff.2
      ((preservesOrientation_or_neg (bijective_sphereNormalMap x) _ _).resolve_left h)
    convert h' using 1
    exact (neg_neg (euclideanOrientation (n + 1))).symm

theorem continuousAt_sphereNormalMap_comp (x : UnitSphere n) :
    ContinuousAt (fun y => (sphereNormalMap y).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 n) x y y))) x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : ContMDiff (𝓡 n) (𝓡 (n + 1)) 1
      (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) := contMDiff_coe_sphere
  have hC : ∀ᶠ y in 𝓝 x, inTangentCoordinates (𝓡 n) (𝓡 (n + 1)) id
      (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1)))
      (mfderiv (𝓡 n) (𝓡 (n + 1))
        (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1)))) x y =
      (differential (𝓡 n) (𝓡 (n + 1))
        (Subtype.val : UnitSphere n → EuclideanSpace ℝ (Fin (n + 1))) y).comp
        (tangentCoordChange (𝓡 n) x y y) := by
    filter_upwards [eventually_inTangentCoordinates_eq (I := 𝓡 n) (J := 𝓡 (n + 1))
      hι.continuous.continuousAt (x := x)] with y hy
    rw [hy, tangentCoordChange, tangentBundleCore_coordChange_model_space,
      ContinuousLinearMap.id_comp]
  have hDC := ((hι x).mfderiv_const (m := 0) (by simp)).continuousAt.congr hC
  have h₁ := (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin (n + 1)))).continuous.continuousAt.comp
      (hι.continuous.continuousAt (x := x))).clm_comp
        (continuousAt_const (y := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))))).add
      (hDC.clm_comp
        (continuousAt_const (y := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))))
  exact h₁.congr (Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => rfl)

theorem eventually_preserves_sphereTangentOrientation (x : UnitSphere n) : ∀ᶠ y in 𝓝 x,
    PreservesOrientation (tangentCoordChange (𝓡 n) y x y).toLinearMap
      (sphereTangentOrientation y) (sphereTangentOrientation x) := by
  have heq : (sphereNormalMap x).comp
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (tangentCoordChange (𝓡 n) x x x)) =
      sphereNormalMap x := by
    have h1 : tangentCoordChange (𝓡 n) x x x = ContinuousLinearMap.id ℝ _ :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_self (mem_extChartAt_source x)
    rw [h1]
    rfl
  have hmem := (isOpen_setOf_preservesOrientation _ _).mem_nhds
    (show sphereNormalMap x ∈ {L : _ →L[ℝ] _ | PreservesOrientation L.toLinearMap
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (euclideanOrientation (n + 1))} from preservesOrientation_sphereNormalMap x)
  rw [← heq] at hmem
  filter_upwards [(continuousAt_sphereNormalMap_comp x).preimage_mem_nhds hmem,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x)]
    with y hy hys
  have h₁ : PreservesOrientation ((sphereNormalMap y).toLinearMap ∘ₗ
      LinearMap.id.prodMap (tangentCoordChange (𝓡 n) x y y).toLinearMap)
      (prodOrientation realOrientation (sphereTangentOrientation x))
      (euclideanOrientation (n + 1)) := hy
  have h₂ := (preservesOrientation_sphereNormalMap y).of_comp_left h₁
  have hbij : Function.Bijective (tangentCoordChange (𝓡 n) x y y).toLinearMap :=
    Function.bijective_iff_has_inverse.2 ⟨tangentCoordChange (𝓡 n) y x y,
      fun v => tangentCoordChange_symm (mem_chart_source _ y) hys v,
      fun v => tangentCoordChange_symm hys (mem_chart_source _ y) v⟩
  rcases preservesOrientation_or_neg hbij (sphereTangentOrientation x)
    (sphereTangentOrientation y) with h | h
  · exact h.symm fun v => tangentCoordChange_symm hys (mem_chart_source _ y) v
  · have h3 := (preservesOrientation_id realOrientation).prodMap h
    rw [prodOrientation_neg_right] at h3
    exact absurd h3 h₂.not_neg

/-- The standard orientation of the unit sphere in `ℝⁿ⁺¹`, as the boundary of the ball: the
outward normal `x` followed by a positive frame of the tangent space at `x` is positive.

-/
def ManifoldOrientation.sphere (n : ℕ) : ManifoldOrientation (𝓡 n) (UnitSphere n) where
  orient := sphereTangentOrientation
  eventually_preserves := eventually_preserves_sphereTangentOrientation

end Sphere

end Port
