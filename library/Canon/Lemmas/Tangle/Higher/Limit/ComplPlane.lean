/-
Complementary planes.
-/
import Canon.Lemmas.Analysis.InnerProductSpace.RangeProjection
import Canon.Topology.Grassmannian

/-!
# Complementary planes

## Main definitions

* `HigherTangle.complPlane`: the orthogonal complement of the range of an injective map.
-/

open ContinuousLinearMap Module RangeProjection

namespace HigherTangle

variable {c : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The orthogonal complement of the range of an injective map, as a point of the Grassmannian. -/
noncomputable def complPlane (A : W →L[ℝ] V) (hA : Function.Injective A)
    (hd : finrank ℝ V = c + finrank ℝ W) : RealGrassmannian c V :=
  ⟨1 - RangeProjection.proj A, (isStarProjection_proj hA).one_sub, by
    obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 (isStarProjection_proj hA)
    have hr : finrank ℝ K = finrank ℝ W := by
      rw [← finrank_range_proj hA, hPK, Submodule.range_starProjection]
    rw [hPK, ← Submodule.starProjection_orthogonal', Submodule.range_starProjection]
    have := K.finrank_add_finrank_orthogonal
    omega⟩

/-- The operator of the complementary plane. -/
theorem complPlane_val (A : W →L[ℝ] V) (hA : Function.Injective A)
    (hd : finrank ℝ V = c + finrank ℝ W) :
    (complPlane A hA hd).1 = 1 - RangeProjection.proj A :=
  rfl

/-- The complementary plane is the orthogonal complement of the range. -/
theorem toSubmodule_complPlane (A : W →L[ℝ] V) (hA : Function.Injective A)
    (hd : finrank ℝ V = c + finrank ℝ W) : (complPlane A hA hd).toSubmodule = A.rangeᗮ := by
  rw [RealGrassmannian.toSubmodule, complPlane_val, proj_eq_starProjection hA,
    ← Submodule.starProjection_orthogonal', Submodule.range_starProjection]

/-- The complementary plane depends continuously on the map. -/
theorem continuous_complPlane {X : Type*} [TopologicalSpace X] {A : X → W →L[ℝ] V}
    (hA : Continuous A) (hi : ∀ x, Function.Injective (A x))
    (hd : finrank ℝ V = c + finrank ℝ W) : Continuous fun x => complPlane (A x) (hi x) hd :=
  (continuous_const.sub (continuous_proj hA hi)).subtype_mk _

end HigherTangle
