import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Gnomonic charts of spheres

For an orthonormal basis `b` of a Euclidean space, the gnomonic chart of the unit sphere maps the
open hemisphere about `b 0` onto the tangent plane there, by projection from the centre.
-/

noncomputable section

open Metric Set Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  (b : OrthonormalBasis (Fin (n + 1)) ℝ E)

/-- The point `b 0 + ∑ uᵢ b (i + 1)` of the affine tangent plane at `b 0`. -/
def gnomonicPoint (u : EuclideanSpace ℝ (Fin n)) : E :=
  b.repr.symm (WithLp.toLp 2 (Fin.cons 1 u.ofLp))

theorem repr_gnomonicPoint (u : EuclideanSpace ℝ (Fin n)) :
    b.repr (gnomonicPoint b u) = WithLp.toLp 2 (Fin.cons 1 u.ofLp) :=
  b.repr.apply_symm_apply _

theorem gnomonicPoint_ne_zero (u : EuclideanSpace ℝ (Fin n)) : gnomonicPoint b u ≠ 0 := fun h => by
  have := congrArg (fun v => b.repr v 0) h
  simp [repr_gnomonicPoint] at this

/-- The point of the sphere above a point of the tangent plane. -/
def gnomonicSymm (u : EuclideanSpace ℝ (Fin n)) : sphere (0 : E) 1 :=
  Set.codRestrict (fun u => ‖gnomonicPoint b u‖⁻¹ • gnomonicPoint b u) _ (fun u => by
    simp [norm_smul, gnomonicPoint_ne_zero b u]) u

theorem coe_gnomonicSymm (u : EuclideanSpace ℝ (Fin n)) :
    (gnomonicSymm b u : E) = ‖gnomonicPoint b u‖⁻¹ • gnomonicPoint b u := rfl

theorem repr_gnomonicSymm_zero (u : EuclideanSpace ℝ (Fin n)) :
    b.repr (gnomonicSymm b u : E) 0 = ‖gnomonicPoint b u‖⁻¹ := by
  simp [coe_gnomonicSymm, repr_gnomonicPoint]

theorem repr_gnomonicSymm_succ (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    b.repr (gnomonicSymm b u : E) i.succ = ‖gnomonicPoint b u‖⁻¹ * u i := by
  simp [coe_gnomonicSymm, repr_gnomonicPoint]

theorem contDiff_gnomonicPoint {m : ℕ∞ω} : ContDiff ℝ m (gnomonicPoint b) := by
  refine b.repr.symm.toContinuousLinearEquiv.contDiff.comp ((contDiff_piLp 2).2 fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using contDiff_const
  · simpa using contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := j)

theorem continuous_gnomonicSymm : Continuous (gnomonicSymm b) :=
  Continuous.codRestrict (((contDiff_gnomonicPoint b (m := 0)).continuous.norm.inv₀
    fun u => norm_ne_zero_iff.2 (gnomonicPoint_ne_zero b u)).smul
      (contDiff_gnomonicPoint b (m := 0)).continuous) _

/-- The gnomonic projection as a function on the whole space. -/
def gnomonicMap (v : E) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => b.repr v i.succ / b.repr v 0

theorem contDiff_repr {m : ℕ∞ω} (i : Fin (n + 1)) : ContDiff ℝ m fun v => b.repr v i :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp b.repr.toContinuousLinearEquiv.contDiff

theorem contDiffOn_gnomonicMap {m : ℕ∞ω} :
    ContDiffOn ℝ m (gnomonicMap b) {v | 0 < b.repr v 0} :=
  (contDiffOn_piLp 2).2 fun i => (contDiff_repr b i.succ).contDiffOn.div
    (contDiff_repr b 0).contDiffOn fun _ hv => ne_of_gt hv

/-- The gnomonic chart of the unit sphere about `b 0`: the open hemisphere about `b 0` is mapped
by `z ↦ (⟪b (i + 1), z⟫ / ⟪b 0, z⟫)ᵢ` onto the whole of `ℝⁿ`. -/
def gnomonicChart : OpenPartialHomeomorph (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n)) where
  toFun z := gnomonicMap b z
  invFun := gnomonicSymm b
  source := {z | 0 < b.repr (z : E) 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' u _ := by
    have := norm_pos_iff.2 (gnomonicPoint_ne_zero b u)
    simpa [repr_gnomonicSymm_zero] using this
  left_inv' z hz := by
    have hz : 0 < b.repr (z : E) 0 := hz
    have hp : gnomonicPoint b (gnomonicMap b z) = (b.repr (z : E) 0)⁻¹ • (z : E) := by
      refine b.repr.injective (PiLp.ext fun i => ?_)
      rw [repr_gnomonicPoint, map_smul]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hz.ne']
      · simp [gnomonicMap, div_eq_inv_mul]
    refine Subtype.ext ?_
    rw [coe_gnomonicSymm, hp, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hz), inv_inv, smul_smul, mul_inv_cancel₀ hz.ne',
      one_smul]
  right_inv' u _ := by
    refine PiLp.ext fun i => ?_
    simp [gnomonicMap, repr_gnomonicSymm_succ, repr_gnomonicSymm_zero]
    rw [mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (gnomonicPoint_ne_zero b u)), one_mul]
  open_source := isOpen_lt continuous_const
    ((contDiff_repr b 0 (m := 0)).continuous.comp continuous_subtype_val)
  open_target := isOpen_univ
  continuousOn_toFun := (contDiffOn_gnomonicMap b (m := 0)).continuousOn.comp
    continuous_subtype_val.continuousOn fun _ hz => hz
  continuousOn_invFun := (continuous_gnomonicSymm b).continuousOn

theorem gnomonicChart_apply (z : sphere (0 : E) 1) (i : Fin n) :
    gnomonicChart b z i = b.repr (z : E) i.succ / b.repr (z : E) 0 := rfl

variable [Fact (finrank ℝ E = n + 1)]

theorem contMDiffOn_gnomonicChart :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ (gnomonicChart b) (gnomonicChart b).source :=
  (contDiffOn_gnomonicMap b).contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn fun _ hz => hz

theorem contMDiff_gnomonicSymm : ContMDiff (𝓡 n) (𝓡 n) ∞ (gnomonicSymm b) := by
  refine ContMDiff.codRestrict_sphere (contDiff_iff_contDiffAt.2 fun u => ?_).contMDiff _
  exact (((contDiff_gnomonicPoint b).contDiffAt.norm ℝ (gnomonicPoint_ne_zero b u)).inv
    (norm_ne_zero_iff.2 (gnomonicPoint_ne_zero b u))).smul (contDiff_gnomonicPoint b).contDiffAt

/-- Gnomonic charts belong to the smooth structure of the sphere. -/
theorem gnomonicChart_mem_maximalAtlas :
    gnomonicChart b ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (sphere (0 : E) 1) :=
  (gnomonicChart b).mem_maximalAtlas_of_contMDiffOn (contMDiffOn_gnomonicChart b)
    (contMDiff_gnomonicSymm b).contMDiffOn

end Canon

end
