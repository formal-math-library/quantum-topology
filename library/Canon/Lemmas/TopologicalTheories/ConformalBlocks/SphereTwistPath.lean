/-
Images of curves of the sphere along twists about the polar axis.
-/
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.IsotopyPath

/-!
# A path of complex structures on the sphere

On the sphere without marked points the twists with the angles `τ θ`, for `τ` real, are a smooth
family of diffeomorphisms, so the images of a curve under them are a smooth path.  Their complex
structures are carried over by the twists, so they change wherever the twist is not holomorphic.

## Main results

* `FarTopology.ConformalBlocks.SphereTwistPath.isSmoothPath_image`.
* `FarTopology.ConformalBlocks.SphereTwistPath.isImage_image`.
-/

open BordismB BordismB.MarkedSurface Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.SphereTwistPath

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The twist with the angle of the full twist times `τ`, on the sphere without marked points. -/
def twist (r : ∀ p : (∅ : Finset (ClosedOrientedManifold.sphere 2).carrier),
      Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier)))
    (τ : ℝ) : Morphism.MarkedDiffeo (markedSphere ∅ r) (markedSphere ∅ r) :=
  ⟨Manifold.sphereAxisTwist (fun t => τ * Surface.twistAngle (1 / 2) t)
      (contDiff_const.mul (Surface.contDiff_twistAngle _)),
    Morphism.isMarkedDiffeo_of_eventuallyEq_id (markedSphere ∅ r) _
      (Manifold.preserves_sphereAxisTwist _ (x₀ := sphereSouth) (by
        rw [sphereSouth_val_zero]
        filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -(1 / 2) by norm_num)] with t ht
        rw [Surface.twistAngle_of_le (by norm_num) ht.le, mul_zero, Real.cos_zero]))
      fun p hp => absurd hp (Finset.notMem_empty p)⟩

variable {r : ∀ p : (∅ : Finset (ClosedOrientedManifold.sphere 2).carrier),
  Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier))}

/-- The twist at time one is the full twist. -/
theorem twist_one_apply (x : (ClosedOrientedManifold.sphere 2).carrier) :
    ((twist r 1).1 x).1 = Surface.axisTwist (Surface.twistAngle (1 / 2)) x.1 := by
  show Surface.axisTwist (fun t => 1 * Surface.twistAngle (1 / 2) t) x.1 = _
  simp only [one_mul]

/-- The twist at time zero is the identity. -/
theorem twist_zero_apply (x : (ClosedOrientedManifold.sphere 2).carrier) : (twist r 0).1 x = x :=
  Manifold.sphereAxisTwist_apply_of_cos_eq_one (θ := fun t => 0 * Surface.twistAngle (1 / 2) t)
    (contDiff_const.mul (Surface.contDiff_twistAngle _)) (by simp)

/-- Twists of three-space with the angles `τ θ` are smooth in time and point. -/
theorem contDiff_axisTwist_smul {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin (2 + 1)) =>
      Surface.axisTwist (fun t => q.1 * θ t) q.2 := by
  rw [contDiff_euclidean]
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1 * θ (q.2 0) :=
    contDiff_fst.mul (hθ.comp (hx 0))
  intro i
  simp only [Surface.axisTwist_apply]
  fin_cases i
  · exact hx 0
  · exact (h.cos.mul (hx 1)).sub (h.sin.mul (hx 2))
  · exact (h.sin.mul (hx 1)).add (h.cos.mul (hx 2))

/-- Twists of the sphere with the angles `τ θ` are smooth in time and point. -/
theorem contMDiff_sphereTwist {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
        Manifold.sphereAxisTwistEquiv (fun t => q.1 * θ t) q.2 := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
        (q.2 : EuclideanSpace ℝ (Fin (2 + 1))) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2)).comp contMDiff_snd
  exact ((contDiff_axisTwist_smul hθ).comp_contMDiff
    (contMDiff_fst.prodMk_space hs)).codRestrict_sphere fun q =>
      (Manifold.sphereAxisTwistEquiv (fun t => q.1 * θ t) q.2).2

/-- The twists depend smoothly on time and point. -/
theorem contMDiff_twist : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : ℝ × (markedSphere ∅ r).surface.carrier => (twist r q.1).1 q.2 :=
  contMDiff_sphereTwist (Surface.contDiff_twistAngle (1 / 2))

/-- **The images of a curve along the twists form a smooth path.** -/
theorem isSmoothPath_image {m : ℕ} (c : PointedCurve (markedSphere ∅ r) m) :
    PointedCurve.IsSmoothPath fun τ => c.image (twist r τ) :=
  c.isSmoothPath_isotopy contMDiff_twist

/-- At each time the curve of the path is the image, so its complex structure is carried over by
the twist. -/
theorem isImage_image {m : ℕ} (c : PointedCurve (markedSphere ∅ r) m) (τ : ℝ) :
    PointedCurve.IsImage (twist r τ) c (c.image (twist r τ)) :=
  c.isImage_image _

end FarTopology.ConformalBlocks.SphereTwistPath

end
