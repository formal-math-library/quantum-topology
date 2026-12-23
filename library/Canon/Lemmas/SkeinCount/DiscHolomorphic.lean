/-
The equation of a holomorphic disc in the charts of the disc.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.SkeinCount.DiscModel

/-!
# Holomorphic discs in charts

A map of the closed unit disc is `J`-holomorphic if its derivative is complex linear in the charts of
the disc as a surface with boundary.

## Main result

* `SkeinsOnBranes.Disc.isHolomorphicOn_iff`
-/

open Canon.Models.CayleyDisc Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Disc

/-- For a structure of square `-1` the equation of a complex linear map on one vector is enough. -/
theorem map_mul_I_iff {F : Type*} [AddCommGroup F] [Module ℝ F] {T : ℂ →ₗ[ℝ] F} {J : F →ₗ[ℝ] F}
    (hJ : ∀ v, J (J v) = -v) {c : ℂ} (hc : c ≠ 0) :
    T (c * Complex.I) = J (T c) ↔ ∀ w, T (Complex.I * w) = J (T w) := by
  refine ⟨fun h w => ?_, fun h => by rw [mul_comm, h]⟩
  have hw : w = (w / c).re • c + (w / c).im • (c * Complex.I) := by
    rw [Complex.real_smul, Complex.real_smul]
    nth_rewrite 1 [← div_mul_cancel₀ w hc, ← Complex.re_add_im (w / c)]
    ring
  have hIw : Complex.I * w = (w / c).re • (c * Complex.I) + (-(w / c).im) • c := by
    rw [Complex.real_smul, Complex.real_smul]
    nth_rewrite 1 [← div_mul_cancel₀ w hc, ← Complex.re_add_im (w / c)]
    push_cast
    linear_combination c * ((w / c).im : ℂ) * Complex.I_sq
  rw [hIw]
  nth_rewrite 3 [hw]
  simp only [map_add, map_smul, h, hJ, neg_smul, smul_neg, map_neg]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {f : ℂ → X}

/-- The derivative of a map of the disc in its preferred chart. -/
theorem mfderiv_comp_val (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (p : Surface)
    (v : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ val) p v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (val p) (scale (index p) (val p) * planeEquiv v) := by
  rw [← mfderiv_val]
  exact DFunLike.congr_fun (mfderiv_comp p (hf.mdifferentiable (by simp) _)
    (contMDiff_val.mdifferentiable (by simp) p)) v

/-- **Holomorphic discs.**  The derivative of a map of the closed unit disc is complex linear in the
charts of the disc exactly if it is so in the coordinate of the plane. -/
theorem isHolomorphicOn_iff (hJ : ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J x (J x v) = -v)
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) :
    (∀ p : Surface, mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ val) p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (f (val p)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ val) p (EuclideanSpace.single 1 (1 : ℝ)))) ↔
        JHolomorphic.IsHolomorphicOn J f (closedBall 0 1) := by
  have hs (p : Surface) : scale (index p) (val p) ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero)
      (pow_ne_zero 2 (sub_ne_zero.2 (val_ne_centre p).symm)))
      (mul_ne_zero two_ne_zero (centre_ne_zero _))
  have hd := uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by simp [interior_closedBall])
  have hw (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (closedBall 0 1) z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z :=
    mfderivWithin_eq_mfderiv (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hd z hz))
      (hf.mdifferentiable (by simp) z)
  have key (p : Surface) : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ val) p (EuclideanSpace.single 0 (1 : ℝ)) =
      J (f (val p)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ val) p (EuclideanSpace.single 1 (1 : ℝ))) ↔
      ∀ w : ℂ, mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (closedBall 0 1) (val p) (Complex.I * w) =
        J (f (val p)) (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (closedBall 0 1) (val p) w) := by
    rw [hw _ (mem_closedBall_zero_iff.2 (norm_val_le p)), mfderiv_comp_val hf, mfderiv_comp_val hf,
      planeEquiv_single_zero, planeEquiv_single_one, mul_one]
    exact map_mul_I_iff (T := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (val p)).toLinearMap)
      (J := (J (f (val p))).toLinearMap) (hJ _) (hs p)
  exact ⟨fun h => ⟨hf.contMDiffOn, fun z hz => (key ⟨z, hz⟩).1 (h ⟨z, hz⟩), hd⟩,
    fun h p => (key p).2 (h.2.1 _ (mem_closedBall_zero_iff.2 (norm_val_le p)))⟩

end SkeinsOnBranes.Disc
