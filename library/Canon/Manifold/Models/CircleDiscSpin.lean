/-
A spin structure of the circle that bounds the disc is non-trivial on the tangent loop.
-/
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.Models.ClosedBallRotation
import Canon.Manifold.Models.SphereInclusion
import Canon.Manifold.Models.BoundaryFrame
import Canon.Lemmas.Manifold.CircleTangentLoop
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Manifold.SpinBoundary

/-!
# The circle as a spin boundary of the disc

If the unit circle with a spin structure `σ` is a spin boundary of the closed unit disc, by the
inclusion and any map `F` of frame bundles, then `σ` takes the value `-1` on the loop of unit
tangent vectors of the circle: along the circle the frame (outward normal, tangent) of the disc
turns once around, and this loop of frames is freely homotopic, over the radii, to a rotation
loop of the frame bundle of the disc at the centre.  So the spin structure of the circle that
bounds the disc is the non-trivial one on this loop, and the trivial homomorphism does not
bound.

## Main result

* `Manifold.SpinStructureB.IsBoundaryOf.apply_circleTangentLoop`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

namespace ClosedBall

/-- In the plane, the determinant of a vector `a` followed by the quarter turn `(-x₁, x₀)` of a
vector `x` is the inner product of `a` and `x`. -/
theorem det_quarterTurn (a x : EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![a, !₂[-x 1, x 0]] = inner ℝ a x := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

end ClosedBall

namespace SpinStructureB

attribute [local instance] connectedSpace_sphere

open ClosedBall in
/-- If the circle with the spin structure `σ` is a spin boundary of the closed unit disc with a
spin structure `τ`, by the inclusion and a map `F` of frame bundles, then `σ` takes the value
`-1` on every element of the fundamental group that represents the tangent loop of the
circle. -/
theorem IsBoundaryOf.apply_circleTangentLoop
    {p₀ : OrientedFrameBundle (sphereOrientation 1)} {σ : SpinStructureB (sphereOrientation 1) p₀}
    {F : C(OrientedFrameBundle (sphereOrientation 1),
      OrientedFrameBundle (ClosedBall.orientation 2))}
    {τ : SpinStructureB (ClosedBall.orientation 2) (F p₀)}
    (h : σ.IsBoundaryOf (ClosedBall.sphereInclusion 1) F τ)
    {g : FundamentalGroup (OrientedFrameBundle (sphereOrientation 1)) p₀}
    (hg : FundamentalGroup.RepresentsLoop g circleTangentLoop) : σ.1 g = -1 := by
  obtain ⟨-, -, -, ⟨hd, hF, -⟩, hσ⟩ := h
  -- the frames of the disc along the tangent loop, read in the plane
  have hbase : ∀ z : Circle,
      (F (circleTangentLoop z)).1.1 = sphereInclusion 1 (circlePoint z) :=
    fun z => (hF (circleTangentLoop z)).1
  have hval : ∀ z : Circle,
      ((F (circleTangentLoop z)).1.1).val = !₂[(z : ℂ).re, (z : ℂ).im] := fun z => by
    rw [hbase]
    rfl
  have hx : ∀ z : Circle, ‖(!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun z => mem_sphere_zero_iff_norm.1 (circlePoint z).2
  have hN : ∀ z : Circle, 0 < inner ℝ ((frameHomeomorph 2 (F (circleTangentLoop z))).2.1 0)
      (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) := by
    intro z
    have h1 := (hF (circleTangentLoop z)).2.1
    rw [isOutwardPointing_iff_inner_pos (by rw [hval]; exact hx z), hval] at h1
    exact h1
  have hT : ∀ z : Circle, (frameHomeomorph 2 (F (circleTangentLoop z))).2.1 1 =
      !₂[-(z : ℂ).im, (z : ℂ).re] := by
    intro z
    have h2 := (hF (circleTangentLoop z)).2.2 (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 1))
    have h3 := congrArg (fun t : TangentBundle (𝓡∂ 2) (ClosedBall 2) =>
      (t.2 : EuclideanSpace ℝ (Fin 2))) h2
    rw [frameHomeomorph_apply_snd]
    refine (mvfderiv_val_congr (hbase z) _).trans ?_
    refine Eq.trans ?_ (mvfderiv_coe_circleVelocity z)
    refine Eq.trans ?_ (mvfderiv_val_mfderiv_sphereInclusion 1 (circlePoint z) (circleVelocity z))
    exact congrArg (mvfderiv (𝓡∂ 2) (val : ClosedBall 2 → EuclideanSpace ℝ (Fin 2))
      (sphereInclusion 1 (circlePoint z))) h3
  -- the frames of the homotopy: the normal vector is moved to the radial one
  have hpos : ∀ (s : unitInterval) (z : Circle),
      (![(1 - (s : ℝ)) • (frameHomeomorph 2 (F (circleTangentLoop z))).2.1 0 +
          (s : ℝ) • !₂[(z : ℂ).re, (z : ℂ).im], !₂[-(z : ℂ).im, (z : ℂ).re]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) ∈ PositiveFrames 2 := by
    intro s z
    have h1 := det_quarterTurn
      ((1 - (s : ℝ)) • (frameHomeomorph 2 (F (circleTangentLoop z))).2.1 0 +
        (s : ℝ) • !₂[(z : ℂ).re, (z : ℂ).im]) !₂[(z : ℂ).re, (z : ℂ).im]
    have h2 : (!₂[-(!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) 1,
        (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) 0] : EuclideanSpace ℝ (Fin 2)) =
        !₂[-(z : ℂ).im, (z : ℂ).re] := rfl
    rw [h2] at h1
    change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hx z]
    have hc := hN z
    have hs0 := s.2.1
    have hs1 := s.2.2
    by_cases hs : (s : ℝ) = 1
    · rw [hs]
      norm_num
    · have hlt : 0 < 1 - (s : ℝ) := sub_pos.2 (lt_of_le_of_ne hs1 hs)
      have h3 : 0 ≤ (s : ℝ) * 1 ^ 2 := by positivity
      exact add_pos_of_pos_of_nonneg (mul_pos hlt hc) h3
  have hball : ∀ (s : unitInterval) (z : Circle),
      ‖(1 - (s : ℝ)) • (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
    intro s z
    rw [norm_smul, hx z, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2)]
    linarith [s.2.1]
  have hxc : Continuous fun z : Circle =>
      (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp continuous_circlePoint
  have hJc : Continuous fun z : Circle =>
      (!₂[-(z : ℂ).im, (z : ℂ).re] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Complex.continuous_im.comp continuous_subtype_val).neg
    · exact Complex.continuous_re.comp continuous_subtype_val
  have hWc : Continuous fun z : Circle => (frameHomeomorph 2 (F (circleTangentLoop z))).2.1 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_snd.comp
      ((frameHomeomorph 2).continuous.comp (F.continuous.comp circleTangentLoop.continuous))))
  have hHc : Continuous fun q : unitInterval × Circle =>
      (frameHomeomorph 2).symm
        (mk ((1 - (q.1 : ℝ)) • !₂[(q.2 : ℂ).re, (q.2 : ℂ).im]) (hball q.1 q.2),
          ⟨_, hpos q.1 q.2⟩) := by
    have hs : Continuous fun q : unitInterval × Circle => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine (frameHomeomorph 2).symm.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (isEmbedding_val (n := 2)).continuous_iff.2
        ((continuous_const.sub hs).smul (hxc.comp continuous_snd))
    · refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
      fin_cases k
      · exact ((continuous_const.sub hs).smul (hWc.comp continuous_snd)).add
          (hs.smul (hxc.comp continuous_snd))
      · exact hJc.comp continuous_snd
  -- the standard frame at the centre and its rotation loop
  have hw₀ : (![!₂[1, 0], !₂[0, 1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) ∈ PositiveFrames 2 := by
    change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det _
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hne : finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2) ≠
      (finCongr finrank_euclideanSpace_fin.symm (1 : Fin 2) :
        Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    fun hij => h01 ((finCongr finrank_euclideanSpace_fin.symm).injective hij)
  have hH : (F.comp circleTangentLoop).Homotopy
      (OrientedFrameBundle.rotationLoop
        ((frameHomeomorph 2).symm (mk 0 (by simp), ⟨_, hw₀⟩))
        (finCongr finrank_euclideanSpace_fin.symm (0 : Fin 2))
        (finCongr finrank_euclideanSpace_fin.symm (1 : Fin 2)) hne) :=
    { toFun := fun q => (frameHomeomorph 2).symm
        (mk ((1 - (q.1 : ℝ)) • !₂[(q.2 : ℂ).re, (q.2 : ℂ).im]) (hball q.1 q.2),
          ⟨_, hpos q.1 q.2⟩)
      continuous_toFun := hHc
      map_zero_left := fun z => by
        change (frameHomeomorph 2).symm _ = F (circleTangentLoop z)
        rw [Homeomorph.symm_apply_eq]
        refine Prod.ext (ClosedBall.ext ?_) (Subtype.ext (funext fun k => ?_))
        · rw [frameHomeomorph_apply_fst, hval]
          simp [val_mk]
        · fin_cases k
          · simp
          · simpa using (hT z).symm
      map_one_left := fun z => by
        rw [← frameHomeomorph_symm_rotationLoop (mk 0 (by simp)) ⟨_, hw₀⟩ 0 1 h01 z]
        refine congrArg (frameHomeomorph 2).symm
          (Prod.ext (ClosedBall.ext ?_) (Subtype.ext (funext fun k => ?_)))
        · simp [val_mk]
        · rw [PositiveFrames.coe_rotationLoop]
          fin_cases k
          · simp [PositiveFrames.rotate]
            ext i
            fin_cases i <;> simp
          · simp [PositiveFrames.rotate]
            ext i
            fin_cases i <;> simp }
  rw [hσ g]
  exact τ.2 _ _ _ hne _ ((hg.map F).of_homotopic ⟨hH⟩)

end SpinStructureB

end Manifold
