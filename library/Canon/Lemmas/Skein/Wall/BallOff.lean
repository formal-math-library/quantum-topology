/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.AmbientBridge
import Canon.Lemmas.Skein.Wall.LoopOff
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.StatedFree
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# The ball of a skein triple is moved off the wall

A skein triple of stated tangles of a surface is given by a coordinate ball of the thickened
surface.  The ball may meet the wall `W × ℝ` over a wall curve `W` of the surface.  Here the ball
is squeezed into a small ball inside itself which has no point over the wall, by an interior
diffeotopy of the thickened surface; the three tangles of the triple follow the diffeotopy, and
their images form a skein triple by the small ball.

The squeeze is made in the coordinates of the ball, one coordinate after the other: a
diffeomorphism of the line which is `t ↦ x + r * t` on `[-3, 3]` and the identity outside
`(-4, 4)` is joined to the identity and cut off in the other two coordinates.

## Main results

* `Skein.exists_squeezeLine`: the diffeomorphism of the line.
* `Skein.exists_coordSqueeze`: the squeeze of one coordinate of `ℝ³`, a smooth family of
  diffeomorphisms supported in the cube of half-width `4`.
* `Skein.IsOrientedBall.exists_isInteriorDiffeotopy_affine`: an interior diffeotopy whose end
  carries `φ z` to `φ (x₀ + r • z)` on the standard ball.
* `Skein.StatedTangle.IsSkeinTriple.exists_isotopicB_ball_off_wall`: a skein triple is isotopic,
  member by member, to a skein triple by a ball which does not meet the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

/-- **A squeeze of the line.**  For `0 < r ≤ 1 / 3` and `|x| ≤ 2` there is a smooth function of
the line with positive derivative which is `t ↦ x + r * t` on `[-3, 3]` and the identity
outside `(-4, 4)`. -/
theorem exists_squeezeLine {x r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hx : |x| ≤ 2) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ t, 0 < deriv G t) ∧ (∀ t, |t| ≤ 3 → G t = x + r * t) ∧
      ∀ t, 4 ≤ |t| → G t = t := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hα : ContDiff ℝ ∞ fun t : ℝ => x + r * t := by fun_prop
  have hdα : ∀ t, deriv (fun t : ℝ => x + r * t) t = r := fun t => by simp
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 3) (b := 4) (by norm_num) (f₀ := fun t => x + r * t) (f₁ := fun t => t)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hα.contDiffOn
    contDiff_id.contDiffOn (fun t _ => by rw [hdα]; exact hr) (fun t _ => by simp)
    (fun t ht => by
      obtain ⟨h3, -⟩ := ht
      nlinarith [mul_nonneg (sub_nonneg.2 hr3) (sub_nonneg.2 h3)])
  obtain ⟨G, hG, hdG, hlG, hrG⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -4) (b := -3) (by norm_num) (f₀ := fun t => t) (f₁ := φ₁)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn
    hφ₁.contDiffOn (fun t _ => by simp) (fun t _ => hd₁ t)
    (fun t ht => by
      obtain ⟨-, h3⟩ := ht
      rw [hl₁ t (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr3) (sub_nonneg.2 h3)])
  refine ⟨G, hG, hdG, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    rw [hrG t h1, hl₁ t h2]
  · rcases le_abs'.1 ht with h | h
    · rw [hlG t h]
    · rw [hrG t (by linarith), hr₁ t h]

/-- **A squeeze of one coordinate of `ℝ³`.**  For `0 < r ≤ 1 / 3` and `|x| ≤ 2` there is a smooth
family of diffeomorphisms of `ℝ³`, starting at the identity and supported in the cube of
half-width `4`, which change the coordinate `k` only and whose member at the time `1` replaces
the coordinate `z k` of the points of the standard ball by `x + r * z k`. -/
theorem exists_coordSqueeze (k : Fin 3) {x r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hx : |x| ≤ 2) :
    ∃ h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ h ∧
      (∀ v, ∀ z ∉ centredCube 4, h (v, z) = z) ∧ (∀ z, h (0, z) = z) ∧
      (∀ v, Injective fun z => h (v, z)) ∧
      (∀ v z, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun z => h (v, z)) z) ∧
      ∀ z ∈ standardBall, ∀ j, h (1, z) j = if j = k then x + r * z k else z j := by
  obtain ⟨G, hG, hGd, hG3, hG4⟩ := exists_squeezeLine hr hr3 hx
  have hGmono : StrictMono G := strictMono_of_deriv_pos hGd
  -- the cut-off in the other coordinates
  set θ : ℝ → ℝ := fun t =>
    MonotoneInterpolation.switch (-4) (-3) t * (1 - MonotoneInterpolation.switch 3 4 t) with hθ
  have hθs : ContDiff ℝ ∞ θ := (MonotoneInterpolation.contDiff_switch _ _).mul
    (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))
  have hθ0 : ∀ t, 0 ≤ θ t := fun t => mul_nonneg (MonotoneInterpolation.switch_nonneg _ _ _)
    (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
  have hθ1 : ∀ t, θ t ≤ 1 := fun t => mul_le_one₀ (MonotoneInterpolation.switch_le_one _ _ _)
    (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
    (by linarith [MonotoneInterpolation.switch_nonneg 3 4 t])
  have hθin : ∀ t, |t| ≤ 3 → θ t = 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp only [hθ]
    rw [MonotoneInterpolation.switch_of_ge (by norm_num) h1,
      MonotoneInterpolation.switch_of_le (by norm_num) h2]
    norm_num
  have hθout : ∀ t, 4 ≤ |t| → θ t = 0 := fun t ht => by
    simp only [hθ]
    rcases le_abs'.1 ht with h | h
    · rw [MonotoneInterpolation.switch_of_le (by norm_num) h, zero_mul]
    · rw [MonotoneInterpolation.switch_of_ge (by norm_num) h, sub_self, mul_zero]
  set Θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => ∏ j ∈ Finset.univ.erase k, θ (z j) with hΘ
  have hΘ0 : ∀ z, 0 ≤ Θ z := fun z => Finset.prod_nonneg fun j _ => hθ0 _
  have hΘ1 : ∀ z, Θ z ≤ 1 := fun z => Finset.prod_le_one (fun j _ => hθ0 _) fun j _ => hθ1 _
  have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => z j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_prod fun j _ => hθs.comp (hcoord j)
  -- the coordinates of the points `z + a • e_k`
  have happly : ∀ (z : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (j : Fin 3),
      (z + a • EuclideanSpace.single k (1 : ℝ)) j = if j = k then z k + a else z j := by
    intro z a j
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  have hΘline : ∀ (z : EuclideanSpace ℝ (Fin 3)) (a : ℝ),
      Θ (z + a • EuclideanSpace.single k (1 : ℝ)) = Θ z := by
    intro z a
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [happly, if_neg (Finset.ne_of_mem_erase hj)]
  set c : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun v z => Real.smoothTransition v * Θ z * (G (z k) - z k) with hc
  have hlam0 : ∀ v z, 0 ≤ Real.smoothTransition v * Θ z := fun v z =>
    mul_nonneg (Real.smoothTransition.nonneg v) (hΘ0 z)
  have hlam1 : ∀ v z, Real.smoothTransition v * Θ z ≤ 1 := fun v z =>
    mul_le_one₀ (Real.smoothTransition.le_one v) (hΘ0 z) (hΘ1 z)
  have hcs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => c p.1 p.2 :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hΘs.comp contDiff_snd)).mul
      ((hG.comp ((hcoord k).comp contDiff_snd)).sub ((hcoord k).comp contDiff_snd))
  have hcv : ∀ v, ContDiff ℝ ∞ (c v) := fun v =>
    hcs.comp (contDiff_const.prodMk contDiff_id)
  -- the function of the coordinate `k` on a line in its direction
  have hstrict : ∀ {l : ℝ}, 0 ≤ l → l ≤ 1 → ∀ {s t : ℝ},
      s + l * (G s - s) = t + l * (G t - t) → s = t := by
    intro l hl0 hl1 s t hst
    have key : ∀ {s t : ℝ}, s < t → s + l * (G s - s) ≠ t + l * (G t - t) := by
      intro s t h hst
      have hG' := hGmono h
      have h1 : 0 ≤ (1 - l) * (t - s) := mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h.le)
      have h2 : 0 ≤ l * (G t - G s) := mul_nonneg hl0 (sub_nonneg.2 hG'.le)
      have h3 : (1 - l) * (t - s) = 0 := by linarith
      have h4 : l * (G t - G s) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h5 | h5
      · rcases mul_eq_zero.1 h4 with h6 | h6
        · linarith
        · linarith
      · linarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key h hst
    · exact key h hst.symm
  refine ⟨fun p => p.2 + c p.1 p.2 • EuclideanSpace.single k (1 : ℝ),
    contDiff_snd.add (hcs.smul contDiff_const), fun v z hz => ?_, fun z => ?_,
    fun v z z' hzz' => ?_, fun v z => ?_, fun z hz j => ?_⟩
  · -- the identity outside the cube
    have h0 : c v z = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, 4 < |z j| := by
        by_contra hno
        exact hz fun j => not_lt.1 fun h => hno ⟨j, h⟩
      by_cases hjk : j = k
      · subst hjk
        simp only [hc]
        rw [hG4 _ hj.le, sub_self, mul_zero]
      · have : Θ z = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩) (hθout _ hj.le)
        simp only [hc]
        rw [this, mul_zero, zero_mul]
    show z + c v z • EuclideanSpace.single k (1 : ℝ) = z
    rw [h0, zero_smul, add_zero]
  · show z + c 0 z • EuclideanSpace.single k (1 : ℝ) = z
    have h0 : c 0 z = 0 := by
      simp only [hc]
      rw [Real.smoothTransition.zero, zero_mul, zero_mul]
    rw [h0, zero_smul, add_zero]
  · -- injective
    have hzz : z + c v z • EuclideanSpace.single k (1 : ℝ) =
        z' + c v z' • EuclideanSpace.single k (1 : ℝ) := hzz'
    have hj : ∀ j, j ≠ k → z j = z' j := fun j hj => by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y j) hzz
      simpa only [happly, if_neg hj] using this
    have hΘeq : Θ z = Θ z' :=
      Finset.prod_congr rfl fun j hj' => by rw [hj j (Finset.ne_of_mem_erase hj')]
    have hk : z k + c v z = z' k + c v z' := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y k) hzz
      simpa only [happly, eq_self_iff_true, if_true] using this
    have hkk : z k = z' k := by
      simp only [hc] at hk
      rw [← hΘeq] at hk
      exact hstrict (hlam0 v z) (hlam1 v z) hk
    ext j
    by_cases hjk : j = k
    · rw [hjk, hkk]
    · exact hj j hjk
  · -- a local diffeomorphism: the derivative is a rank one perturbation of the identity
    have hFs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) =>
        y + c v y • EuclideanSpace.single k (1 : ℝ) :=
      contDiff_id.add ((hcv v).smul contDiff_const)
    have hcd : HasFDerivAt (c v) (fderiv ℝ (c v) z) z :=
      ((hcv v).differentiable (by simp) z).hasFDerivAt
    have hFd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin 3) => y + c v y • EuclideanSpace.single k (1 : ℝ))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
          (fderiv ℝ (c v) z).smulRight (EuclideanSpace.single k (1 : ℝ))) z :=
      (hasFDerivAt_id z).add (hcd.smul_const _)
    -- the derivative of `c v` in the direction of the coordinate `k`
    have hdir : fderiv ℝ (c v) z (EuclideanSpace.single k (1 : ℝ)) =
        Real.smoothTransition v * Θ z * (deriv G (z k) - 1) := by
      have hℓ : HasDerivAt (fun s : ℝ => z + s • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single k (1 : ℝ))).const_add z
      have hcd' : HasFDerivAt (c v) (fderiv ℝ (c v) z)
          (z + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
        rw [zero_smul, add_zero]
        exact hcd
      have hcomp : HasDerivAt (fun s : ℝ => c v (z + s • EuclideanSpace.single k (1 : ℝ)))
          (fderiv ℝ (c v) z (EuclideanSpace.single k (1 : ℝ))) 0 := by
        have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hcd' hℓ
        exact h
      have hfun : (fun s : ℝ => c v (z + s • EuclideanSpace.single k (1 : ℝ))) =
          fun s : ℝ => Real.smoothTransition v * Θ z * (G (z k + s) - (z k + s)) := by
        funext s
        simp only [hc]
        rw [hΘline, happly, if_pos rfl]
      have hGd' : HasDerivAt (fun s : ℝ => G (z k + s)) (deriv G (z k)) 0 := by
        have h1 : HasDerivAt G (deriv G (z k)) (z k + 0) := by
          rw [add_zero]
          exact (hG.differentiable (by simp) _).hasDerivAt
        exact h1.comp_const_add (z k) 0
      have hid' : HasDerivAt (fun s : ℝ => z k + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z k)
      rw [hfun] at hcomp
      exact hcomp.unique ((hGd'.sub hid').const_mul _)
    have hpos : 0 < 1 + fderiv ℝ (c v) z (EuclideanSpace.single k (1 : ℝ)) := by
      rw [hdir]
      have h1 : Real.smoothTransition v * Θ z * (deriv G (z k) - 1) =
          Real.smoothTransition v * Θ z * deriv G (z k) - Real.smoothTransition v * Θ z := by ring
      have h2 : 0 ≤ Real.smoothTransition v * Θ z * deriv G (z k) :=
        mul_nonneg (hlam0 v z) (hGd (z k)).le
      rcases (hlam1 v z).eq_or_lt with h | h
      · rw [h, one_mul]
        linarith [hGd (z k)]
      · linarith
    have hker : ∀ u : EuclideanSpace ℝ (Fin 3),
        u + fderiv ℝ (c v) z u • EuclideanSpace.single k (1 : ℝ) = 0 → u = 0 := by
      intro u hu
      have h1 := congrArg (fderiv ℝ (c v) z) hu
      rw [map_add, map_smul, smul_eq_mul, map_zero] at h1
      have h2 : fderiv ℝ (c v) z u *
          (1 + fderiv ℝ (c v) z (EuclideanSpace.single k (1 : ℝ))) = 0 := by linarith
      have h3 : fderiv ℝ (c v) z u = 0 := (mul_eq_zero.1 h2).resolve_right hpos.ne'
      rw [h3, zero_smul, add_zero] at hu
      exact hu
    have hinj : Injective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (fderiv ℝ (c v) z).smulRight (EuclideanSpace.single k (1 : ℝ))) := by
      intro w w' hww'
      have h1 := sub_eq_zero.2 hww'
      rw [← map_sub] at h1
      exact sub_eq_zero.1 (hker _ h1)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hFs.contMDiff y)
      ?_
    rw [mfderiv_eq_fderiv, hFd.fderiv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (fderiv ℝ (c v) z).smulRight (EuclideanSpace.single k (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hinj⟩
  · -- the time `1` on the standard ball
    have hΘz : Θ z = 1 := Finset.prod_eq_one fun j _ => hθin _ (hz j)
    show (z + c 1 z • EuclideanSpace.single k (1 : ℝ)) j = _
    rw [happly]
    simp only [hc]
    rw [Real.smoothTransition.one, hΘz, hG3 _ (hz k)]
    by_cases hjk : j = k
    · rw [if_pos hjk, if_pos hjk]
      ring
    · rw [if_neg hjk, if_neg hjk]

section Ambient

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M]

/-- **The squeeze of a coordinate ball into a smaller one.**  For an injective oriented coordinate
ball `φ` and an affine contraction `z ↦ x₀ + r • z` of the standard ball into itself, with
`0 < r ≤ 1 / 3` and `|x₀ k| ≤ 2`, there is an interior diffeotopy of the manifold whose end
carries the point `φ z` of the ball to `φ (x₀ + r • z)`.  (The three coordinates are squeezed one
after the other, by diffeomorphisms of `ℝ³` supported in the cube of half-width `4`, implanted
through `φ`.) -/
theorem IsOrientedBall.exists_isInteriorDiffeotopy_affine [T2Space M]
    {o : Manifold.Orientation J M} {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    (hinj : Injective φ) {x₀ : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hx₀ : ∀ k, |x₀ k| ≤ 2) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy J Φ ∧
      ∀ z ∈ standardBall, Φ 1 (φ z) = φ (x₀ + r • z) := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ :=
    isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1
  choose h hhs hhid hh0 hhinj hhloc hh1 using
    fun k : Fin 3 => exists_coordSqueeze k hr hr3 (hx₀ k)
  have hC : IsCompact (centredCube 4) := isCompact_centredCube (by norm_num)
  have hΦ : ∀ k, IsInteriorDiffeotopy J fun v =>
      Manifold.implantOn φ univ fun z => h k (v, z) := fun k =>
    isInteriorDiffeotopy_implantOn isOpen_univ (fun z _ => hloc z) hinj.injOn hC (subset_univ _)
      (hhs k) (hhid k) (fun _ _ _ => mem_univ _) (hh0 k) (fun v _ => hhinj k v)
      fun v _ z => hhloc k v z
  refine ⟨_, ((hΦ 2).comp (hΦ 1)).comp (hΦ 0), fun z hz => ?_⟩
  -- each step keeps the standard ball
  have hb : ∀ (k : Fin 3) (t : ℝ), |t| ≤ 3 → |x₀ k + r * t| ≤ 3 := by
    intro k t ht
    calc |x₀ k + r * t| ≤ |x₀ k| + |r * t| := abs_add_le _ _
      _ = |x₀ k| + r * |t| := by rw [abs_mul, abs_of_pos hr]
      _ ≤ 3 := by nlinarith [hx₀ k, abs_nonneg t]
  have hmem : ∀ (k : Fin 3), ∀ w ∈ standardBall, h k (1, w) ∈ standardBall := by
    intro k w hw j
    rw [hh1 k w hw j]
    split_ifs
    · exact hb k _ (hw k)
    · exact hw j
  have h1 := hmem 0 z hz
  have h2 := hmem 1 _ h1
  show Manifold.implantOn φ univ (fun z => h 2 (1, z))
    (Manifold.implantOn φ univ (fun z => h 1 (1, z))
      (Manifold.implantOn φ univ (fun z => h 0 (1, z)) (φ z))) = φ (x₀ + r • z)
  rw [Manifold.implantOn_apply hinj.injOn _ (mem_univ _),
    Manifold.implantOn_apply hinj.injOn _ (mem_univ _),
    Manifold.implantOn_apply hinj.injOn _ (mem_univ _)]
  congr 1
  have e0 := hh1 0 z hz
  have e1 := hh1 1 _ h1
  have e2 := hh1 2 _ h2
  ext j
  fin_cases j
  · show h 2 (1, h 1 (1, h 0 (1, z))) 0 = (x₀ + r • z) 0
    rw [e2 0, if_neg (by decide), e1 0, if_neg (by decide), e0 0, if_pos rfl]
    simp
  · show h 2 (1, h 1 (1, h 0 (1, z))) 1 = (x₀ + r • z) 1
    rw [e2 1, if_neg (by decide), e1 1, if_pos rfl, e0 1, if_neg (by decide)]
    simp
  · show h 2 (1, h 1 (1, h 0 (1, z))) 2 = (x₀ + r • z) 2
    rw [e2 2, if_pos rfl, e1 2, if_neg (by decide), e0 2, if_neg (by decide)]
    simp

end Ambient

namespace StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **The ball of a skein triple is moved off the wall.**  A skein triple of stated tangles of a
surface is isotopic, member by member, to a skein triple whose ball has no point over the wall
curve `W`: the ball is squeezed into a small ball inside itself which does not meet the wall,
by an interior diffeotopy of the thickened surface, and the three tangles follow. -/
theorem IsSkeinTriple.exists_isotopicB_ball_off_wall [T2Space S] (o : Manifold.Orientation I S)
    {W : Set S} (hW : IsWallCurve I W) {Tp TA TB : StatedSurfaceTangle I S}
    (h : IsSkeinTriple o Tp TA TB) :
    ∃ (Tp' TA' TB' : StatedSurfaceTangle I S) (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ),
      IsOrientedBall (thickenedOrientation o) φ ∧
      Disjoint (φ '' standardBall) (Prod.fst ⁻¹' W) ∧
      (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
        IsTangleParam I (I.boundary S) c a ∧ Tp'.1.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
        (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
      Tp'.1.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
      TA'.1.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
      TB'.1.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
      Tp'.1.1 \ φ '' standardBall = TA'.1.1 \ φ '' standardBall ∧
      Tp'.1.1 \ φ '' standardBall = TB'.1.1 \ φ '' standardBall ∧
      Tp'.1.2 = TA'.1.2 ∧ Tp'.1.2 = TB'.1.2 ∧
      Tp.IsotopicB Tp' ∧ TA.IsotopicB TA' ∧ TB.IsotopicB TB' := by
  obtain ⟨φ₀, hφ₀, ⟨n, m, c, a, hp, hTp, hover, hunder⟩, hinP, hinA, hinB, houtA, houtB, heA,
    heB⟩ := h
  -- the surface has dimension two, since its thickening carries a coordinate ball
  have hE : Module.finrank ℝ E = 2 := by
    by_contra hne
    exact not_isOrientedBall_of_finrank_ne o hne φ₀ hφ₀
  -- an injective ball, a smaller ball off the wall inside it, and the squeeze
  obtain ⟨φ₁, hφ₁, hinj, hagree⟩ := hφ₀.exists_injective
  obtain ⟨x₀, r, hr, hr3, hx₀, hoff⟩ := hφ₁.exists_affine_off_wall hW hE
  obtain ⟨Φ, hΦ, hK₁⟩ := hφ₁.exists_isInteriorDiffeotopy_affine hinj hr hr3 hx₀
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΨ : Injective (Φ 1) := hΦ.injective 1 h11
  have hφ : IsOrientedBall (thickenedOrientation o) fun p => φ₁ (x₀ + r • p) :=
    hφ₁.comp_affine_of_injective hinj x₀ hr
  have hK : ∀ z ∈ standardBall, Φ 1 (φ₀ z) = φ₁ (x₀ + r • z) := fun z hz => by
    rw [← hagree z hz]
    exact hK₁ z hz
  have hsub : ∀ A ⊆ standardBall, Φ 1 '' (φ₀ '' A) = (fun p => φ₁ (x₀ + r • p)) '' A :=
    fun A hA => by
      rw [image_image]
      exact image_congr fun z hz => hK z (hA hz)
  have hball := hsub standardBall subset_rfl
  -- the three tangles follow
  obtain ⟨Tp', hisoP, hsetP, hendP⟩ := Tp.exists_isotopicB_image hΦ
  obtain ⟨TA', hisoA, hsetA, hendA⟩ := TA.exists_isotopicB_image hΦ
  obtain ⟨TB', hisoB, hsetB, hendB⟩ := TB.exists_isotopicB_image hΦ
  refine ⟨Tp', TA', TB', fun p => φ₁ (x₀ + r • p), hφ, ?_,
    ⟨n, m, fun i => Φ 1 ∘ c i, fun j => Φ 1 ∘ a j, hp.comp_diffeotopy hΦ h11, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hisoP, hisoA, hisoB⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzW
    exact hoff z hz hzW
  · rw [hsetP, hTp, TangleStack.bandSystemSet_comp]
  · refine hover.imp ?_ ?_
    · rintro ⟨i, t₀, c₀, e, hc, he, hh⟩
      refine ⟨i, t₀, c₀, e, hc, he, fun t ht s hs => ?_⟩
      show Φ 1 (c i (t₀ + c₀ * t, e * s)) = φ₁ (x₀ + r • overRibbon (t, s))
      rw [hh t ht s hs, hK _ (overRibbon_mem_standardBall ⟨ht, hs⟩)]
    · rintro ⟨j, t₀, c₀, e, hc, he, hh⟩
      refine ⟨j, t₀, c₀, e, hc, he, fun t ht s hs => ?_⟩
      obtain ⟨h0, h1, heq⟩ := hh t ht s hs
      refine ⟨h0, h1, ?_⟩
      show Φ 1 (a j (t₀ + c₀ * t, e * s)) = φ₁ (x₀ + r • overRibbon (t, s))
      rw [heq, hK _ (overRibbon_mem_standardBall ⟨ht, hs⟩)]
  · refine hunder.imp ?_ ?_
    · rintro ⟨i, t₀, c₀, e, hc, he, hh⟩
      refine ⟨i, t₀, c₀, e, hc, he, fun t ht s hs => ?_⟩
      show Φ 1 (c i (t₀ + c₀ * t, e * s)) = φ₁ (x₀ + r • underRibbon (t, s))
      rw [hh t ht s hs, hK _ (underRibbon_mem_standardBall ⟨ht, hs⟩)]
    · rintro ⟨j, t₀, c₀, e, hc, he, hh⟩
      refine ⟨j, t₀, c₀, e, hc, he, fun t ht s hs => ?_⟩
      obtain ⟨h0, h1, heq⟩ := hh t ht s hs
      refine ⟨h0, h1, ?_⟩
      show Φ 1 (a j (t₀ + c₀ * t, e * s)) = φ₁ (x₀ + r • underRibbon (t, s))
      rw [heq, hK _ (underRibbon_mem_standardBall ⟨ht, hs⟩)]
  · rw [hsetP, ← hball, ← image_inter hΨ, hinP, hsub _ inter_subset_right]
  · rw [hsetA, ← hball, ← image_inter hΨ, hinA, hsub _ inter_subset_right]
  · rw [hsetB, ← hball, ← image_inter hΨ, hinB, hsub _ inter_subset_right]
  · rw [hsetP, hsetA, ← hball, ← image_sdiff hΨ, ← image_sdiff hΨ, houtA]
  · rw [hsetP, hsetB, ← hball, ← image_sdiff hΨ, ← image_sdiff hΨ, houtB]
  · rw [hendP, hendA, heA]
  · rw [hendP, hendB, heB]

end StatedTangle

end Skein
