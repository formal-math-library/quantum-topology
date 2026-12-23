import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window.Straight
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.AdaptTube
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Window
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The surface of a spanning map in its tube

The differentials of functions at a point of a tube are read in its unrolled coordinates. So the
surface of a spanning map is regular for the height along a ray on which the height is not
critical. A squeeze of the normal discs keeps the angle and carries the tube to a thinner one.

## Main results

* `Canon.Sutured.exists_tangent_tube`, `Canon.Sutured.fderiv_tubeHeight_scaled`
* `Canon.Sutured.SpanningMap.fderiv_im_angle_tube`
* `Canon.Sutured.SpanningMap.surjective_of_ray`
* `Canon.Sutured.SpanningMap.exists_squeezed`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

/-- A vector at a point of a tube with given coordinates. -/
theorem exists_tangent_tube {f : Circle × ℂ → SphereThree}
    (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (q v : ℝ × ℂ) :
    ∃ w : TangentSpace (𝓡 3) (f (Circle.exp q.1, q.2)), ∀ G : SphereThree → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (f (Circle.exp q.1, q.2)) →
        mvfderiv (𝓡 3) G (f (Circle.exp q.1, q.2)) w =
          fderiv ℝ (fun p : ℝ × ℂ => G (f (Circle.exp p.1, p.2))) q v := by
  set L : ℝ × ℂ → SphereThree := fun p => f (Circle.exp p.1, p.2)
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) L q :=
    ((hf.comp contMDiff_unrollTube) q).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) L q v, fun G hG => ?_⟩
  have h := mfderiv_comp q hG hL
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- The differential of the height in a tube whose discs are scaled near the core. -/
theorem fderiv_tubeHeight_scaled {f g : Circle × ℂ → SphereThree}
    (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) {r : ℝ}
    (h : ∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → g (z, w) = f (z, r • w)) {s : ℝ} {w : ℂ} (hw : ‖w‖ < 1)
    (v : ℝ × ℂ) :
    fderiv ℝ (tubeHeight g) (s, w) v = fderiv ℝ (tubeHeight f) (s, r • w) (v.1, r • v.2) := by
  set L : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hev : tubeHeight g =ᶠ[𝓝 (s, w)] tubeHeight f ∘ L := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
      (show ‖((s, w) : ℝ × ℂ).2‖ < 1 from hw)] with p hp
    show (g (Circle.exp p.1, p.2)).1 3 = _
    rw [h _ _ hp.le]
    rfl
  rw [hev.fderiv_eq, fderiv_comp _ ((contDiff_tubeHeight hf).differentiable (by simp) _)
    L.differentiableAt, L.fderiv]
  rfl

namespace SpanningMap

variable {K : Knot} (T : SpanningMap K)

/-- Next to a ray of real direction the imaginary part of the angle is the direction. -/
theorem fderiv_im_angle_tube (s : ℝ) {r : ℝ} (hr : 0 < r) (v : ℝ × ℂ) :
    fderiv ℝ (fun p : ℝ × ℂ => (T.angle (T.tube (Circle.exp p.1, p.2))).im) (s, (r : ℂ)) v =
      v.2.im / r := by
  have hev : (fun p : ℝ × ℂ => (T.angle (T.tube (Circle.exp p.1, p.2))).im) =ᶠ[𝓝 (s, (r : ℂ))]
      fun p => p.2.im * ‖p.2‖⁻¹ := by
    filter_upwards [continuous_snd.continuousAt.eventually_ne
      (show ((s, (r : ℂ)) : ℝ × ℂ).2 ≠ 0 by simpa using hr.ne')] with p hp
    rw [T.angle_tube _ _ hp, Complex.div_ofReal_im, div_eq_mul_inv]
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (s, (r : ℂ)) :=
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt
  have hn : DifferentiableAt ℝ (fun p : ℝ × ℂ => ‖p.2‖⁻¹) (s, (r : ℂ)) := by
    refine ((contDiffAt_norm ℝ (n := 1) ?_).differentiableAt one_ne_zero).comp
      (s, (r : ℂ)) differentiableAt_snd |>.inv ?_
    · simpa using hr.ne'
    · simpa using hr.ne'
  rw [hev.fderiv_eq]
  refine (DFunLike.congr_fun (him.mul hn.hasFDerivAt).fderiv v).trans ?_
  simp [abs_of_pos hr, div_eq_inv_mul]

/-- The surface is regular for the height at a point of a ray on which the height is not
critical. -/
theorem surjective_of_ray {s r : ℝ} (hr : 0 < r)
    (h : fderiv ℝ (fun q : ℝ × ℝ => tubeHeight T.tube (q.1, q.2 • (1 : ℂ))) (s, r) ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((T.angle y).im, levelHeight y))
      (T.tube (Circle.exp s, (r : ℂ)))) := by
  set x := T.tube (Circle.exp s, (r : ℂ))
  have hf := T.isLocalDiffeomorph.contMDiff
  have hx : x ∉ K.1.sphereImage := fun h => by
    simpa [hr.ne'] using (T.tube_mem_iff _ _).1 h
  have hq : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (T.angle y).im) x :=
    ((Complex.imCLM.contMDiff (n := ∞)).contMDiffAt.comp _
      (T.contMDiffAt_angle hx)).mdifferentiableAt (by simp)
  have hz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) levelHeight x :=
    (PropertyR.SurgerySphere.contMDiff_sphereHeight x).mdifferentiableAt (by simp)
  set A := fderiv ℝ (tubeHeight T.tube) (s, (r : ℂ))
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, A (u.1, u.2 • (1 : ℂ)) ≠ 0 := by
    by_contra! hall
    refine h (ContinuousLinearMap.ext fun u => ?_)
    have hl : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 • (1 : ℂ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ))) (s, r) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ))).hasFDerivAt
    have hrs : ((s, r) : ℝ × ℝ).2 • (1 : ℂ) = (r : ℂ) := by simp
    rw [show (fun q : ℝ × ℝ => tubeHeight T.tube (q.1, q.2 • (1 : ℂ))) =
      tubeHeight T.tube ∘ fun q : ℝ × ℝ => (q.1, q.2 • (1 : ℂ)) from rfl,
      fderiv_comp _ ((contDiff_tubeHeight hf).differentiable (by simp) _) hl.differentiableAt,
      hl.fderiv]
    show fderiv ℝ (tubeHeight T.tube) (s, r • (1 : ℂ)) (u.1, u.2 • (1 : ℂ)) = 0
    rw [show (r • (1 : ℂ)) = (r : ℂ) by simp]
    exact hall u
  intro p
  set v₀ : ℝ × ℂ := (0, ((p.1 * r : ℝ) : ℂ) * Complex.I)
  set v : ℝ × ℂ := v₀ + ((p.2 - A v₀) / A (u.1, u.2 • (1 : ℂ))) • (u.1, u.2 • (1 : ℂ)) with hv
  obtain ⟨w, hw⟩ := exists_tangent_tube hf (s, (r : ℂ)) v
  refine ⟨w, (mfderiv_pair_apply hq hz w).trans (Prod.ext ?_ ?_)⟩
  · show mvfderiv (𝓡 3) (fun y => (T.angle y).im) x w = p.1
    rw [hw _ hq, T.fderiv_im_angle_tube s hr]
    simp [v, v₀, hr.ne']
  · show mvfderiv (𝓡 3) levelHeight x w = p.2
    rw [hw _ hz]
    show A v = p.2
    rw [hv, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu]
    ring

/-- The normal discs squeezed along their rays, by a motion that keeps the angle. -/
theorem exists_squeezed {U : Set SphereThree} (hU : IsOpen U) (hne : U.Nonempty)
    (hdisj : ∀ x ∈ U, x ∉ range T.tube) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
      (∀ x ∈ K.1.sphereImage, D x = x) ∧ T.angle ∘ D.symm = T.angle ∧
      (∀ z, ∀ w : ℂ, ‖w‖ ≤ 1 → D (T.tube (z, w)) = T.tube (z, r • w)) ∧
      ∀ x ∉ range T.tube, D x = x := by
  obtain ⟨D, c, -, hc, hcr, hD, hfix⟩ :=
    exists_discSqueeze T.isOpenEmbedding T.isLocalDiffeomorph hr hr1
  have hK : ∀ x ∈ K.1.sphereImage, D x = x := fun x hx => by
    obtain ⟨z, rfl⟩ := T.coreCircle_tube.symm ▸ hx
    simp [hD]
  refine ⟨D, GordonLuecke.isOrientationPreserving_of_eqOn_id hU hne
    fun x hx => hfix x (hdisj x hx), hK, funext fun x => ?_,
    fun z w hw => by rw [hD, hcr w hw], hfix⟩
  obtain ⟨y, rfl⟩ := D.bijective.2 x
  show T.angle (D.symm (D y)) = T.angle (D y)
  rw [D.symm_apply_apply]
  by_cases hy : y ∈ range T.tube
  · obtain ⟨⟨z, w⟩, rfl⟩ := hy
    rw [hD]
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    rw [T.angle_tube z w hw, T.angle_tube z _ (smul_ne_zero (hc w).ne' hw), norm_smul,
      Real.norm_of_nonneg (hc w).le, Complex.real_smul, Complex.ofReal_mul,
      mul_div_mul_left _ _ (by exact_mod_cast (hc w).ne')]
  · rw [hfix y hy]

end SpanningMap

end Canon.Sutured

end
