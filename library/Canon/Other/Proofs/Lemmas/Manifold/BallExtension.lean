import Canon.Other.Proofs.Lemmas.Analysis.SlowCutoff
import Canon.Other.Proofs.Lemmas.Knot.Alexander.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder.Absorption
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EmbeddingOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereMappingClass
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Point singularities of homeomorphisms of space can be removed

An injective map of space which is a diffeomorphism preserving orientation away from the origin
is changed within the unit ball to a diffeomorphism: the image of the unit sphere is made round by
the smooth Schoenflies theorem, the induced map of the sphere is isotopic to the identity, so it
extends radially, and what is left fixes the sphere and is blended into the identity with a cutoff
of small logarithmic slope.

## Main results

* `Canon.exists_diffeomorph_eqOn_unitSphere`: an orientation-preserving germ keeping the sphere
  and the ball agrees on the sphere with a diffeomorphism of space;
* `Canon.exists_smooth_eqOn_compl_unitBall`.
-/

noncomputable section

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The direction of a vector, a fixed point of the sphere for the zero vector. -/
private def unitDirection (x : E3) : UnitSphere 2 :=
  if h : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩

private theorem coe_unitDirection {x : E3} (h : x ≠ 0) :
    (unitDirection x : E3) = ‖x‖⁻¹ • x := by
  simp [unitDirection, h]

private theorem contMDiffAt_unitDirection {x : E3} (h : x ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ unitDirection x := by
  refine (contMDiffOn_unitSphere isOpen_ne ?_).contMDiffAt (isOpen_ne.mem_nhds h)
  exact ContDiffOn.congr (fun y hy =>
    (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).contDiffWithinAt)
    fun y hy => coe_unitDirection hy

/-- The radial extension of a family of maps of the sphere: the family is followed from the
radius one quarter to the radius one half. -/
private def radialExtension (F : ℝ × UnitSphere 2 → UnitSphere 2) (x : E3) : E3 :=
  ‖x‖ • (F (Real.smoothTransition (4 * ‖x‖ - 1), unitDirection x) : E3)

private theorem norm_radialExtension (F : ℝ × UnitSphere 2 → UnitSphere 2) (x : E3) :
    ‖radialExtension F x‖ = ‖x‖ := by
  simp [radialExtension, norm_smul]

private theorem radialExtension_eventuallyEq {F : ℝ × UnitSphere 2 → UnitSphere 2}
    (h0 : ∀ u, F (0, u) = u) : radialExtension F =ᶠ[𝓝 0] id :=
  eventually_of_mem (ball_mem_nhds 0 (show (0 : ℝ) < 1 / 4 by norm_num)) fun x hx => by
    rw [mem_ball_zero_iff] at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [radialExtension]
    · rw [radialExtension, Real.smoothTransition.zero_of_nonpos (by linarith), h0,
        coe_unitDirection hx0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul, id]

private theorem contDiff_radialExtension {F : ℝ × UnitSphere 2 → UnitSphere 2}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F) (h0 : ∀ u, F (0, u) = u) :
    ContDiff ℝ ∞ (radialExtension F) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_id.congr_of_eventuallyEq (radialExtension_eventuallyEq h0)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hl : ContDiffAt ℝ ∞ (fun y : E3 => Real.smoothTransition (4 * ‖y‖ - 1)) x :=
    Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul (contDiffAt_norm ℝ hx)).sub contDiffAt_const)
  have hm : ContMDiffAt (𝓡 3) (𝓡 2) ∞
      (fun y : E3 => F (Real.smoothTransition (4 * ‖y‖ - 1), unitDirection y)) x :=
    (hF.contMDiffAt).comp x (hl.contMDiffAt.prodMk (contMDiffAt_unitDirection hx))
  have hv : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun y : E3 => (F (Real.smoothTransition (4 * ‖y‖ - 1), unitDirection y) : E3)) x :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp x hm
  exact (contDiffAt_norm ℝ hx).smul (contMDiffAt_iff_contDiffAt.1 hv)

private theorem radialExtension_radialExtension {F G : ℝ × UnitSphere 2 → UnitSphere 2}
    (h : ∀ t u, G (t, F (t, u)) = u) (x : E3) :
    radialExtension G (radialExtension F x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialExtension]
  have hn := norm_ne_zero_iff.2 hx
  have hy : radialExtension F x ≠ 0 := norm_ne_zero_iff.1 (by rwa [norm_radialExtension])
  have hd : unitDirection (radialExtension F x) =
      F (Real.smoothTransition (4 * ‖x‖ - 1), unitDirection x) := Subtype.ext (by
    rw [coe_unitDirection hy, norm_radialExtension, radialExtension, smul_smul,
      inv_mul_cancel₀ hn, one_smul])
  conv_lhs => rw [radialExtension, norm_radialExtension, hd, h, coe_unitDirection hx, smul_smul,
    mul_inv_cancel₀ hn, one_smul]

/-- A map of the sphere isotopic to the identity extends to a diffeomorphism of space which
keeps norms and is the identity near the origin. -/
private theorem exists_radialExtension {f : UnitSphere 2 → UnitSphere 2}
    (hf : IsSmoothlyIsotopicToId (𝓡 2) (∅ : Set (UnitSphere 2)) f) :
    ∃ Φ : E3 ≃ₘ[ℝ] E3, (∀ x, ‖Φ x‖ = ‖x‖) ∧ (Φ : E3 → E3) =ᶠ[𝓝 0] id ∧
      ∀ u : UnitSphere 2, Φ u = f u := by
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := hf
  have hG0 : ∀ u, G (0, u) = u := fun u => by conv_lhs => rw [← h0 u, hGF]
  refine ⟨⟨⟨radialExtension F, radialExtension G, radialExtension_radialExtension hGF,
    radialExtension_radialExtension hFG⟩, (contDiff_radialExtension hF h0).contMDiff,
    (contDiff_radialExtension hG hG0).contMDiff⟩, norm_radialExtension F,
    radialExtension_eventuallyEq h0, fun u => ?_⟩
  have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
  have hd : unitDirection (u : E3) = u := Subtype.ext (by
    rw [coe_unitDirection (ne_zero_of_mem_unit_sphere u), hu, inv_one, one_smul])
  show radialExtension F u = f u
  rw [radialExtension, hu, hd, Real.smoothTransition.one_of_one_le (by norm_num), h1, one_smul]

/-- The determinants of the derivatives of inverse maps are inverse. -/
private theorem det_fderiv_mul_det_fderiv {F G : E3 → E3} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (h : LeftInverse G F) (x : E3) :
    (fderiv ℝ G (F x)).det * (fderiv ℝ F x).det = 1 := by
  have hd := ((hG (F x)).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv
  rw [show G ∘ F = id from funext h, fderiv_id] at hd
  have h3 := congrArg (fun L : E3 →L[ℝ] E3 => LinearMap.det L.toLinearMap) hd
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at h3
  exact h3.symm

/-- A diffeomorphism of space which is the identity near a point has positive determinant. -/
private theorem det_fderiv_pos_of_eventuallyEq_id (Φ : E3 ≃ₘ[ℝ] E3)
    (h : (Φ : E3 → E3) =ᶠ[𝓝 0] id) (x : E3) : 0 < (fderiv ℝ Φ x).det := by
  have hc : Continuous fun y => (fderiv ℝ Φ y).det :=
    ContinuousLinearMap.continuous_det.comp (Φ.contDiff.continuous_fderiv (by simp))
  have hne : ∀ y, (fderiv ℝ Φ y).det ≠ 0 := fun y =>
    right_ne_zero_of_mul_eq_one (det_fderiv_mul_det_fderiv (Φ.contDiff.differentiable (by simp))
      (Φ.symm.contDiff.differentiable (by simp)) Φ.symm_apply_apply y)
  have h1 : (fderiv ℝ Φ 0).det = 1 := by
    rw [h.fderiv_eq, fderiv_id]; exact LinearMap.det_id
  by_contra hx
  obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ (0 : E3))
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [h1]; exact zero_le_one⟩)
  exact hne y hy

/-- The segment from the identity to a map fixing the tangent plane of the sphere at a point and
keeping the side of the normal consists of maps of positive determinant. -/
private theorem det_blend_pos {C : E3 →L[ℝ] E3} {x : E3} (hx : ‖x‖ = 1)
    (hC : ∀ v, ⟪x, v⟫ = 0 → C v = v) (ha : 0 < ⟪x, C x⟫) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < ((1 - c) • ContinuousLinearMap.id ℝ E3 + c • C).det := by
  set g : ℝ → E3 →L[ℝ] E3 := fun s => (1 - s) • ContinuousLinearMap.id ℝ E3 + s • C
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (g s).det ≠ 0 := fun s hs h0 => by
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
    replace hv : (1 - s) • v + s • C v = 0 := hv
    set r : ℝ := ⟪x, v⟫
    have hw : ⟪x, v - r • x⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]; simp [r]
    have hCv : C v = r • C x + (v - r • x) := by
      rw [← map_smul, ← hC _ hw, ← map_add, add_sub_cancel]
    have h2 := congrArg (fun y => ⟪x, y⟫) hv
    simp only [hCv, inner_add_right, real_inner_smul_right, hw, inner_zero_right, add_zero] at h2
    have hpos : 0 < (1 - s) + s * ⟪x, C x⟫ := by
      rcases hs.1.eq_or_lt with rfl | h
      · simp
      · have := mul_pos h ha; linarith [hs.2]
    have hr : r = 0 := (mul_eq_zero.1 (show r * ((1 - s) + s * ⟪x, C x⟫) = 0 by
      linarith [h2])).resolve_right hpos.ne'
    rwa [hCv, hr, zero_smul, zero_smul, zero_add, sub_zero, ← add_smul, sub_add_cancel,
      one_smul] at hv
  by_contra hlt
  have hcont : ContinuousOn (fun s => (g s).det) (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  have h1 : (g 0).det = 1 := by
    simp only [g, sub_zero, one_smul]
    rw [show (0 : ℝ) • C = 0 from zero_smul ℝ C, add_zero]
    exact LinearMap.det_id
  obtain ⟨s, hs, hs0⟩ := isPreconnected_Icc.intermediate_value hc
    (left_mem_Icc.2 zero_le_one) hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hlt, h1.symm ▸ zero_le_one⟩)
  exact hne s hs hs0

/-- A vector orthogonal to a point of the sphere is the image of a tangent vector. -/
private theorem exists_differential_coe_eq (u : UnitSphere 2) {v : E3} (hv : ⟪(u : E3), v⟫ = 0) :
    ∃ w, differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3) u w = v := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have h : v ∈ (ℝ ∙ (u : E3))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
  rw [← range_mvfderiv_subtypeVal (n := 2) u] at h
  exact h

/-- The image of a tangent vector is orthogonal to the point. -/
private theorem inner_differential_coe (u : UnitSphere 2) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪(u : E3), differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3) u w⟫ = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.1
  rw [← range_mvfderiv_subtypeVal (n := 2) u]
  exact ⟨w, rfl⟩

/-- The differential of a map of the sphere is the derivative of a map of space extending it. -/
private theorem differential_coe_differential {k : E3 → E3} {f : UnitSphere 2 → UnitSphere 2}
    {u : UnitSphere 2} (hk : DifferentiableAt ℝ k u) (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f u)
    (hkf : ∀ v : UnitSphere 2, k v = f v) (w : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3) (f u)
        (differential (𝓡 2) (𝓡 2) f u w) =
      fderiv ℝ k u (differential (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3) u w) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hι : ∀ v : UnitSphere 2,
      MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : UnitSphere 2 → E3) v := fun v =>
    (contMDiff_coe_sphere (m := ∞) (n := 2)).mdifferentiableAt (by simp)
  have h1 := ((hι (f u)).hasMFDerivAt.comp u hf.hasMFDerivAt)
  rw [show (Subtype.val : UnitSphere 2 → E3) ∘ f = k ∘ Subtype.val from
    funext fun v => (hkf v).symm] at h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1
    (hk.hasFDerivAt.hasMFDerivAt.comp u (hι u).hasMFDerivAt)) w

/-- At a point of the sphere a map which keeps the ball inside moves the normal outward. -/
private theorem inner_fderiv_pos {k : E3 → E3} {x : E3} (hx : ‖x‖ = 1)
    (hk : DifferentiableAt ℝ k x) (hkx : ‖k x‖ = 1) (hdet : (fderiv ℝ k x).det ≠ 0)
    (htan : ∀ v, ⟪x, v⟫ = 0 → ⟪k x, fderiv ℝ k x v⟫ = 0)
    (hin : ∀ᶠ y in 𝓝 x, ‖y‖ < 1 → ‖k y‖ < 1) : 0 < ⟪k x, fderiv ℝ k x x⟫ := by
  set D := fderiv ℝ k x
  have hge : 0 ≤ ⟪k x, D x⟫ := by
    have h1 : HasDerivAt (fun t : ℝ => k (t • x)) (D x) 1 := by
      have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      have hd : HasFDerivAt k D ((1 : ℝ) • x) := by rw [one_smul]; exact hk.hasFDerivAt
      exact hd.comp_hasDerivAt 1 hl
    have h2 := h1.norm_sq
    rw [one_smul] at h2
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_mono _ (show Iio (1 : ℝ) ⊆ {(1 : ℝ)}ᶜ from fun t ht => ne_of_lt ht))
    have h4 : (0 : ℝ) ≤ 2 * ⟪k x, D x⟫ := by
      refine ge_of_tendsto h3 ?_
      have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 ∧ (‖t • x‖ < 1 → ‖k (t • x)‖ < 1) :=
        Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
          ((((continuous_id.smul continuous_const).tendsto' (1 : ℝ) x (one_smul ℝ x)).eventually
            hin).filter_mono nhdsWithin_le_nhds)
      filter_upwards [hev] with t ⟨ht, hkt⟩
      have hlt := hkt (by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg ht.1.le]; exact ht.2)
      rw [slope_def_field, one_smul, hkx, one_pow]
      exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (k (t • x))]) (by linarith [ht.2])
    linarith
  refine hge.lt_of_ne fun h0 => ?_
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    by_contra h; exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker) (k x)
  replace hv : D v = k x := hv
  have hw : ⟪x, v - ⟪x, v⟫ • x⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]; simp
  have hz : ⟪k x, D v⟫ = 0 := by
    rw [show v = ⟪x, v⟫ • x + (v - ⟪x, v⟫ • x) by abel, map_add, map_smul, inner_add_right,
      real_inner_smul_right, ← h0, htan _ hw]
    simp
  rw [hv, real_inner_self_eq_norm_sq, hkx] at hz
  norm_num at hz

/-- An orientation-preserving germ along the sphere which keeps the sphere and sends the inside
inside agrees on the sphere with a diffeomorphism of space that keeps norms and has positive
determinant. -/
theorem exists_diffeomorph_eqOn_unitSphere {k : E3 → E3} {W : Set E3} (hW : IsOpen W)
    (hSW : sphere (0 : E3) 1 ⊆ W) (hk : ContDiffOn ℝ ∞ k W)
    (hdet : ∀ x ∈ W, 0 < (fderiv ℝ k x).det) (hinj : InjOn k (sphere 0 1))
    (hS : k '' sphere 0 1 = sphere 0 1) (hin : ∀ x ∈ W, ‖x‖ < 1 → ‖k x‖ < 1) :
    ∃ Φ : E3 ≃ₘ[ℝ] E3, (∀ x, ‖Φ x‖ = ‖x‖) ∧ (∀ x, 0 < (fderiv ℝ Φ x).det) ∧
      EqOn Φ k (sphere 0 1) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have : Nonempty (UnitSphere 2) := ⟨unitDirection 0⟩
  let f : UnitSphere 2 → UnitSphere 2 := fun u => ⟨k u, hS.le (mem_image_of_mem k u.2)⟩
  have hkd : ∀ u : UnitSphere 2, DifferentiableAt ℝ k u := fun u =>
    (hk.contDiffAt (hW.mem_nhds (hSW u.2))).differentiableAt (by simp)
  have hfm : ContMDiff (𝓡 2) (𝓡 2) ∞ f := by
    have h : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : UnitSphere 2 => k u := fun u =>
      (hk.contDiffAt (hW.mem_nhds (hSW u.2))).contMDiffAt.comp u
        (contMDiff_coe_sphere (n := 2)).contMDiffAt
    exact h.codRestrict_sphere (n := 2) fun u : UnitSphere 2 => (f u).2
  have hfd : ∀ u, MDifferentiableAt (𝓡 2) (𝓡 2) f u := fun u =>
    hfm.mdifferentiableAt (by simp)
  have hfdd := fun u => differential_coe_differential (hkd u) (hfd u) (fun _ => rfl)
  have hDinj : ∀ x ∈ W, Injective (fderiv ℝ k x) := fun x hx => by
    refine LinearMap.ker_eq_bot.1 ?_
    by_contra h; exact (hdet x hx).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  have hbij : ∀ u, Bijective (differential (𝓡 2) (𝓡 2) f u) := fun u => by
    have hi : Injective (differential (𝓡 2) (𝓡 2) f u) := fun a b hab =>
      injective_mvfderiv_subtypeVal_sphere u (hDinj _ (hSW u.2)
        ((hfdd u a).symm.trans ((congrArg _ hab).trans (hfdd u b))))
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (differential (𝓡 2) (𝓡 2) f u).toLinearMap)).1 hi⟩
  have hfinj : Injective f := fun u v h =>
    Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h))
  have hfsurj : Surjective f := fun v => by
    obtain ⟨x, hx, hxv⟩ := hS.ge v.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxv⟩
  have hfl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f := fun u =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hfm.contMDiffOn hfinj.injOn (fun v _ => hbij v)
      (mem_univ u)
  let e := hfl.diffeomorphOfBijective ⟨hfinj, hfsurj⟩
  have hor : IsOrientationPreserving (ManifoldOrientation.sphere 2)
      (ManifoldOrientation.sphere 2) f := fun u => by
    refine (preservesOrientation_or_neg (hbij u) _ _).resolve_right fun hn => ?_
    set df := differential (𝓡 2) (𝓡 2) f u
    set B₀ : E3 ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofBijective _ (bijective_sphereNormalMap (n := 2) u)).symm
    set T : ℝ × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
      LinearMap.id.prodMap df.toLinearMap
    -- the map with the same tangential part which keeps the normal reverses orientation
    set B : E3 →ₗ[ℝ] E3 := (sphereNormalMap (f u)).toLinearMap ∘ₗ T ∘ₗ B₀.toLinearMap
    have hB : ∀ t w, B (sphereNormalMap u (t, w)) = sphereNormalMap (f u) (t, df w) := fun t w => by
      show (sphereNormalMap (f u)) (T (B₀ (sphereNormalMap u (t, w)))) = _
      rw [show B₀ (sphereNormalMap u (t, w)) = (t, w) from
        (LinearEquiv.ofBijective _ (bijective_sphereNormalMap (n := 2) u)).symm_apply_apply (t, w)]
      rfl
    have hBneg : LinearMap.det B < 0 := by
      have hT : PreservesOrientation T
          (prodOrientation realOrientation (sphereTangentOrientation u))
          (-(prodOrientation realOrientation (sphereTangentOrientation (f u)))) := by
        rw [← prodOrientation_neg_right]
        exact (preservesOrientation_id realOrientation).prodMap hn
      have h1 := PreservesOrientation.comp
        (show PreservesOrientation T
          (-(prodOrientation realOrientation (sphereTangentOrientation u)))
          (prodOrientation realOrientation (sphereTangentOrientation (f u))) by
            convert preservesOrientation_neg_iff.2 hT using 1
            exact (neg_neg (prodOrientation realOrientation (sphereTangentOrientation (f u)))).symm)
        (preservesOrientation_sphereNormalMap (f u))
      have h2 : PreservesOrientation (B ∘ₗ (sphereNormalMap u).toLinearMap)
          (-(prodOrientation realOrientation (sphereTangentOrientation u)))
          (euclideanOrientation 3) := by
        have hBT : B ∘ₗ (sphereNormalMap u).toLinearMap =
            (sphereNormalMap (f u)).toLinearMap ∘ₗ T := LinearMap.ext fun p => hB p.1 p.2
        rw [hBT]; exact h1
      have h3 : ¬ PreservesOrientation B (euclideanOrientation 3) (euclideanOrientation 3) :=
        fun h => ((preservesOrientation_sphereNormalMap u).comp h).not_neg <| by
          convert preservesOrientation_neg_iff.2 h2 using 1
          exact (neg_neg (prodOrientation realOrientation (sphereTangentOrientation u))).symm
      rw [preservesOrientation_self_iff_det_pos] at h3
      refine (not_lt.1 h3).lt_of_ne fun h0 => ?_
      refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 ?_)
      exact (bijective_sphereNormalMap (n := 2) (f u)).1.comp
        ((Injective.prodMap injective_id (hbij u).1).comp B₀.injective)
    set A := fderiv ℝ k (u : E3)
    let Be : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofBijective B ⟨by
      refine LinearMap.ker_eq_bot.1 ?_
      by_contra h; exact hBneg.ne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h), by
      refine LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 ?_)
      by_contra h; exact hBneg.ne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)⟩
    set C : E3 →L[ℝ] E3 := (Be.symm.toLinearMap ∘ₗ A.toLinearMap).toContinuousLinearMap
    have hux : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hC : ∀ v, ⟪(u : E3), v⟫ = 0 → C v = v := fun v hv => by
      obtain ⟨w, rfl⟩ := exists_differential_coe_eq u hv
      show Be.symm (A _) = _
      rw [LinearEquiv.symm_apply_eq]
      have e1 := hB 0 w
      simp only [sphereNormalMap, ContinuousLinearMap.coprod_apply, zero_smul, zero_add,
        ContinuousLinearMap.toSpanSingleton_apply] at e1
      exact (hfdd u w).symm.trans e1.symm
    have hinner : ∀ z, ⟪((f u : UnitSphere 2) : E3), B z⟫ = ⟪(u : E3), z⟫ := fun z => by
      obtain ⟨⟨t, w⟩, rfl⟩ := (bijective_sphereNormalMap (n := 2) u).2 z
      rw [hB]
      simp only [sphereNormalMap, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      erw [inner_differential_coe, inner_differential_coe]
    have ha : 0 < ⟪(u : E3), C u⟫ := by
      have h := inner_fderiv_pos hux (hkd u) (norm_eq_of_mem_sphere (f u))
        (hdet _ (hSW u.2)).ne' (fun v hv => by
          obtain ⟨w, rfl⟩ := exists_differential_coe_eq u hv
          rw [← hfdd u w]
          exact inner_differential_coe (f u) _)
        (eventually_of_mem (hW.mem_nhds (hSW u.2)) hin)
      rwa [← hinner, show B (C u) = A u from Be.apply_symm_apply _]
    have hCpos := det_blend_pos hux hC ha (right_mem_Icc.2 zero_le_one)
    simp only [sub_self] at hCpos
    rw [show (0 : ℝ) • ContinuousLinearMap.id ℝ E3 = 0 from
      zero_smul ℝ (ContinuousLinearMap.id ℝ E3),
      zero_add, show (1 : ℝ) • C = C from one_smul ℝ C] at hCpos
    have hA : A.det = LinearMap.det B * C.det := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_comp]
      exact congrArg LinearMap.det (LinearMap.ext fun z => (Be.apply_symm_apply (A z)).symm)
    exact (mul_neg_of_neg_of_pos hBneg hCpos).not_gt (hA ▸ hdet _ (hSW u.2))
  let m : markedDiffeomorphismGroup (ManifoldOrientation.sphere 2) (∅ : Set (UnitSphere 2)) :=
    ⟨e.toHomeomorph, ⟨⟨e.contMDiff, e.symm.contMDiff⟩, hor, image_empty _⟩⟩
  have hiso := MappingClassGroup.mk_eq_one_iff.1
    ((MappingClassGroup.subsingleton_sphere (ManifoldOrientation.sphere 2)).elim
      (MappingClassGroup.mk _ _ m) 1)
  obtain ⟨Φ, hn, h0, hΦ⟩ := exists_radialExtension hiso
  exact ⟨Φ, hn, det_fderiv_pos_of_eventuallyEq_id Φ h0, fun x hx => hΦ ⟨x, hx⟩⟩

/-- A map with a strict invertible derivative is injective near the point and carries its
neighbourhoods to neighbourhoods. -/
private theorem locally_injOn_and_map_nhds {g : E3 → E3} {x : E3} (hg : ContDiffAt ℝ ∞ g x)
    (hd : (fderiv ℝ g x).det ≠ 0) :
    (∃ N ∈ 𝓝 x, InjOn g N) ∧ map g (𝓝 x) = 𝓝 (g x) := by
  let L : E3 ≃L[ℝ] E3 :=
    (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hd
  have hs : HasStrictFDerivAt g (L : E3 →L[ℝ] E3) x := by
    simpa [L] using hg.hasStrictFDerivAt (by simp)
  exact ⟨⟨_, (hs.toOpenPartialHomeomorph g).open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph g).injOn⟩,
    hs.map_nhds_eq_of_equiv⟩

/-- A local homeomorphism of the closed ball which fixes the sphere, keeps the ball and takes only
the origin to the origin is a bijection of the ball. -/
private theorem injOn_closedBall_and_image_ball {g : E3 → E3}
    (hc : ContinuousOn g (closedBall 0 1))
    (hloc : ∀ x ∈ closedBall (0 : E3) 1, ∃ N ∈ 𝓝 x, InjOn g N)
    (hopen : ∀ x ∈ ball (0 : E3) 1, map g (𝓝 x) = 𝓝 (g x))
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) (hfix : ∀ x ∈ sphere (0 : E3) 1, g x = x)
    (hg0 : g 0 = 0) (hzero : ∀ x ∈ ball (0 : E3) 1, g x = 0 → x = 0) :
    InjOn g (closedBall 0 1) ∧ g '' ball 0 1 = ball 0 1 := by
  have hcases : ∀ x ∈ closedBall (0 : E3) 1, x ∈ sphere (0 : E3) 1 ∨ x ∈ ball (0 : E3) 1 :=
    fun x hx => by
    rcases (mem_closedBall.1 hx).eq_or_lt with h | h
    · exact .inl h
    · exact .inr h
  have hnot : ∀ x ∈ sphere (0 : E3) 1, g x ∉ ball (0 : E3) 1 := fun x hx h => by
    rw [hfix x hx, mem_ball, mem_sphere.1 hx] at h
    exact lt_irrefl _ h
  have hcb : IsCompact (closedBall (0 : E3) 1 ×ˢ closedBall (0 : E3) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  set Q : Set (E3 × E3) :=
    {p | p ∈ closedBall (0 : E3) 1 ×ˢ closedBall (0 : E3) 1 ∧ g p.1 = g p.2 ∧ p.1 ≠ p.2}
  have hQ : IsCompact Q := by
    refine hcb.of_isClosed_subset ?_ fun p hp => hp.1
    refine isClosed_iff_clusterPt.2 fun p hp => ?_
    have hpB : p ∈ closedBall (0 : E3) 1 ×ˢ closedBall (0 : E3) 1 :=
      hcb.isClosed.closure_subset (clusterPt_principal_iff_frequently.1 hp |>.mem_closure |>
        closure_mono fun q hq => hq.1)
    have hev : ∃ᶠ q in 𝓝 p, q ∈ Q := clusterPt_principal_iff_frequently.1 hp
    refine ⟨hpB, ?_, fun h => ?_⟩
    · have hcl : IsClosed {q | q ∈ closedBall (0 : E3) 1 ×ˢ closedBall (0 : E3) 1 ∧
          g q.1 = g q.2} :=
        hcb.isClosed.isClosed_eq
          (hc.comp continuousOn_fst fun q hq => hq.1)
          (hc.comp continuousOn_snd fun q hq => hq.2)
      exact (hcl.closure_subset (closure_mono (show Q ⊆ {q | q ∈
          closedBall (0 : E3) 1 ×ˢ closedBall (0 : E3) 1 ∧
          g q.1 = g q.2} from fun q hq => ⟨hq.1, hq.2.1⟩) hev.mem_closure)).2
    · obtain ⟨N, hN, hNi⟩ := hloc p.1 hpB.1
      obtain ⟨q, hq, hqN⟩ := (hev.and_eventually
        (prod_mem_nhds hN (h ▸ hN))).exists
      exact hq.2.2 (hNi hqN.1 hqN.2 hq.2.1)
  set U : Set E3 := (fun p : E3 × E3 => g p.1) '' Q
  have hUc : IsClosed U :=
    (hQ.image_of_continuousOn (hc.comp continuousOn_fst fun q hq => hq.1.1)).isClosed
  have hUo : IsOpen (U ∩ ball 0 1) := isOpen_iff_mem_nhds.2 fun y ⟨⟨⟨a, b⟩, hab, hy⟩, hyb⟩ => by
    obtain ⟨⟨ha, hb⟩, he, hne⟩ := hab
    subst hy
    have ha' := (hcases a ha).resolve_left fun h => hnot a h hyb
    have hb' := (hcases b hb).resolve_left fun h => hnot b h (he ▸ hyb)
    obtain ⟨Na, Nb, hNa, hNb, hd⟩ := t2_separation_nhds hne
    have h1 : g '' (Na ∩ ball 0 1) ∈ 𝓝 (g a) := hopen a ha' ▸
      image_mem_map (inter_mem hNa (isOpen_ball.mem_nhds ha'))
    have h2 : g '' (Nb ∩ ball 0 1) ∈ 𝓝 (g a) := by
      rw [show g a = g b from he, ← hopen b hb']
      exact image_mem_map (inter_mem hNb (isOpen_ball.mem_nhds hb'))
    filter_upwards [h1, h2, isOpen_ball.mem_nhds hyb] with z hza hzb hz
    obtain ⟨a', ⟨haN, haB⟩, rfl⟩ := hza
    obtain ⟨b', ⟨hbN, hbB⟩, hb'e⟩ := hzb
    exact ⟨⟨(a', b'), ⟨⟨ball_subset_closedBall haB, ball_subset_closedBall hbB⟩, hb'e.symm,
      fun h => disjoint_left.1 hd haN ((show a' = b' from h) ▸ hbN)⟩, rfl⟩, hz⟩
  have hU : U ∩ ball 0 1 = ∅ := by
    by_contra hne
    have hsub := ((convex_ball (0 : E3) 1).isPreconnected).subset_left_of_subset_union hUo
      hUc.isOpen_compl (disjoint_compl_right.mono_left inter_subset_left)
      (fun y hy => (em (y ∈ U)).imp (fun h => ⟨h, hy⟩) id)
      (by obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne; exact ⟨y, hy.2, hy⟩)
    obtain ⟨⟨⟨a, b⟩, ⟨⟨ha, hb⟩, he, hne'⟩, h0⟩, -⟩ := hsub (mem_ball_self one_pos)
    change g a = 0 at h0
    have h0b : (0 : E3) ∈ ball (0 : E3) 1 := mem_ball_self one_pos
    have ha' := (hcases a ha).resolve_left fun h => hnot a h (h0.symm ▸ h0b)
    have hb' := (hcases b hb).resolve_left fun h => hnot b h ((he ▸ h0).symm ▸ h0b)
    exact hne' ((hzero a ha' h0).trans (hzero b hb' (he ▸ h0)).symm)
  refine ⟨fun a ha b hb hab => ?_, ?_⟩
  · rcases hcases a ha with ha' | ha' <;> rcases hcases b hb with hb' | hb'
    · rwa [hfix a ha', hfix b hb'] at hab
    · exact absurd (hab ▸ hmaps hb') (hnot a ha')
    · exact absurd (hab.symm ▸ hmaps ha') (hnot b hb')
    · by_contra hne
      exact eq_empty_iff_forall_notMem.1 hU (g a)
        ⟨⟨(a, b), ⟨⟨ha, hb⟩, hab, hne⟩, rfl⟩, hmaps ha'⟩
  · have hio : IsOpen (g '' ball 0 1) := isOpen_iff_mem_nhds.2 fun y ⟨x, hx, hy⟩ => by
      rw [← hy, ← hopen x hx]; exact image_mem_map (isOpen_ball.mem_nhds hx)
    have hC : IsClosed (g '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
    refine (hmaps.image_subset).antisymm ?_
    refine ((convex_ball (0 : E3) 1).isPreconnected).subset_left_of_subset_union hio
      hC.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => (em (y ∈ g '' closedBall 0 1)).imp (fun ⟨x, hx, hxy⟩ => ?_) id)
      ⟨0, mem_ball_self one_pos, 0, mem_ball_self one_pos, hg0⟩
    exact ⟨x, (hcases x hx).resolve_left fun h => hnot x h (hxy.symm ▸ hy), hxy⟩

/-- A germ fixing the sphere pointwise and keeping the inside extends over the ball. -/
private theorem exists_extension_of_fixed {k : E3 → E3} {W : Set E3} (hW : IsOpen W)
    (hSW : sphere (0 : E3) 1 ⊆ W) (hk : ContDiffOn ℝ ∞ k W)
    (hdet : ∀ x ∈ W, 0 < (fderiv ℝ k x).det) (hfix : ∀ x ∈ sphere (0 : E3) 1, k x = x)
    (hin : ∀ x ∈ W, ‖x‖ < 1 → ‖k x‖ < 1) :
    ∃ g : E3 → E3, (∀ x ∈ closedBall (0 : E3) 1, ContDiffAt ℝ ∞ g x ∧ 0 < (fderiv ℝ g x).det) ∧
      InjOn g (closedBall 0 1) ∧ g '' ball 0 1 = ball 0 1 ∧
      ∀ x ∈ sphere (0 : E3) 1, g =ᶠ[𝓝 x] k := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hkd : ∀ x ∈ W, DifferentiableAt ℝ k x := fun x hx =>
    (hk.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hS : ∀ x ∈ sphere (0 : E3) 1, ∀ c ∈ Icc (0 : ℝ) 1,
      0 < ((1 - c) • ContinuousLinearMap.id ℝ E3 + c • fderiv ℝ k x).det := fun x hx c hc => by
    have hx1 : ‖x‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hx
    have hC : ∀ v, ⟪x, v⟫ = 0 → fderiv ℝ k x v = v := fun v hv => by
      obtain ⟨w, rfl⟩ := exists_differential_coe_eq ⟨x, hx⟩ hv
      have h := differential_coe_differential (f := id) (u := ⟨x, hx⟩) (hkd x (hSW hx))
        mdifferentiableAt_id (fun v => hfix v v.2) w
      rw [show differential (𝓡 2) (𝓡 2) (id : UnitSphere 2 → UnitSphere 2) ⟨x, hx⟩ w = w by
        simp [differential, mfderiv_id]; rfl] at h
      exact h.symm
    refine det_blend_pos hx1 hC ?_ hc
    have h := inner_fderiv_pos hx1 (hkd x (hSW hx)) (by rw [hfix x hx, hx1])
      (hdet x (hSW hx)).ne' (fun v hv => by rw [hfix x hx, hC v hv, hv])
      (eventually_of_mem (hW.mem_nhds (hSW hx)) hin)
    rwa [hfix x hx] at h
  -- the room left by compactness
  let Ω : Set (ℝ × E3 × (E3 →L[ℝ] E3)) := {p | p.2.1 ∈ W ∧
    0 < ((1 - p.1) • ContinuousLinearMap.id ℝ E3 + p.1 • fderiv ℝ k p.2.1 + p.2.2).det}
  have hΩ : IsOpen Ω := by
    have hcont : ContinuousOn (fun p : ℝ × E3 × (E3 →L[ℝ] E3) =>
        ((1 - p.1) • ContinuousLinearMap.id ℝ E3 + p.1 • fderiv ℝ k p.2.1 + p.2.2).det)
        {p | p.2.1 ∈ W} := by
      refine ContinuousLinearMap.continuous_det.comp_continuousOn (ContinuousOn.add
        (ContinuousOn.add (by fun_prop) ?_) (by fun_prop))
      exact continuousOn_fst.smul ((hk.continuousOn_fderiv_of_isOpen hW (by simp)).comp
        (by fun_prop) fun p hp => hp)
    exact hcont.isOpen_inter_preimage (hW.preimage (by fun_prop)) isOpen_Ioi
  obtain ⟨δ, hδ, hthick⟩ := ((isCompact_Icc.prod ((isCompact_sphere (0 : E3) 1).prod
    (isCompact_singleton (x := (0 : E3 →L[ℝ] E3))))).exists_thickening_subset_open hΩ
    (show Icc (0 : ℝ) 1 ×ˢ (sphere (0 : E3) 1 ×ˢ {0}) ⊆ Ω by
      rintro ⟨c, x, L⟩ ⟨hc, hx, hL⟩
      rw [mem_singleton_iff] at hL
      subst hL
      exact ⟨hSW hx, by simpa using hS x hx c hc⟩))
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  have hηδ : η < δ := (min_le_left _ _).trans_lt (by linarith)
  set A : Set E3 := closedBall 0 1 ∩ {x | 1 - η ≤ ‖x‖}
  have hΩA : ∀ x ∈ A, ∀ c ∈ Icc (0 : ℝ) 1, ∀ L : E3 →L[ℝ] E3, ‖L‖ < δ → (c, x, L) ∈ Ω := by
    rintro x ⟨hx1, hx⟩ c hc L hL
    rw [mem_closedBall_zero_iff] at hx1
    replace hx : 1 - η ≤ ‖x‖ := hx
    have hn : 0 < ‖x‖ := by linarith
    refine hthick (mem_thickening_iff.2 ⟨(c, ‖x‖⁻¹ • x, 0), ⟨hc,
      by simp [norm_smul, hn.ne'], rfl⟩, ?_⟩)
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    refine max_lt hδ (max_lt ?_ (by simpa using hL))
    rw [dist_eq_norm, show x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul, one_mul,
      inv_mul_cancel₀ hn.ne', abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hAW : A ⊆ W := fun x hx =>
    (hΩA x hx 0 (left_mem_Icc.2 zero_le_one) 0 (by simpa using hδ)).1
  obtain ⟨M₀, hM₀⟩ := (((isCompact_closedBall (0 : E3) 1).inter_right
    (isClosed_le continuous_const continuous_norm)).exists_bound_of_continuousOn
    (f := fun x => fderiv ℝ k x - ContinuousLinearMap.id ℝ E3)
    (((hk.continuousOn_fderiv_of_isOpen hW (by simp)).mono hAW).sub continuousOn_const))
  set M : ℝ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMd : ∀ x ∈ A, ‖fderiv ℝ k x - ContinuousLinearMap.id ℝ E3‖ ≤ M := fun x hx =>
    (hM₀ x hx).trans (le_max_left _ _)
  have hdisp : ∀ x ∈ A, ‖k x - x‖ ≤ M * (1 - ‖x‖) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.1
    have hn : 0 < ‖x‖ := by linarith [show 1 - η ≤ ‖x‖ from hx.2]
    set u := ‖x‖⁻¹ • x
    have hu : u ∈ sphere (0 : E3) 1 := by simp [u, norm_smul, hn.ne']
    have hseg : segment ℝ x u ⊆ A := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hnorm : ‖a • x + b • u‖ = a * ‖x‖ + b := by
        rw [show a • x + b • u = (a + b * ‖x‖⁻¹) • x by rw [add_smul, mul_smul],
          norm_smul, Real.norm_of_nonneg (by positivity)]
        field_simp
      refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
      · rw [hnorm]; nlinarith
      · show 1 - η ≤ _
        rw [hnorm]
        nlinarith [show 1 - η ≤ ‖x‖ from hx.2]
    have h := (convex_segment x u).norm_image_sub_le_of_norm_fderiv_le (f := fun y => k y - y)
      (fun y hy => (hkd y (hAW (hseg hy))).sub differentiableAt_id)
      (fun y hy => by
        rw [fderiv_fun_sub (hkd y (hAW (hseg hy))) differentiableAt_fun_id, fderiv_fun_id]
        exact hMd y (hseg hy))
      (right_mem_segment ℝ x u) (left_mem_segment ℝ x u)
    have hxu : ‖x - u‖ = 1 - ‖x‖ := by
      rw [show x - u = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul, one_mul,
        inv_mul_cancel₀ hn.ne', abs_sub_comm, abs_of_nonneg (by linarith)]
    simpa [hfix u hu, hxu] using h
  -- the blend
  set ε : ℝ := min η (min δ 1 / (4 * M))
  have hM0 : 0 < M := by linarith
  have hε : 0 < ε := lt_min hη (by positivity)
  have hεη : ε ≤ η := min_le_left _ _
  have hεM : 2 * ε * M < δ := by
    have : ε * (4 * M) ≤ min δ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [min_le_left δ 1]
  set g : E3 → E3 := fun x => x + slowCutoff ε (1 - ‖x‖) • (k x - x)
  have hg_id : ∀ x : E3, ‖x‖ < 1 - ε → g =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    simp [g, slowCutoff_eq_zero hε (show ε ≤ 1 - ‖y‖ by linarith [show ‖y‖ < 1 - ε from hy])]
  have hg0 : g 0 = 0 := by
    have := (hg_id 0 (by rw [norm_zero]; linarith)).eq_of_nhds
    simpa using this
  have hgood : ∀ x ∈ closedBall (0 : E3) 1, ContDiffAt ℝ ∞ g x ∧ 0 < (fderiv ℝ g x).det := by
    intro x hx
    rcases lt_or_ge ‖x‖ (1 - ε) with h | h
    · refine ⟨contDiffAt_id.congr_of_eventuallyEq (hg_id x h), ?_⟩
      rw [(hg_id x h).fderiv_eq, fderiv_id]
      exact lt_of_lt_of_eq one_pos LinearMap.det_id.symm
    · have hxA : x ∈ A := ⟨hx, show 1 - η ≤ ‖x‖ by linarith⟩
      have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (show ‖x‖ ≠ 0 by linarith)
      have hkx := hk.contDiffAt (hW.mem_nhds (hAW hxA))
      have hχ : ContDiffAt ℝ ∞ (fun y : E3 => slowCutoff ε (1 - ‖y‖)) x :=
        (contDiff_slowCutoff hε).contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_norm ℝ hx0))
      refine ⟨contDiffAt_id.add (hχ.smul (hkx.sub contDiffAt_id)), ?_⟩
      set s := 1 - ‖x‖
      set c := slowCutoff ε s
      set Dn := fderiv ℝ (fun y : E3 => ‖y‖) x
      have hDn : ‖Dn‖ ≤ 1 := by
        have := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E3)) (x₀ := x)
        simpa using this
      set L : E3 →L[ℝ] E3 := ((deriv (slowCutoff ε) s) • (-Dn)).smulRight (k x - x)
      have hd : HasFDerivAt g
          ((1 - c) • ContinuousLinearMap.id ℝ E3 + c • fderiv ℝ k x + L) x := by
        have h1 : HasFDerivAt (fun y : E3 => slowCutoff ε (1 - ‖y‖))
            (deriv (slowCutoff ε) s • (-Dn)) x :=
          HasDerivAt.comp_hasFDerivAt (h₂ := slowCutoff ε) x
            ((contDiff_slowCutoff hε).differentiable (by simp) s).hasDerivAt
            ((((contDiffAt_norm ℝ hx0).differentiableAt
              (n := ∞) (by simp)).hasFDerivAt).const_sub 1)
        have h2 := (hasFDerivAt_id x).add
          (h1.smul ((hkd x (hAW hxA)).hasFDerivAt.sub (hasFDerivAt_id x)))
        refine h2.congr_fderiv ?_
        simp only [L, c, s, smul_sub, Pi.sub_apply, id_eq]
        module
      rw [hd.fderiv]
      refine (hΩA x hxA c ⟨slowCutoff_nonneg, slowCutoff_le_one⟩ L ?_).2
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, Real.norm_eq_abs]
      have hk' := hdisp x hxA
      have hs : 0 ≤ s := by linarith
      have hd' := abs_mul_deriv_slowCutoff_le hε hs
      rw [abs_mul, abs_of_nonneg hs] at hd'
      calc |deriv (slowCutoff ε) s| * ‖Dn‖ * ‖k x - x‖
          ≤ |deriv (slowCutoff ε) s| * 1 * (M * s) := by gcongr
        _ = M * (s * |deriv (slowCutoff ε) s|) := by ring
        _ ≤ M * (2 * ε) := by gcongr
        _ < δ := by linarith
  have hsph : ∀ x ∈ sphere (0 : E3) 1, g =ᶠ[𝓝 x] k := fun x hx => by
    rw [mem_sphere_zero_iff_norm] at hx
    filter_upwards [(isOpen_lt (continuous_const.sub continuous_norm) continuous_const).mem_nhds
      (show (1 : ℝ) - ‖x‖ < slowRadius ε by rw [hx, sub_self]; exact slowRadius_pos hε)] with y hy
    simp [g, slowCutoff_eq_one hε (show 1 - ‖y‖ ≤ slowRadius ε from le_of_lt hy)]
  have hmaps : MapsTo g (ball 0 1) (ball 0 1) := fun x hx => by
    rcases lt_or_ge ‖x‖ (1 - ε) with h | h
    · rw [(hg_id x h).eq_of_nhds]; exact hx
    · refine (convex_ball (0 : E3) 1).add_smul_sub_mem hx ?_
        ⟨slowCutoff_nonneg, slowCutoff_le_one⟩
      rw [mem_ball_zero_iff] at hx ⊢
      exact hin x (hAW ⟨mem_closedBall_zero_iff.2 hx.le, show 1 - η ≤ ‖x‖ by linarith⟩) hx
  obtain ⟨hinj, himg⟩ := injOn_closedBall_and_image_ball (g := g)
    (fun x hx => (hgood x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (locally_injOn_and_map_nhds (hgood x hx).1 (hgood x hx).2.ne').1)
    (fun x hx => (locally_injOn_and_map_nhds (hgood x (ball_subset_closedBall hx)).1
      (hgood x (ball_subset_closedBall hx)).2.ne').2)
    hmaps (fun x hx => (hsph x hx).eq_of_nhds.trans (hfix x hx)) hg0
    fun x hx h0 => by
      rcases lt_or_ge ‖x‖ (1 - ε) with h | h
      · simpa [(hg_id x h).eq_of_nhds] using h0
      · exfalso
        have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
        have hd' := hdisp x ⟨mem_closedBall_zero_iff.2 hx1.le, show 1 - η ≤ ‖x‖ by linarith⟩
        have hle : ‖x‖ ≤ ‖k x - x‖ := by
          have : x = -(slowCutoff ε (1 - ‖x‖) • (k x - x)) := eq_neg_of_add_eq_zero_left h0
          calc ‖x‖ = ‖slowCutoff ε (1 - ‖x‖) • (k x - x)‖ :=
                (congrArg norm this).trans (norm_neg _)
            _ ≤ 1 * ‖k x - x‖ := by
                rw [norm_smul, Real.norm_of_nonneg slowCutoff_nonneg]
                gcongr
                exact slowCutoff_le_one
            _ = ‖k x - x‖ := one_mul _
        have hεM' : M * ε ≤ 1 / 4 := by
          have : ε * (4 * M) ≤ min δ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
          linarith [min_le_right δ 1]
        nlinarith
  exact ⟨g, hgood, hinj, himg, hsph⟩

/-- An injective continuous map of space, a diffeomorphism preserving orientation away from the
origin, is changed inside the unit ball to a map which is one everywhere. -/
theorem exists_smooth_eqOn_compl_unitBall {f : E3 → E3} (hc : Continuous f) (hinj : Injective f)
    (hs : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ ∞ f x ∧ 0 < (fderiv ℝ f x).det) :
    ∃ g : E3 → E3, ContDiff ℝ ∞ g ∧ (∀ x, 0 < (fderiv ℝ g x).det) ∧ Injective g ∧
      g '' ball 0 1 = f '' ball 0 1 ∧ EqOn g f (ball 0 1)ᶜ := by
  have hne : ∀ x ∈ sphere (0 : E3) 1, x ≠ 0 := fun x hx h => by simp [h] at hx
  obtain ⟨Ψ, hΨ⟩ := Alexander.exists_isotopy_image_sphere (f := f)
    (fun x hx => (hs x (hne x hx)).1) hinj.injOn fun x hx v _ hv => by
      by_contra hv0
      exact (hs x (hne x hx)).2.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2
        ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩))
  set F : E3 → E3 := Ψ.toFun 1
  set F' : E3 → E3 := Ψ.invFun 1
  have hF : ContDiff ℝ ∞ F := Ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hF' : ContDiff ℝ ∞ F' := Ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hFF' : ∀ x, F (F' x) = x := Ψ.right_inv 1
  have hF'F : ∀ x, F' (F x) = x := Ψ.left_inv 1
  have hdF := Ψ.det_fderiv_pos 1
  have hdF' : ∀ x, 0 < (fderiv ℝ F' x).det := fun x =>
    pos_of_mul_pos_right (det_fderiv_mul_det_fderiv (hF'.differentiable (by simp))
      (hF.differentiable (by simp)) hFF' x ▸ one_pos) (hdF _).le
  set k : E3 → E3 := F' ∘ f
  have hkc : Continuous k := hF'.continuous.comp hc
  have hki : Injective k := (LeftInverse.injective hFF').comp hinj
  have hkS : k '' sphere 0 1 = sphere 0 1 := by
    rw [image_comp, ← hΨ, image_image, image_congr fun x _ => hF'F x, image_id']
  have hks : ∀ x : E3, x ≠ 0 → ContDiffAt ℝ ∞ k x ∧ 0 < (fderiv ℝ k x).det := fun x hx => by
    refine ⟨hF'.contDiffAt.comp x (hs x hx).1, ?_⟩
    rw [((hF'.differentiable (by simp) _).hasFDerivAt.comp x
      ((hs x hx).1.differentiableAt (by simp)).hasFDerivAt).fderiv, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdF' _) (hs x hx).2
  -- the inside goes inside
  have hko : IsOpen (k '' ball 0 1) :=
    isOpen_image_of_continuousOn_injOn isOpen_ball hkc.continuousOn hki.injOn
  have hkcl : ∀ x ∈ closedBall (0 : E3) 1, ‖k x‖ ≤ 1 := by
    obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : E3) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hkc.norm.continuousOn
    refine fun x hx => le_trans (show ‖k x‖ ≤ ‖k x₀‖ from hmax hx) ?_
    rcases (mem_closedBall_zero_iff.1 hx₀).eq_or_lt with h | h
    · exact (mem_sphere_zero_iff_norm.1 (hkS ▸ mem_image_of_mem k
        (mem_sphere_zero_iff_norm.2 h))).le
    · exfalso
      -- the largest value would be an interior point of the image
      have he : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ sphere (0 : E3) 1 := by simp
      have hy1 : 1 ≤ ‖k x₀‖ :=
        (mem_sphere_zero_iff_norm.1 (hkS ▸ mem_image_of_mem k he)).ge.trans
          (hmax (sphere_subset_closedBall he))
      have hl : Tendsto (fun t : ℝ => t • k x₀) (𝓝[>] 1) (𝓝 (k x₀)) :=
        ((continuous_id.smul continuous_const).tendsto' (1 : ℝ) (k x₀) (one_smul ℝ _)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨t, ⟨x, hx, hxt⟩, ht⟩ := ((hl.eventually_mem (hko.mem_nhds (mem_image_of_mem k
        (mem_ball_zero_iff.2 h)))).and self_mem_nhdsWithin).exists
      have ht1 : (1 : ℝ) < t := ht
      have h2 : ‖k x‖ ≤ ‖k x₀‖ := hmax (ball_subset_closedBall hx)
      rw [hxt, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht1.le)] at h2
      nlinarith
  have hkb : MapsTo k (ball 0 1) (ball 0 1) := fun x hx => by
    refine mem_ball_zero_iff.2 ((hkcl x (ball_subset_closedBall hx)).lt_of_ne fun h1 => ?_)
    obtain ⟨y, hy, hyx⟩ := hkS.ge (mem_sphere_zero_iff_norm.2 h1)
    exact (mem_ball.1 (hki hyx ▸ hx)).ne (mem_sphere.1 hy)
  have hkbs : k '' ball 0 1 = ball 0 1 := by
    have hC : IsClosed (k '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image hkc).isClosed
    refine hkb.image_subset.antisymm ((convex_ball (0 : E3) 1).isPreconnected
      |>.subset_left_of_subset_union hko hC.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall))
      (fun y hy => (em (y ∈ k '' closedBall 0 1)).imp (fun ⟨x, hx, hxy⟩ => ⟨x, ?_, hxy⟩) id)
      ⟨k 0, hkb (mem_ball_self one_pos), mem_image_of_mem k (mem_ball_self one_pos)⟩)
    rcases (mem_closedBall_zero_iff.1 hx).eq_or_lt with h | h
    · exact absurd (mem_sphere_zero_iff_norm.1 (hkS ▸ mem_image_of_mem k
        (mem_sphere_zero_iff_norm.2 h))) (hxy ▸ (mem_ball_zero_iff.1 hy).ne)
    · exact mem_ball_zero_iff.2 h
  set W : Set E3 := {x | x ≠ 0}
  have hkW : ContDiffOn ℝ ∞ k W := fun x hx => (hks x hx).1.contDiffWithinAt
  have hin : ∀ x ∈ W, ‖x‖ < 1 → ‖k x‖ < 1 := fun x _ h =>
    mem_ball_zero_iff.1 (hkb (mem_ball_zero_iff.2 h))
  obtain ⟨Φ, hΦn, hΦd, hΦk⟩ := exists_diffeomorph_eqOn_unitSphere isOpen_ne hne hkW
    (fun x hx => (hks x hx).2) hki.injOn hkS hin
  have hΦd' : ∀ x, 0 < (fderiv ℝ Φ.symm x).det := fun x =>
    pos_of_mul_pos_right (det_fderiv_mul_det_fderiv (Φ.symm.contDiff.differentiable (by simp))
      (Φ.contDiff.differentiable (by simp)) Φ.apply_symm_apply x ▸ one_pos) (hΦd _).le
  obtain ⟨K, hK, hKi, hKb, hKS⟩ := exists_extension_of_fixed (k := Φ.symm ∘ k) isOpen_ne hne
    (Φ.symm.contDiff.comp_contDiffOn hkW)
    (fun x hx => by
      rw [((Φ.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
        ((hks x hx).1.differentiableAt (by simp)).hasFDerivAt).fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (hΦd' _) (hks x hx).2)
    (fun x hx => Φ.injective (by simp [hΦk hx]))
    (fun x hx h => by
      show ‖Φ.symm (k x)‖ < 1
      rw [← hΦn, Φ.apply_symm_apply]; exact hin x hx h)
  classical
  set g : E3 → E3 := fun x => if ‖x‖ < 1 then F (Φ (K x)) else f x
  have hcomp : ∀ x, x ∈ closedBall (0 : E3) 1 → ContDiffAt ℝ ∞ (fun y => F (Φ (K y))) x ∧
      0 < (fderiv ℝ (fun y => F (Φ (K y))) x).det := fun x hx => by
    refine ⟨hF.contDiffAt.comp x (Φ.contDiff.contDiffAt.comp x (hK x hx).1), ?_⟩
    have hd : HasFDerivAt (fun y => F (Φ (K y)))
        ((fderiv ℝ F (Φ (K x))).comp ((fderiv ℝ Φ (K x)).comp (fderiv ℝ K x))) x :=
      (hF.differentiable (by simp) _).hasFDerivAt.comp x
        ((Φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
          ((hK x hx).1.differentiableAt (by simp)).hasFDerivAt)
    rw [hd.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hdF _) (mul_pos (hΦd _) (hK x hx).2)
  have hin1 : ∀ x : E3, ‖x‖ ≤ 1 → g =ᶠ[𝓝 x] fun y => F (Φ (K y)) := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · filter_upwards [hKS x (mem_sphere_zero_iff_norm.2 h)] with y hy
      simp only [g]
      split_ifs
      · rfl
      · rw [hy]; simp [k, hFF']
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      simp only [g]
      rw [if_pos hy]
  have hout : ∀ x : E3, 1 < ‖x‖ → g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    simp only [g]
    rw [if_neg (not_lt.2 (le_of_lt hy))]
  have hgs : ∀ x, ContDiffAt ℝ ∞ g x ∧ 0 < (fderiv ℝ g x).det := fun x => by
    rcases le_or_gt ‖x‖ 1 with h | h
    · obtain ⟨h1, h2⟩ := hcomp x (mem_closedBall_zero_iff.2 h)
      exact ⟨h1.congr_of_eventuallyEq (hin1 x h), by rwa [(hin1 x h).fderiv_eq]⟩
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (show ‖x‖ ≠ 0 by linarith)
      exact ⟨(hs x hx0).1.congr_of_eventuallyEq (hout x h),
        by rw [(hout x h).fderiv_eq]; exact (hs x hx0).2⟩
  have hball : g '' ball 0 1 = f '' ball 0 1 := by
    rw [image_congr fun x hx => show g x = F (Φ (K x)) by
      simp [g, mem_ball_zero_iff.1 hx], ← image_image F, ← image_image Φ, hKb]
    have hΦb : Φ '' ball 0 1 = ball 0 1 := by
      ext y
      refine ⟨?_, fun hy => ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        simpa [hΦn] using hx
      · rw [mem_ball_zero_iff] at hy ⊢
        rwa [← hΦn, Φ.apply_symm_apply]
    rw [hΦb, show F '' ball 0 1 = F '' (k '' ball 0 1) by rw [hkbs], image_image]
    exact image_congr fun x _ => hFF' _
  refine ⟨g, contDiff_iff_contDiffAt.2 fun x => (hgs x).1, fun x => (hgs x).2, ?_, hball,
    fun x hx => if_neg (by simpa using hx)⟩
  intro a b hab
  by_cases ha : ‖a‖ < 1 <;> by_cases hb : ‖b‖ < 1
  · simp only [g, if_pos ha, if_pos hb] at hab
    exact hKi (mem_closedBall_zero_iff.2 ha.le) (mem_closedBall_zero_iff.2 hb.le)
      (Φ.injective (LeftInverse.injective hF'F hab))
  · obtain ⟨c, hc', hce⟩ := hball.le (mem_image_of_mem g (mem_ball_zero_iff.2 ha))
    rw [hab, show g b = f b from if_neg hb] at hce
    exact absurd (mem_ball_zero_iff.1 (hinj hce ▸ hc')) hb
  · obtain ⟨c, hc', hce⟩ := hball.le (mem_image_of_mem g (mem_ball_zero_iff.2 hb))
    rw [← hab, show g a = f a from if_neg ha] at hce
    exact absurd (mem_ball_zero_iff.1 (hinj hce ▸ hc')) ha
  · simp only [g, if_neg ha, if_neg hb] at hab
    exact hinj hab

end Canon

end
