import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscFilling
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Filling a map given near the rim of a disc

A smooth map of a neighbourhood of the horizontal unit circle in the product of the plane with a
line, immersive along the circle, which carries the circle to itself and respects the vertical
cylinder, extends, unchanged near the circle, to an immersion along the whole disc that embeds the
disc as near to it as we like and respects the cylinder.

## Main results

* `Canon.Chartwise.exists_plane_filling`: the filling in the plane;
* `Canon.Chartwise.exists_cylinder_filling`: the filling in the product.
-/

noncomputable section

open Set Metric Filter Function Topology Complex
open scoped Manifold ContDiff InnerProductSpace

namespace Canon.Chartwise

/-- A map with injective differential at a point has a smooth left inverse near it. -/
theorem exists_contDiffAt_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hinj : Injective (fderiv ℝ f x)) :
    ∃ L : E → E, ContDiffAt ℝ ∞ L (f x) ∧ ∀ᶠ y in 𝓝 x, L (f y) = y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let L : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ f x).toLinearMap)).1 hinj⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : E →L[ℝ] E) x := (hf.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hf.localInverse hL hn, hf.to_localInverse hL hn,
    (hf.hasStrictFDerivAt' hL hn).eventually_left_inverse⟩

/-- A map with a differentiable left inverse near a point has injective differential there. -/
theorem injective_fderiv_of_leftInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hL : DifferentiableAt ℝ L (f x))
    (hLf : ∀ᶠ y in 𝓝 x, L (f y) = y) : Injective (fderiv ℝ f x) := by
  have h1 := (hL.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq hLf)
  exact LeftInverse.injective (g := fderiv ℝ L (f x)) fun v => DFunLike.congr_fun h1 v

/-- A smooth map of a neighbourhood of the unit circle, immersive along it, which maps it to
itself injectively and inside to inside extends, unchanged near the circle, over the disc. -/
theorem exists_plane_filling {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hcirc : sphere 0 1 ⊆ V) (hf : ContDiffOn ℝ ∞ f V)
    (hd : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ f z)) (hinj : InjOn f (sphere 0 1))
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) (hin : ∀ z ∈ V, ‖z‖ < 1 → ‖f z‖ < 1) :
    ∃ (P : ℂ → ℂ) (O : Set ℂ), IsOpen O ∧ closedBall 0 1 ⊆ O ∧ ContDiffOn ℝ ∞ P O ∧
      InjOn P (closedBall 0 1) ∧ (∀ z, ‖z‖ < 1 → ‖P z‖ < 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ P z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, P w = f w := by
  obtain ⟨Φ, hΦc, hΦV, hΦf, hΦs, hΦs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) rfl (isCompact_sphere (0 : ℂ) 1) hV hcirc hf.contMDiffOn hinj
    fun z hz => by
      obtain ⟨L, hL, hLf⟩ :=
        exists_contDiffAt_leftInverse (hf.contDiffAt (hV.mem_nhds (hcirc hz))) (hd z hz)
      exact ⟨L, hL.contMDiffAt, hLf⟩
  have hΦd : ∀ z ∈ Φ.source, Injective (fderiv ℝ f z) := fun z hz => by
    refine injective_fderiv_of_leftInverse (L := Φ.symm)
      ((hf.contDiffAt (hV.mem_nhds (hΦV hz))).differentiableAt (by simp)) ?_ ?_
    · exact (contMDiffAt_iff_contDiffAt.1 (hΦs'.contMDiffAt (Φ.open_target.mem_nhds
        (hΦf ▸ Φ.map_source hz)))).differentiableAt (by simp)
    · exact eventually_of_mem (Φ.open_source.mem_nhds hz) fun y hy => hΦf ▸ Φ.left_inv hy
  obtain ⟨s, hs, hsΦ⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    Φ.open_source hΦc
  have hband : ∀ z : ℂ, |‖z‖ - 1| < min s 1 → z ∈ Φ.source := fun z hz => hsΦ (by
    have hz0 : ‖z‖ ≠ 0 := fun h => by
      rw [h] at hz
      simp at hz
    refine mem_thickening_iff.2 ⟨‖z‖⁻¹ • z, by simp [hz0], ?_⟩
    rw [dist_eq_norm, show z - ‖z‖⁻¹ • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm z, ← abs_mul, abs_norm, sub_mul, one_mul, inv_mul_cancel₀ hz0]
    exact hz.trans_le (min_le_left _ _))
  set σ := min s 1
  have hσ : 0 < σ := lt_min hs one_pos
  set u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univUnitBall
  have hus' : ContDiffOn ℝ ∞ u.symm (ball 0 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  have hu1 : ∀ z, ‖u z‖ < 1 := fun z => mem_ball_zero_iff.1 (u.map_source (mem_univ z))
  have hul : ∀ z, u.symm (u z) = z := fun z => u.left_inv (mem_univ z)
  have hur : ∀ z, ‖z‖ < 1 → u (u.symm z) = z := fun z hz => u.right_inv (mem_ball_zero_iff.2 hz)
  -- the exterior of a large disc lands in the band
  have hfar : ∀ ρ < (1 : ℝ), ∃ R, ∀ z, R < ‖z‖ → ρ < ‖u z‖ := fun ρ hρ => by
    obtain ⟨R, hR⟩ := (((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
      (hus'.continuousOn.mono (closedBall_subset_ball hρ))).isBounded).subset_closedBall 0
    exact ⟨R, fun z hz => not_le.1 fun h => hz.not_ge (mem_closedBall_zero_iff.1
      (hR ⟨u z, mem_closedBall_zero_iff.2 h, hul z⟩))⟩
  obtain ⟨R, hR⟩ := hfar (1 - σ) (by linarith)
  have hmem : ∀ z, R < ‖z‖ → u z ∈ Φ.source ∧ ‖f (u z)‖ < 1 := fun z hz => by
    have := hR z hz
    have hb := hband (u z) (abs_lt.2 ⟨by linarith, by linarith [hu1 z]⟩)
    exact ⟨hb, hin _ (hΦV hb) (hu1 z)⟩
  let g : ℂ → ℂ := fun z => u.symm (f (u z))
  have hgo : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hg : ContDiffOn ℝ ∞ g {z | R < ‖z‖} := hus'.comp
    (hf.comp hus.contDiffOn fun z hz => hΦV (hmem z hz).1) fun z hz =>
      mem_ball_zero_iff.2 (hmem z hz).2
  have hug : ∀ z, R < ‖z‖ → u (g z) = f (u z) := fun z hz => hur _ (hmem z hz).2
  obtain ⟨h, R', hRR', hh⟩ := exists_diffeomorph_eqOn_exterior_complex hg (fun z hz => by
      have hfu : f (u z) = Φ (u z) := by rw [hΦf]
      have hi : Injective (fderiv ℝ g z) := by
        refine injective_fderiv_of_leftInverse (L := fun y => u.symm (Φ.symm (u y)))
          ((hg.contDiffAt (hgo.mem_nhds hz)).differentiableAt (by simp)) ?_ ?_
        · refine ContDiffAt.differentiableAt (ContDiffAt.comp (g z) ?_
            ((contMDiffAt_iff_contDiffAt.1 (hΦs'.contMDiffAt (Φ.open_target.mem_nhds
              (by rw [hug z hz, hfu]; exact Φ.map_source (hmem z hz).1)))).comp (g z)
              hus.contDiffAt)) (n := ∞) (by simp)
          change ContDiffAt ℝ ∞ u.symm (Φ.symm (u (g z)))
          rw [hug z hz, hfu, Φ.left_inv (hmem z hz).1]
          exact hus'.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hu1 z)))
        · exact eventually_of_mem (hgo.mem_nhds hz) fun y hy => by
            rw [hug y hy, ← hΦf, Φ.left_inv (hmem y hy).1, hul]
      exact fun hdet => LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet
        (LinearMap.ker_eq_bot.2 hi))
    (fun x hx y hy hxy => by
      have h2 : f (u x) = f (u y) := by rw [← hug x hx, ← hug y hy, hxy]
      rw [← hul x, ← hul y, Φ.injOn (hmem x hx).1 (hmem y hy).1 (by rwa [hΦf])])
    (tendsto_cocompact_cocompact_of_norm fun M => by
      obtain ⟨ρ, hρ0, hρ1, hMρ⟩ : ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ u '' closedBall 0 M ⊆ ball 0 ρ := by
        obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ⟩ := exists_pos_lt_subset_ball (x := (0 : ℂ)) one_pos
          ((isCompact_closedBall (0 : ℂ) M).image hus.continuous).isClosed
          (image_subset_iff.2 fun x _ => mem_ball_zero_iff.2 (hu1 x))
        exact ⟨ρ, hρ0, hρ1, hρ⟩
      set B : Set ℂ := {w | ‖w‖ ∈ Icc (1 - σ / 2) 1}
      have hB : IsCompact B := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm) fun w hw => mem_closedBall_zero_iff.2 hw.2
      have hBΦ : B ⊆ Φ.source := fun w hw => hband w
        (abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
      have hlow : IsCompact (B ∩ (fun w => ‖f w‖) ⁻¹' Iic ρ) := hB.of_isClosed_subset
        (((hf.continuousOn.mono (hBΦ.trans hΦV)).norm).preimage_isClosed_of_isClosed
          (isClosed_Icc.preimage continuous_norm) isClosed_Iic) inter_subset_left
      obtain ⟨ρ', ⟨hρ'0, hρ'1⟩, hρ'⟩ := exists_pos_lt_subset_ball (x := (0 : ℂ)) one_pos
        hlow.isClosed fun w hw => mem_ball_zero_iff.2 (hw.1.2.lt_of_ne fun h => by
          have : ‖f w‖ ≤ ρ := hw.2
          rw [h1 w (mem_sphere_zero_iff_norm.2 h)] at this
          linarith)
      obtain ⟨R₁, hR₁⟩ := hfar (max ρ' (1 - σ / 2)) (max_lt hρ'1 (by linarith))
      refine ⟨max R R₁, fun z hz => ?_⟩
      obtain ⟨hz1, hz2⟩ := max_lt_iff.1 hz
      obtain ⟨h3, h4⟩ := max_lt_iff.1 (hR₁ z hz2)
      by_contra hle
      have h5 : ‖f (u z)‖ < ρ := by
        rw [← hug z hz1]
        exact mem_ball_zero_iff.1
          (hMρ (mem_image_of_mem u (mem_closedBall_zero_iff.2 (not_lt.1 hle))))
      exact h3.not_ge (mem_ball_zero_iff.1 (hρ' ⟨⟨h4.le, (hu1 z).le⟩, h5.le⟩)).le)
  classical
  let P : ℂ → ℂ := fun w => if ‖w‖ < 1 then u (h (u.symm w)) else f w
  obtain ⟨ρ₁, ⟨hρ₁0, hρ₁1⟩, hρ₁⟩ := exists_pos_lt_subset_ball (x := (0 : ℂ)) one_pos
    ((isCompact_closedBall (0 : ℂ) R').image hus.continuous).isClosed
    (image_subset_iff.2 fun x _ => mem_ball_zero_iff.2 (hu1 x))
  set a := max ρ₁ (1 - σ)
  have ha1 : a < 1 := max_lt hρ₁1 (by linarith)
  set O₁ : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < 1 + σ}
  have hO₁ : IsOpen O₁ := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hO₁Φ : O₁ ⊆ Φ.source := fun w hw => hband w
    (abs_lt.2 ⟨by linarith [hw.1, le_max_right ρ₁ (1 - σ)], by linarith [hw.2]⟩)
  have hPf : ∀ w ∈ O₁, P w = f w := fun w hw => by
    by_cases hw1 : ‖w‖ < 1
    · have hbig : R' < ‖u.symm w‖ := not_le.1 fun hle => by
        have := mem_ball_zero_iff.1 (hρ₁ ⟨_, mem_closedBall_zero_iff.2 hle, rfl⟩)
        rw [hur w hw1] at this
        linarith [hw.1, le_max_left ρ₁ (1 - σ)]
      simp only [P, if_pos hw1]
      rw [hh _ hbig, hug _ (hRR'.trans_lt hbig), hur w hw1]
    · exact if_neg hw1
  have hPball : ∀ w ∈ ball (0 : ℂ) 1, P w = u (h (u.symm w)) := fun w hw =>
    if_pos (mem_ball_zero_iff.1 hw)
  have hinner : ContDiffOn ℝ ∞ (fun w => u (h (u.symm w))) (ball 0 1) :=
    hus.comp_contDiffOn (h.contMDiff.contDiff.comp_contDiffOn hus')
  have hsub : closedBall 0 1 ⊆ ball (0 : ℂ) 1 ∪ O₁ := fun w hw => by
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · exact Or.inl (mem_ball_zero_iff.2 hlt)
    · exact Or.inr ⟨heq ▸ ha1, by linarith⟩
  have hsphere : ∀ w ∈ sphere (0 : ℂ) 1, w ∈ O₁ := fun w hw =>
    (hsub (sphere_subset_closedBall hw)).resolve_left fun hb =>
      (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1 hw)
  have hlt : ∀ w, ‖w‖ < 1 → ‖P w‖ < 1 := fun w hw => by
    rw [hPball w (mem_ball_zero_iff.2 hw)]
    exact hu1 _
  have heq : ∀ w ∈ sphere (0 : ℂ) 1, ‖P w‖ = 1 := fun w hw => by
    rw [hPf w (hsphere w hw)]
    exact h1 w hw
  refine ⟨P, ball 0 1 ∪ O₁, isOpen_ball.union hO₁, hsub, ?_, fun x hx y hy hxy => ?_, hlt,
    fun w hw => ?_, fun w hw => eventually_of_mem (hO₁.mem_nhds (hsphere w hw)) hPf⟩
  · rintro w (hw | hw)
    · exact ((hinner.contDiffAt (isOpen_ball.mem_nhds hw)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hw) hPball)).contDiffWithinAt
    · exact ((hf.contDiffAt (hV.mem_nhds (hΦV (hO₁Φ hw)))).congr_of_eventuallyEq
        (eventually_of_mem (hO₁.mem_nhds hw) hPf)).contDiffWithinAt
  · rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with hx1 | hx1 <;>
      rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with hy1 | hy1
    · rw [hPball x (mem_ball_zero_iff.2 hx1), hPball y (mem_ball_zero_iff.2 hy1)] at hxy
      rw [← hur x hx1, ← hur y hy1, h.injective (u.injOn (mem_univ _) (mem_univ _) hxy)]
    · exact absurd (hxy ▸ hlt x hx1) (heq y (mem_sphere_zero_iff_norm.2 hy1)).not_lt
    · exact absurd (hxy.symm ▸ hlt y hy1) (heq x (mem_sphere_zero_iff_norm.2 hx1)).not_lt
    · have hxs := mem_sphere_zero_iff_norm.2 hx1
      have hys := mem_sphere_zero_iff_norm.2 hy1
      rw [hPf x (hsphere x hxs), hPf y (hsphere y hys)] at hxy
      exact hinj hxs hys hxy
  · rcases hsub hw with hb | ho
    · rw [EventuallyEq.fderiv_eq (f := fun w => u (h (u.symm w)))
        (eventually_of_mem (isOpen_ball.mem_nhds hb) hPball)]
      refine injective_fderiv_of_leftInverse (L := fun y => u (h.symm (u.symm y)))
        ((hinner.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt (by simp)) ?_ ?_
      · exact ((hus.contDiffAt.comp _ (h.symm.contMDiff.contDiff.contDiffAt.comp _
          (hus'.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hu1 _))))))
          ).differentiableAt (by simp)
      · exact eventually_of_mem (isOpen_ball.mem_nhds hb) fun y hy => by
          rw [hul, h.symm_apply_apply, hur y (mem_ball_zero_iff.1 hy)]
    · rw [EventuallyEq.fderiv_eq (f := f) (eventually_of_mem (hO₁.mem_nhds ho) hPf)]
      exact hΦd w (hO₁Φ ho)

/-- Two vectors of the plane orthogonal to the same unit vector are proportional. -/
private lemma eq_smul_of_inner_eq_zero {t x : ℂ} (ht : ‖t‖ = 1) (hx : ⟪t, x⟫_ℝ = 0) :
    x = (x / t).im • (t * I) := by
  have ht0 : t ≠ 0 := norm_ne_zero_iff.1 (by rw [ht]; exact one_ne_zero)
  have hre : (x / t).re = 0 := by
    rw [Complex.inner] at hx
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
    simp [Complex.normSq_eq_norm_sq, ht, hx]
  calc x = x / t * t := (div_mul_cancel₀ x ht0).symm
    _ = ((x / t).im * I) * t := by
      congr 1
      apply Complex.ext <;> simp [hre]
    _ = _ := by simp only [Complex.real_smul]; ring

/-- The differential at a point `z` of the horizontal unit circle of a map carrying the circle to
itself and the vertical cylinder to itself, `t` being the plane part of the image. -/
private structure IsRimJet (M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) (z t : ℂ) : Prop where
  injective : Injective M
  norm_point : ‖z‖ = 1
  norm_image : ‖t‖ = 1
  flat : (M (z * I, 0)).2 = 0
  tangent : ⟪t, (M (z * I, 0)).1⟫_ℝ = 0
  vertical : ⟪t, (M (0, 1)).1⟫_ℝ = 0

namespace IsRimJet

variable {M : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)} {z t : ℂ} (h : IsRimJet M z t)
include h

/-- A plane vector in the radial and tangential directions. -/
private lemma decomp (v : ℂ) : ((v, (0 : ℝ)) : ℂ × ℝ) =
    (v / z).re • (z, (0 : ℝ)) + (v / z).im • (z * I, (0 : ℝ)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_point]; exact one_ne_zero)
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul]
  rw [show ((v / z).re : ℂ) * z + (v / z).im * (z * I) =
    ((v / z).re + (v / z).im * I) * z by ring, Complex.re_add_im, div_mul_cancel₀ _ hz0]

/-- The radial component of the image of the radial direction does not vanish. -/
private lemma radial_ne : ⟪t, (M (z, 0)).1⟫_ℝ ≠ 0 := fun h0 => by
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
    (f := M.toLinearMap)).1 h.injective (t, 0)
  have hdec : v = (v.1 / z).re • (z, (0 : ℝ)) + (v.1 / z).im • (z * I, (0 : ℝ)) +
      v.2 • ((0 : ℂ), (1 : ℝ)) := by
    rw [← h.decomp]
    simp
  have h5 := congrArg (fun q : ℂ × ℝ => ⟪t, q.1⟫_ℝ) hv
  simp only [ContinuousLinearMap.coe_coe] at h5
  rw [hdec] at h5
  simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, inner_add_right,
    inner_smul_right, h0, h.tangent, h.vertical, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    h.norm_image, one_pow] at h5
  exact zero_ne_one h5

/-- A plane vector whose image is a vertical vector plus a horizontal one orthogonal to `t` is
tangent to the circle. -/
private lemma re_eq_zero {v : ℂ} (hv : ⟪t, (M (v, 0)).1⟫_ℝ = 0) : (v / z).re = 0 := by
  rw [h.decomp v] at hv
  simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, inner_add_right, inner_smul_right,
    h.tangent, mul_zero, add_zero] at hv
  exact (mul_eq_zero.1 hv).resolve_right h.radial_ne

/-- The image of a tangent vector is horizontal. -/
private lemma snd_eq_zero {v : ℂ} (hv : (v / z).re = 0) : (M (v, 0)).2 = 0 := by
  rw [h.decomp v, hv, zero_smul, zero_add, map_smul, Prod.smul_snd, h.flat, smul_zero]

/-- The plane part of the differential is injective. -/
private lemma eq_zero {v : ℂ} (hv : (M (v, 0)).1 = 0) : v = 0 := by
  have h1 := h.re_eq_zero (v := v) (by rw [hv, inner_zero_right])
  exact congrArg Prod.fst
    ((injective_iff_map_eq_zero _).1 h.injective _ (Prod.ext hv (h.snd_eq_zero h1)))

/-- The image of the vertical direction is not horizontal. -/
private lemma snd_ne : (M (0, 1)).2 ≠ 0 := fun h0 => by
  set x := (M (0, 1)).1
  set y := (M (z * I, 0)).1
  have hx := eq_smul_of_inner_eq_zero h.norm_image h.vertical
  have hy := eq_smul_of_inner_eq_zero h.norm_image h.tangent
  have hk : (y / t).im ≠ 0 := fun hk => by
    rw [hk, zero_smul] at hy
    have := h.eq_zero hy
    simp [norm_ne_zero_iff.1 (h.norm_point.trans_ne one_ne_zero)] at this
  have h7 := (injective_iff_map_eq_zero _).1 h.injective
    ((y / t).im • ((0 : ℂ), (1 : ℝ)) - (x / t).im • (z * I, (0 : ℝ))) (by
      rw [map_sub, map_smul, map_smul]
      refine Prod.ext ?_ (by simp [h0, h.flat])
      change (y / t).im • x - (x / t).im • y = 0
      refine sub_eq_zero.2 ?_
      calc (y / t).im • x = (y / t).im • (x / t).im • (t * I) := congrArg _ hx
        _ = (x / t).im • (y / t).im • (t * I) := smul_comm _ _ _
        _ = (x / t).im • y := congrArg _ hy.symm)
  exact hk (by simpa using congrArg Prod.snd h7)

/-- Between the differential and a linear model with the same plane part and a vertical factor of
the same sign every convex combination is injective. -/
private lemma injective_blend {L : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)} {k : ℝ} (hk : 0 < k * (M (0, 1)).2)
    (hL : ∀ v s, L (v, s) = ((M (v, 0)).1, (M (v, 0)).2 + k * s)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : Injective ⇑(τ • M + (1 - τ) • L) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨v, s⟩ hvs => ?_
  simp only [_root_.add_apply, _root_.smul_apply, hL] at hvs
  rw [show ((v, s) : ℂ × ℝ) = (v, (0 : ℝ)) + s • ((0 : ℂ), (1 : ℝ)) by simp, map_add,
    map_smul] at hvs
  have e1 : (M (v, 0)).1 + (τ * s) • (M (0, 1)).1 = 0 := by
    have := congrArg Prod.fst hvs
    simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_smul, Prod.fst_zero] at this
    refine Eq.trans ?_ this
    module
  have e2 : (M (v, 0)).2 + s * (τ * (M (0, 1)).2 + (1 - τ) * k) = 0 := by
    have := congrArg Prod.snd hvs
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
    linarith
  have hre : (v / z).re = 0 := h.re_eq_zero (by
    have e3 := congrArg (fun x : ℂ => ⟪t, x⟫_ℝ) e1
    simp only [inner_add_right, inner_smul_right, h.vertical, mul_zero, add_zero,
      inner_zero_right] at e3
    exact e3)
  rw [h.snd_eq_zero hre, zero_add] at e2
  have hsk : τ * (M (0, 1)).2 + (1 - τ) * k ≠ 0 := fun h' => by
    have hk2 : 0 < k * k := mul_self_pos.2 fun h0 => by simp [h0] at hk
    have h5 : 0 < τ * (k * (M (0, 1)).2) + (1 - τ) * (k * k) := by
      rcases hτ.1.lt_or_eq with ht0 | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ht0 hk)
          (mul_nonneg (by linarith [hτ.2]) hk2.le)
      · simpa using hk2
    exact (h5.trans_eq (show _ = k * (τ * (M (0, 1)).2 + (1 - τ) * k) by ring)).ne'
      (by rw [h', mul_zero])
  have hs0 : s = 0 := (mul_eq_zero.1 e2).resolve_right hsk
  rw [hs0, mul_zero, zero_smul, add_zero] at e1
  rw [hs0, h.eq_zero e1]
  rfl

end IsRimJet

/-- The differential along the rim of a map respecting the circle and the cylinder. -/
private lemma isRimJet_fderiv {τ : ℂ × ℝ → ℂ × ℝ} {U₀ : Set (ℂ × ℝ)} (hU₀ : IsOpen U₀)
    (hC : sphere 0 1 ×ˢ {0} ⊆ U₀) (hτ : ContDiffOn ℝ ∞ τ U₀)
    (hd : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, Injective (fderiv ℝ τ p))
    (hrim : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, (τ p).2 = 0)
    (heq : ∀ p ∈ U₀, ‖(τ p).1‖ = 1 ↔ ‖p.1‖ = 1) {z : ℂ} (hz : z ∈ sphere 0 1) :
    IsRimJet (fderiv ℝ τ (z, 0)) z (τ (z, 0)).1 := by
  have hz1 := mem_sphere_zero_iff_norm.1 hz
  have hzV : ((z, (0 : ℝ)) : ℂ × ℝ) ∈ U₀ := hC ⟨hz, rfl⟩
  have hM : HasFDerivAt τ (fderiv ℝ τ (z, 0)) (z, 0) :=
    ((hτ.contDiffAt (hU₀.mem_nhds hzV)).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun s => ((z * circleMap 0 1 s, (0 : ℝ)) : ℂ × ℝ)) (z * I, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa [circleMap] using (hasDerivAt_circleMap (0 : ℂ) 1 0).const_mul z
  have hγs : ∀ s, ((z * circleMap 0 1 s, (0 : ℝ)) : ℂ × ℝ) ∈ sphere 0 1 ×ˢ {0} := fun s =>
    ⟨by simp [hz1], rfl⟩
  have h1 := hM.comp_hasDerivAt_of_eq 0 hγ (by simp [circleMap])
  have hδ : HasDerivAt (fun s : ℝ => ((z, s) : ℂ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const _ z).prodMk (hasDerivAt_id' _)
  have h2 := hM.comp_hasDerivAt 0 hδ
  refine ⟨hd _ ⟨hz, rfl⟩, hz1, (heq _ hzV).2 hz1, ?_, ?_, ?_⟩
  · have h3 : (fun s => (τ (z * circleMap 0 1 s, 0)).2) = fun _ => 0 :=
      funext fun s => hrim _ (hγs s)
    have h4 : HasDerivAt (fun s => (τ (z * circleMap 0 1 s, 0)).2) _ 0 := h1.snd
    rw [h3] at h4
    exact h4.unique (hasDerivAt_const _ _)
  · have h4 := HasDerivAt.norm_sq (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h1)
    have h3 : (fun s => ‖(τ (z * circleMap 0 1 s, 0)).1‖ ^ 2) = fun _ => (1 : ℝ) :=
      funext fun s => by
        rw [(heq _ (hC (hγs s))).2 (mem_sphere_zero_iff_norm.1 (hγs s).1), one_pow]
    simp only [comp_apply] at h4
    rw [h3] at h4
    simpa [circleMap] using h4.unique (hasDerivAt_const _ _)
  · have h4 := HasDerivAt.norm_sq (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) h2)
    have h3 : (fun s => ‖(τ (z, s)).1‖ ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually_mem
        (hU₀.mem_nhds hzV)] with s hs
      have hs' : ((z, s) : ℂ × ℝ) ∈ U₀ := hs
      rw [(heq _ hs').2 hz1, one_pow]
    simp only [comp_apply] at h4
    simpa using (h4.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const _ _)

/-- A linear model along the disc of a map respecting the circle and the cylinder, equal to it
on the plane near the circle and with no degenerate convex combination with it there. -/
private lemma exists_cylinder_model {τ : ℂ × ℝ → ℂ × ℝ} {U₀ U₁ : Set (ℂ × ℝ)} (hU₀ : IsOpen U₀)
    (hC : sphere 0 1 ×ˢ {0} ⊆ U₀) (hτ : ContDiffOn ℝ ∞ τ U₀)
    (hd : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, Injective (fderiv ℝ τ p))
    (hinj : InjOn τ (sphere 0 1 ×ˢ {0}))
    (hrim : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, (τ p).2 = 0)
    (hin : ∀ p ∈ U₀, ‖(τ p).1‖ < 1 ↔ ‖p.1‖ < 1) (heq : ∀ p ∈ U₀, ‖(τ p).1‖ = 1 ↔ ‖p.1‖ = 1)
    (hU₁ : IsOpen U₁) (hD : closedBall 0 1 ×ˢ {0} ⊆ U₁) :
    ∃ (L : ℂ × ℝ → ℂ × ℝ) (O G : Set ℂ), IsOpen O ∧ closedBall 0 1 ⊆ O ∧ IsOpen G ∧
      sphere 0 1 ⊆ G ∧ ContDiffOn ℝ ∞ L {p | p.1 ∈ O} ∧
      InjOn (fun w => L (w, 0)) (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ L (w, 0)) ∧ L (w, 0) ∈ U₁) ∧
      (∀ w : ℂ, ‖w‖ < 1 → ‖(L (w, 0)).1‖ < 1) ∧
      (∀ w ∈ G, (w, (0 : ℝ)) ∈ U₀ ∧ w ∈ O ∧ L (w, 0) = τ (w, 0)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        Injective ⇑(t • fderiv ℝ τ (z, 0) + (1 - t) • fderiv ℝ L (z, 0)) := by
  set V₀ : Set ℂ := {w | ((w, (0 : ℝ)) : ℂ × ℝ) ∈ U₀}
  have hV₀ : IsOpen V₀ := hU₀.preimage (continuous_id.prodMk continuous_const)
  have hcirc : ∀ {z : ℂ}, z ∈ sphere 0 1 → ((z, (0 : ℝ)) : ℂ × ℝ) ∈ sphere 0 1 ×ˢ {0} :=
    fun hz => ⟨hz, rfl⟩
  have hτ₁ : ContDiffOn ℝ ∞ (fun w => (τ (w, 0)).1) V₀ :=
    contDiff_fst.comp_contDiffOn (hτ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun w hw => hw)
  have hτ₂ : ContDiffOn ℝ ∞ (fun w => (τ (w, 0)).2) V₀ :=
    contDiff_snd.comp_contDiffOn (hτ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun w hw => hw)
  set M : ℂ × ℝ → (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) := fderiv ℝ τ
  have hM : ∀ w ∈ V₀, HasFDerivAt τ (M (w, 0)) (w, 0) := fun w hw =>
    ((hτ.contDiffAt (hU₀.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hT : ∀ w ∈ V₀, HasFDerivAt (fun w => τ (w, 0))
      ((M (w, 0)).comp ((ContinuousLinearMap.id ℝ ℂ).prod 0)) w := fun w hw =>
    (hM w hw).comp w ((hasFDerivAt_id w).prodMk (hasFDerivAt_const (0 : ℝ) w))
  have hDt₁ : ∀ w ∈ V₀, ∀ v, fderiv ℝ (fun w => (τ (w, 0)).1) w v = (M (w, 0) (v, 0)).1 :=
    fun w hw v => by
      rw [((hT w hw).fst).fderiv]
      rfl
  have hDt₂ : ∀ w ∈ V₀, ∀ v, fderiv ℝ (fun w => (τ (w, 0)).2) w v = (M (w, 0) (v, 0)).2 :=
    fun w hw v => by
      rw [((hT w hw).snd).fderiv]
      rfl
  have hjet : ∀ z ∈ sphere (0 : ℂ) 1, IsRimJet (M (z, 0)) z (τ (z, 0)).1 := fun z hz =>
    isRimJet_fderiv hU₀ hC hτ hd hrim heq hz
  have hd₁ : ∀ z ∈ sphere (0 : ℂ) 1, Injective (fderiv ℝ (fun w => (τ (w, 0)).1) z) :=
    fun z hz => (injective_iff_map_eq_zero _).2 fun v hv =>
      (hjet z hz).eq_zero (by rwa [hDt₁ z (hC (hcirc hz))] at hv)
  have hMcont : ContinuousOn (fun w => M (w, 0)) V₀ :=
    (hτ.continuousOn_fderiv_of_isOpen hU₀ (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn fun w hw => hw
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ z ∈ sphere (0 : ℂ) 1, 0 < k * (M (z, 0) (0, 1)).2 := by
    set c : ℂ → ℝ := fun z => (M (z, 0) (0, 1)).2
    have hc : ContinuousOn c (sphere 0 1) := continuous_snd.comp_continuousOn
      ((hMcont.mono fun z hz => hC (hcirc hz)).clm_apply continuousOn_const)
    have hpre : IsPreconnected (sphere (0 : ℂ) 1) := by
      convert isPreconnected_setOf_norm_mem (isPreconnected_singleton (x := (1 : ℝ)))
        (fun r hr => hr ▸ zero_le_one) using 1
      ext w
      simp
    refine ⟨c 1, fun z hz => ?_⟩
    by_contra hle
    obtain ⟨w, hw, hw0⟩ := hpre.intermediate_value (f := fun z => c 1 * c z) hz
      (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp) (continuousOn_const.mul hc)
      ⟨not_lt.1 hle, mul_self_nonneg _⟩
    exact mul_ne_zero (hjet 1 (by simp)).snd_ne (hjet w hw).snd_ne hw0
  have hk0 : k ≠ 0 := fun h => by simpa [h] using hk 1 (by simp)
  -- the plane, the height and the linear model
  obtain ⟨P, O, hO, hDO, hP, hPinj, hPlt, hPd, hPτ⟩ := exists_plane_filling hV₀
    (fun z hz => hC (hcirc hz)) hτ₁ hd₁
    (fun x hx y hy hxy => congrArg Prod.fst (hinj (hcirc hx) (hcirc hy)
      (Prod.ext hxy (by rw [hrim _ (hcirc hx), hrim _ (hcirc hy)]))))
    (fun z hz => (hjet z hz).norm_image) (fun z hz hz1 => (hin _ hz).2 hz1)
  set E : Set ℂ := interior {w | w ∈ V₀ ∧ w ∈ O ∧ P w = (τ (w, 0)).1}
  have hE : IsOpen E := isOpen_interior
  have hcE : sphere 0 1 ⊆ E := fun z hz => mem_interior_iff_mem_nhds.2 (by
    filter_upwards [hV₀.mem_nhds (hC (hcirc hz)),
      hO.mem_nhds (hDO (sphere_subset_closedBall hz)), hPτ z hz] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩)
  obtain ⟨η, hη, hηU⟩ : ∃ η > (0 : ℝ), ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t : ℝ, |t| < η →
      ((z, t) : ℂ × ℝ) ∈ U₁ := by
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
      ((isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun t z => ((z, t) : ℂ × ℝ) ∈ U₁) fun z hz =>
        ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℝ), z)).eventually_mem
          (hU₁.mem_nhds (hD ⟨hz, rfl⟩)))
    exact ⟨η, hη, fun z hz t ht => h (by simpa [Real.dist_eq] using ht) z hz⟩
  obtain ⟨b₂, hb₂, hb₂1, -, hb₂s⟩ := exists_contDiff_bump (isCompact_sphere (0 : ℂ) 1)
    ((hτ₂.continuousOn.abs.mono (interior_subset.trans fun w hw => hw.1)).isOpen_inter_preimage
      hE (isOpen_Iio (a := η)))
    fun z hz => ⟨hcE hz, by simpa [hrim _ (hcirc hz)] using hη⟩
  set χ₂ : ℂ → ℝ := Real.smoothTransition ∘ b₂
  have hχ₂s : tsupport χ₂ ⊆ E ∩ (fun w => |(τ (w, 0)).2|) ⁻¹' Iio η :=
    (tsupport_comp_subset Real.smoothTransition.zero b₂).trans hb₂s
  set ν : ℂ → ℝ := fun w => χ₂ w * (τ (w, 0)).2
  have hν : ContDiff ℝ ∞ ν := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ tsupport χ₂
    · exact (Real.smoothTransition.contDiff.comp hb₂).contDiffAt.mul
        (hτ₂.contDiffAt (hV₀.mem_nhds (interior_subset (hχ₂s hw).1).1))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ₂).isOpen_compl.mem_nhds hw] with q hq
      simp [ν, image_eq_zero_of_notMem_tsupport hq]
  have hνη : ∀ w, |ν w| < η := fun w => by
    by_cases hw : w ∈ tsupport χ₂
    · rw [abs_mul, abs_of_nonneg (a := χ₂ w) (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
        (hχ₂s hw).2
    · simp [ν, image_eq_zero_of_notMem_tsupport hw, hη]
  let L : ℂ × ℝ → ℂ × ℝ := fun p => (P p.1, ν p.1 + k * p.2)
  set G : Set ℂ := interior {w | w ∈ E ∧ χ₂ w = 1}
  have hG : IsOpen G := isOpen_interior
  have hcG : sphere 0 1 ⊆ G := fun z hz => mem_interior_iff_mem_nhds.2 (by
    filter_upwards [hE.mem_nhds (hcE hz), hb₂1.filter_mono (nhds_le_nhdsSet hz)] with w h1 h2
    exact ⟨h1, by simp [χ₂, h2]⟩)
  have hGmem : ∀ w ∈ G, w ∈ V₀ ∧ w ∈ O ∧ L (w, 0) = τ (w, 0) := fun w hw => by
    obtain ⟨hwE, hwχ⟩ := interior_subset hw
    obtain ⟨h1, h2, h3⟩ := interior_subset hwE
    exact ⟨h1, h2, Prod.ext h3 (by simp [L, ν, hwχ])⟩
  have hLd : ∀ w ∈ O, HasFDerivAt L (((fderiv ℝ P w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
      ((fderiv ℝ ν w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
          k • ContinuousLinearMap.snd ℝ ℂ ℝ)) (w, 0) := fun w hw => by
    have hP' : HasFDerivAt (fun p : ℂ × ℝ => P p.1)
        ((fderiv ℝ P w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w, 0) :=
      ((hP.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp
        (w, (0 : ℝ)) hasFDerivAt_fst
    have hν' : HasFDerivAt (fun p : ℂ × ℝ => ν p.1)
        ((fderiv ℝ ν w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w, 0) :=
      HasFDerivAt.comp (g := ν) (f := Prod.fst) (w, (0 : ℝ))
        ((hν.differentiable (by simp)) w).hasFDerivAt hasFDerivAt_fst
    exact hP'.prodMk (hν'.add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((w, 0) : ℂ × ℝ))).const_mul k))
  have hLinj : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ L (w, 0)) := fun w hw => by
    rw [(hLd w (hDO hw)).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have h1 : q.1 = 0 := (injective_iff_map_eq_zero _).1 (hPd w hw) _ (congrArg Prod.fst hq)
    have h2 := congrArg Prod.snd hq
    simp [h1, hk0] at h2
    exact Prod.ext h1 h2
  have hLs : ContDiffOn ℝ ∞ L {p | p.1 ∈ O} :=
    (hP.comp contDiff_fst.contDiffOn fun p hp => hp).prodMk
      ((hν.comp contDiff_fst).add (contDiff_const.mul contDiff_snd)).contDiffOn
  refine ⟨L, O, G, hO, hDO, hG, hcG, hLs, fun x hx y hy hxy => hPinj hx hy (congrArg Prod.fst hxy),
    fun w hw => ⟨hLinj w hw, hηU _ (mem_closedBall_zero_iff.2 ?_) _ (by simpa [L] using hνη w)⟩,
    hPlt, hGmem, fun z hz t ht => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact (hPlt w h).le
    · rw [hPτ w (mem_sphere_zero_iff_norm.2 h) |>.self_of_nhds]
      exact (hjet w (mem_sphere_zero_iff_norm.2 h)).norm_image.le
  · obtain ⟨hzV, hzO, -⟩ := hGmem z (hcG hz)
    have hev : ∀ᶠ w in 𝓝 z, P w = (τ (w, 0)).1 ∧ ν w = (τ (w, 0)).2 := by
      filter_upwards [hG.mem_nhds (hcG hz)] with w hw
      obtain ⟨-, -, h⟩ := hGmem w hw
      exact ⟨congrArg Prod.fst h, by simpa [L] using congrArg Prod.snd h⟩
    have hL' : ∀ v s, fderiv ℝ L (z, 0) (v, s) =
        ((M (z, 0) (v, 0)).1, (M (z, 0) (v, 0)).2 + k * s) := fun v s => by
      rw [(hLd z hzO).fderiv]
      refine Prod.ext ?_ ?_
      · change fderiv ℝ P z v = _
        rw [EventuallyEq.fderiv_eq (hev.mono fun w hw => hw.1), hDt₁ z hzV]
      · change fderiv ℝ ν z v + k * s = _
        rw [EventuallyEq.fderiv_eq (hev.mono fun w hw => hw.2), hDt₂ z hzV]
    exact (hjet z hz).injective_blend (hk z hz) hL' ht

/-- Injectivity of all convex combinations of two continuous families of linear maps is an open
condition. -/
private lemma eventually_injective_blend {A B : ℂ → (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)} {z : ℂ}
    (hA : ContinuousAt A z) (hB : ContinuousAt B z)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Injective ⇑(t • A z + (1 - t) • B z)) :
    ∀ᶠ w in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, Injective ⇑(t • A w + (1 - t) • B w) :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
    have hc : ContinuousAt (fun q : ℂ × ℝ => q.2 • A q.1 + (1 - q.2) • B q.1) (z, t) :=
      (continuousAt_snd.smul (hA.comp continuousAt_fst)).add
        ((continuousAt_const.sub continuousAt_snd).smul (hB.comp continuousAt_fst))
    exact hc.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds (h t ht))

/-- Interpolating between a map and such a model along the circle fills the disc. -/
private lemma exists_blend_filling {τ L : ℂ × ℝ → ℂ × ℝ} {U₀ U₁ : Set (ℂ × ℝ)} {O G : Set ℂ}
    (hU₀ : IsOpen U₀) (hC : sphere 0 1 ×ˢ {0} ⊆ U₀) (hτ : ContDiffOn ℝ ∞ τ U₀)
    (hin : ∀ p ∈ U₀, ‖(τ p).1‖ < 1 ↔ ‖p.1‖ < 1) (heq : ∀ p ∈ U₀, ‖(τ p).1‖ = 1 ↔ ‖p.1‖ = 1)
    (hU₁ : IsOpen U₁) (hO : IsOpen O) (hDO : closedBall 0 1 ⊆ O) (hG : IsOpen G)
    (hcG : sphere 0 1 ⊆ G) (hLs : ContDiffOn ℝ ∞ L {p | p.1 ∈ O})
    (hLinjOn : InjOn (fun w => L (w, 0)) (closedBall 0 1))
    (hLD : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ L (w, 0)) ∧ L (w, 0) ∈ U₁)
    (hLlt : ∀ w : ℂ, ‖w‖ < 1 → ‖(L (w, 0)).1‖ < 1)
    (hGmem : ∀ w ∈ G, (w, (0 : ℝ)) ∈ U₀ ∧ w ∈ O ∧ L (w, 0) = τ (w, 0))
    (hblend : ∀ z ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Injective ⇑(t • fderiv ℝ τ (z, 0) + (1 - t) • fderiv ℝ L (z, 0))) :
    ∃ (B : ℂ × ℝ → ℂ × ℝ) (W A : Set (ℂ × ℝ)), IsOpen W ∧ IsOpen A ∧
      closedBall 0 1 ×ˢ {0} ⊆ W ∧ sphere 0 1 ×ˢ {0} ⊆ A ∧ ContDiffOn ℝ ∞ B W ∧
      InjOn B (closedBall 0 1 ×ˢ {0}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, Injective (fderiv ℝ B p)) ∧
      (∀ p ∈ W, B p ∈ U₁ ∧ (‖(B p).1‖ < 1 ↔ ‖p.1‖ < 1) ∧ (‖(B p).1‖ = 1 ↔ ‖p.1‖ = 1)) ∧
      ∀ p ∈ A ∩ W, p ∈ U₀ ∧ B p = τ p := by
  classical
  set V₀ : Set ℂ := {w | ((w, (0 : ℝ)) : ℂ × ℝ) ∈ U₀}
  have hV₀ : IsOpen V₀ := hU₀.preimage (continuous_id.prodMk continuous_const)
  have hτc : ContinuousOn (fun w => fderiv ℝ τ (w, 0)) V₀ :=
    (hτ.continuousOn_fderiv_of_isOpen hU₀ (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn fun w hw => hw
  have hLcont : ContinuousOn (fun w => fderiv ℝ L (w, 0)) O :=
    (hLs.continuousOn_fderiv_of_isOpen (hO.preimage continuous_fst) (by simp)).comp
      (continuous_id.prodMk continuous_const).continuousOn fun w hw => hw
  -- between the map and the model the differential stays injective near the circle
  set S : Set ℂ := interior {w | w ∈ G ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    Injective ⇑(t • fderiv ℝ τ (w, 0) + (1 - t) • fderiv ℝ L (w, 0))}
  have hcS : sphere 0 1 ⊆ S := fun z hz => by
    obtain ⟨hzV, hzO, -⟩ := hGmem z (hcG hz)
    exact mem_interior_iff_mem_nhds.2 ((Filter.eventually_mem_set.2 (hG.mem_nhds (hcG hz))).and
      (eventually_injective_blend (A := fun w => fderiv ℝ τ (w, 0))
        (B := fun w => fderiv ℝ L (w, 0)) (hτc.continuousAt (hV₀.mem_nhds hzV))
        (hLcont.continuousAt (hO.mem_nhds hzO)) (hblend z hz)))
  obtain ⟨b, hb, hb1, -, hbs⟩ := exists_contDiff_bump (isCompact_sphere (0 : ℂ) 1)
    (isOpen_interior : IsOpen S) hcS
  set χ : ℂ → ℝ := Real.smoothTransition ∘ b
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hb
  have hχs : tsupport χ ⊆ S := (tsupport_comp_subset Real.smoothTransition.zero b).trans hbs
  have hχG : ∀ w ∈ tsupport χ, w ∈ G := fun w hw => (interior_subset (hχs hw)).1
  let B : ℂ × ℝ → ℂ × ℝ := fun p => χ p.1 • τ p + (1 - χ p.1) • L p
  set W₀ : Set (ℂ × ℝ) := {p | p.1 ∈ O} ∩ ({p | p.1 ∈ (tsupport χ)ᶜ} ∪ U₀)
  have hW₀ : IsOpen W₀ := (hO.preimage continuous_fst).inter
    (((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).union hU₀)
  have hoff : ∀ p : ℂ × ℝ, p.1 ∉ tsupport χ → B p = L p := fun p hp => by
    simp [B, image_eq_zero_of_notMem_tsupport hp]
  have hBs : ContDiffOn ℝ ∞ B W₀ := by
    rintro p ⟨hpO, hp⟩
    refine ContDiffAt.contDiffWithinAt ?_
    have hLp := hLs.contDiffAt ((hO.preimage continuous_fst).mem_nhds hpO)
    by_cases hps : p.1 ∈ tsupport χ
    · exact ((hχ.comp contDiff_fst).contDiffAt.smul (hτ.contDiffAt (hU₀.mem_nhds
        (hp.resolve_left fun h => h hps)))).add
          ((contDiff_const.sub (hχ.comp contDiff_fst)).contDiffAt.smul hLp)
    · exact hLp.congr_of_eventuallyEq (eventually_of_mem
        (((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds hps) hoff)
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, ((w, (0 : ℝ)) : ℂ × ℝ) ∈ W₀ := fun w hw =>
    ⟨hDO hw, (em (w ∈ tsupport χ)).elim (fun h => Or.inr (hGmem w (hχG w h)).1) Or.inl⟩
  have hflat : ∀ w ∈ closedBall (0 : ℂ) 1, B (w, 0) = L (w, 0) := fun w hw => by
    by_cases h : w ∈ tsupport χ
    · change χ w • τ (w, 0) + (1 - χ w) • L (w, 0) = _
      rw [← (hGmem w (hχG w h)).2.2, ← add_smul, add_sub_cancel, one_smul]
    · exact hoff _ h
  have hBd : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ B (w, 0)) := fun w hw => by
    by_cases h : w ∈ tsupport χ
    · obtain ⟨hwV, hwO, hwL⟩ := hGmem w (hχG w h)
      have hc : HasFDerivAt (fun p : ℂ × ℝ => χ p.1)
          ((fderiv ℝ χ w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w, 0) :=
        HasFDerivAt.comp (g := χ) (f := Prod.fst) (w, (0 : ℝ))
          ((hχ.differentiable (by simp)) w).hasFDerivAt hasFDerivAt_fst
      have hLw : HasFDerivAt L (fderiv ℝ L (w, 0)) (w, 0) :=
        ((hLs.contDiffAt ((hO.preimage continuous_fst).mem_nhds hwO)).differentiableAt
          (by simp)).hasFDerivAt
      have h5 : HasFDerivAt B _ (w, 0) :=
        (hc.smul (((hτ.contDiffAt (hU₀.mem_nhds hwV)).differentiableAt
          (by simp)).hasFDerivAt)).add ((hc.const_sub 1).smul hLw)
      rw [h5.fderiv]
      have h6 := (interior_subset (hχs h)).2 (χ w)
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      convert h6 using 1
      funext q
      simp [hwL]
      abel
    · rw [EventuallyEq.fderiv_eq (f := L) (eventually_of_mem
        (((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).mem_nhds h) hoff)]
      exact (hLD w hw).1
  set A : Set (ℂ × ℝ) := U₀ ∩ {p | p.1 ∈ interior {w | χ w = 1}}
  have hA : IsOpen A := hU₀.inter (isOpen_interior.preimage continuous_fst)
  have hAτ : ∀ p ∈ A, B p = τ p := fun p hp => by
    change χ p.1 • τ p + (1 - χ p.1) • L p = _
    rw [(interior_subset hp.2 : p.1 ∈ {w | χ w = 1}).out, one_smul, sub_self, zero_smul, add_zero]
  have hcA : sphere 0 1 ×ˢ {0} ⊆ A := fun p hp => ⟨hC hp, mem_interior_iff_mem_nhds.2
    ((hb1.filter_mono (nhds_le_nhdsSet hp.1)).mono fun y hy => by simp [χ, hy])⟩
  set W : Set (ℂ × ℝ) := interior {p | p ∈ W₀ ∧ B p ∈ U₁ ∧ (‖(B p).1‖ < 1 ↔ ‖p.1‖ < 1) ∧
    (‖(B p).1‖ = 1 ↔ ‖p.1‖ = 1)}
  have hDW : closedBall 0 1 ×ˢ {0} ⊆ W := by
    rintro ⟨w, s⟩ ⟨hw, rfl : s = 0⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have hcB : ContinuousAt B (w, 0) := hBs.continuousOn.continuousAt (hW₀.mem_nhds (hmem w hw))
    have hB₁ : B (w, 0) ∈ U₁ := hflat w hw ▸ (hLD w hw).2
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · have h1 : ∀ᶠ p in 𝓝 (w, (0 : ℝ)), ‖(B p).1‖ < 1 :=
        hcB.fst.norm.eventually_lt_const
          (by change ‖(B (w, 0)).1‖ < 1; rw [hflat w hw]; exact hLlt w h)
      have h2 : ∀ᶠ p in 𝓝 (w, (0 : ℝ)), ‖p.1‖ < 1 :=
        (continuous_fst.norm.tendsto _).eventually_lt_const h
      filter_upwards [hW₀.mem_nhds (hmem w hw), hcB.eventually_mem (hU₁.mem_nhds hB₁), h1, h2]
        with p hp hp1 hp2 hp3
      exact ⟨hp, hp1, iff_of_true hp2 hp3, iff_of_false hp2.ne hp3.ne⟩
    · filter_upwards [hW₀.mem_nhds (hmem w hw), hcB.eventually_mem (hU₁.mem_nhds hB₁),
        hA.mem_nhds (hcA ⟨mem_sphere_zero_iff_norm.2 h, rfl⟩)] with p hp hp1 hp2
      exact ⟨hp, hp1, (hAτ p hp2).symm ▸ hin p hp2.1, (hAτ p hp2).symm ▸ heq p hp2.1⟩
  refine ⟨B, W, A, isOpen_interior, hA, hDW, hcA, hBs.mono fun p hp => (interior_subset hp).1,
    ?_, ?_, fun p hp => (interior_subset hp).2, fun p hp => ⟨hp.1.1, hAτ p hp.1⟩⟩
  · rintro ⟨x, s⟩ ⟨hx, rfl : s = 0⟩ ⟨y, t⟩ ⟨hy, rfl : t = 0⟩ hxy
    rw [hflat x hx, hflat y hy] at hxy
    exact congrArg (fun w => ((w, (0 : ℝ)) : ℂ × ℝ)) (hLinjOn hx hy hxy)
  · rintro ⟨w, s⟩ ⟨hw, rfl : s = 0⟩
    exact hBd w hw


/-- A smooth map of a neighbourhood of the horizontal unit circle, immersive along it, which
carries the circle to itself and respects the vertical cylinder extends, unchanged near the
circle, to a map immersive along the disc which embeds the disc in a given neighbourhood of it and
respects the cylinder. -/
theorem exists_cylinder_filling {τ : ℂ × ℝ → ℂ × ℝ} {U₀ U₁ : Set (ℂ × ℝ)} (hU₀ : IsOpen U₀)
    (hC : sphere 0 1 ×ˢ {0} ⊆ U₀) (hτ : ContDiffOn ℝ ∞ τ U₀)
    (hd : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, Injective (fderiv ℝ τ p))
    (hinj : InjOn τ (sphere 0 1 ×ˢ {0}))
    (hrim : ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, (τ p).2 = 0)
    (hin : ∀ p ∈ U₀, ‖(τ p).1‖ < 1 ↔ ‖p.1‖ < 1) (heq : ∀ p ∈ U₀, ‖(τ p).1‖ = 1 ↔ ‖p.1‖ = 1)
    (hU₁ : IsOpen U₁) (hD : closedBall 0 1 ×ˢ {0} ⊆ U₁) :
    ∃ (B : ℂ × ℝ → ℂ × ℝ) (W A : Set (ℂ × ℝ)), IsOpen W ∧ IsOpen A ∧
      closedBall 0 1 ×ˢ {0} ⊆ W ∧ sphere 0 1 ×ˢ {0} ⊆ A ∧ ContDiffOn ℝ ∞ B W ∧
      InjOn B (closedBall 0 1 ×ˢ {0}) ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)}, Injective (fderiv ℝ B p)) ∧
      (∀ p ∈ W, B p ∈ U₁ ∧ (‖(B p).1‖ < 1 ↔ ‖p.1‖ < 1) ∧ (‖(B p).1‖ = 1 ↔ ‖p.1‖ = 1)) ∧
      ∀ p ∈ A ∩ W, p ∈ U₀ ∧ B p = τ p := by
  obtain ⟨L, O, G, hO, hDO, hG, hcG, hLs, hLinjOn, hLD, hLlt, hGmem, hblend⟩ :=
    exists_cylinder_model hU₀ hC hτ hd hinj hrim hin heq hU₁ hD
  exact exists_blend_filling hU₀ hC hτ hin heq hU₁ hO hDO hG hcG hLs hLinjOn hLD hLlt hGmem hblend

end Canon.Chartwise
