import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.BallStretch
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.SphereInversion
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The three-sphere as a summand

A three-manifold is its connected sum with the three-sphere along any disc of the one and a disc
about the pole of the other, by maps that are the inclusion off the disc and a scaled chart about
the origin.

## Main definitions and results

* `Canon.poleDisc c`: the disc about the pole outside the ball of radius `c`;
* `Canon.IsOrientedDisc.exists_sphereSummand`.
-/

noncomputable section

open Set Function Metric Module Filter Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

private theorem isLocalDiffeomorphAt_chart (y : E) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree y :=
  have : Nonempty SphereThree := ⟨northPole⟩
  isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
    toSphereThree_injective.injOn
    (fun z _ => (preservesOrientationAt_toSphereThree z).bijective) (mem_univ _)

/-- A local diffeomorphism of space that is a homothety of positive ratio near the origin preserves
orientation. -/
private theorem preservesOrientationAt_of_smul {f : E → E} {a : ℝ} (ha : 0 < a)
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (h0 : f =ᶠ[𝓝 0] fun v => a • v) (v : E) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) f v := by
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun w _ => (hf w).contMDiffAt.of_le (by simp))
    (fun w _ => bijective_differential (hf w) (by simp)) (x := 0) (mem_univ _) ?_ (mem_univ v)
  refine PreservesOrientationAt.congr ?_ h0
  show PreservesOrientation _ _ _
  have hd : HasFDerivAt (fun v : E => a • v) (a • ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_smul a
  rw [show differential (𝓡 3) (𝓡 3) (fun v : E => a • v) 0 = a • ContinuousLinearMap.id ℝ E
    from mfderiv_eq_fderiv.trans hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  simp [LinearMap.det_smul, ha]

/-- Space squeezed radially into the ball of radius two, the closed unit ball fixed. -/
private def squeezeTwo (v : E) : E := (2 : ℝ) • ballShrink ((2 : ℝ)⁻¹ • v)

private theorem squeezeTwo_of_norm_le {v : E} (hv : ‖v‖ ≤ 1) : squeezeTwo v = v := by
  rw [squeezeTwo, ballShrink_of_norm_le (by rw [norm_smul]; norm_num; linarith), smul_smul]
  norm_num

private theorem norm_squeezeTwo_lt (v : E) : ‖squeezeTwo v‖ < 2 := by
  rw [squeezeTwo, norm_smul]
  norm_num
  linarith [norm_ballShrink_lt (n := 3) ((2 : ℝ)⁻¹ • v)]

private theorem isLocalDiffeomorph_squeezeTwo :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ squeezeTwo := fun v =>
  (((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
      (Units.mk0 (2 : ℝ)⁻¹ (by norm_num))).toDiffeomorph.isLocalDiffeomorph v).comp
    (g := ballShrink) (hg := isLocalDiffeomorph_ballShrink _)).comp
    (g := fun w : E => (2 : ℝ) • w)
    (hg := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
      (Units.mk0 (2 : ℝ) two_ne_zero)).toDiffeomorph.isLocalDiffeomorph _)

/-- The disc about the pole whose unit ball is the outside of the ball of radius `c`; all of it
keeps outside the ball of half that radius. -/
def poleDisc (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  inversionDisc c ((2 : ℝ) • ballShrink ((2 : ℝ)⁻¹ • v))

variable {c : ℝ}

theorem poleDisc_of_norm_le (c : ℝ) {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 1) :
    poleDisc c v = inversionDisc c v :=
  congrArg (inversionDisc c) (squeezeTwo_of_norm_le hv)

theorem poleDisc_zero (c : ℝ) : poleDisc c 0 = northPole := by
  rw [poleDisc_of_norm_le c (by simp), inversionDisc_zero]

/-- The disc misses the closed ball of half the radius. -/
theorem poleDisc_ne_toSphereThree (hc : 0 < c) {y : EuclideanSpace ℝ (Fin 3)} (hy : ‖y‖ ≤ c / 2)
    (v : EuclideanSpace ℝ (Fin 3)) : poleDisc c v ≠ toSphereThree y := by
  intro e
  have h2 := norm_squeezeTwo_lt v
  have e' : inversionDisc c (squeezeTwo v) = toSphereThree y := e
  rcases eq_or_ne (squeezeTwo v) 0 with h | h
  · rw [h, inversionDisc_zero] at e'
    exact toSphereThree_ne_northPole y e'.symm
  · rw [inversionDisc_apply hc.ne' h] at e'
    rw [← toSphereThree_injective e', norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos] at hy
    nlinarith [mul_lt_mul_of_pos_left h2 (mul_pos hc (norm_pos_iff.2 h))]

/-- The disc about the pole is a disc for the opposite orientation. -/
theorem isOrientedDisc_poleDisc (hc : 0 < c) :
    IsOrientedDisc (-ManifoldOrientation.sphere 3) (poleDisc c) := by
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (inversionDisc c ∘ squeezeTwo) := fun v =>
    (isLocalDiffeomorph_squeezeTwo v).comp (g := inversionDisc c)
      (hg := isLocalDiffeomorph_inversionDisc hc.ne' _)
  refine .of_isOrientationPreserving (.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (fun v w e => ?_) hl.isOpenMap) hl fun v => ?_
  · exact smul_right_injective E (show (2 : ℝ)⁻¹ ≠ 0 by norm_num) (ballShrink_injective
      (smul_right_injective E (two_ne_zero (α := ℝ)) (inversionDisc_injective hc.ne' e)))
  · refine PreservesOrientationAt.comp (g := inversionDisc c) (f := squeezeTwo)
      (preservesOrientationAt_inversionDisc hc _) ?_
      ((isLocalDiffeomorph_inversionDisc hc.ne' _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_squeezeTwo v).mdifferentiableAt (by simp))
    exact preservesOrientationAt_of_smul one_pos isLocalDiffeomorph_squeezeTwo
      (eventually_of_mem (ball_mem_nhds (0 : E) one_pos) fun w hw =>
        (squeezeTwo_of_norm_le (mem_ball_zero_iff.1 hw).le).trans (one_smul ℝ w).symm) v

/-- The punctured ball pushed radially onto a shell, the outer part fixed. -/
private def shellPush (v : E) : E := ballShrink (((1 - ‖v‖)⁻¹ / ‖v‖) • v)

private theorem shellPush_smul {u : E} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    shellPush (t • u) = ballShrink ((1 - t)⁻¹ • u) := by
  rw [shellPush, norm_smul, hu, Real.norm_of_nonneg ht.le, mul_one, smul_smul,
    div_mul_cancel₀ _ ht.ne']

private theorem shellPush_of_ge {v : E} (hv : 3 / 4 ≤ ‖v‖) (hv1 : ‖v‖ < 1) : shellPush v = v := by
  conv_rhs => rw [← ballShrink_ballStretch hv1]
  rw [shellPush, ballStretch, stretchRadius_of_ge hv]

private theorem exists_smul_eq {v : E} (hv : v ≠ 0) : ∃ u : E, ‖u‖ = 1 ∧ ‖v‖ • u = v :=
  ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.2 hv],
    by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]⟩

private theorem shellPush_injOn : InjOn shellPush (ball (0 : E) 1 \ {0}) := by
  rintro v ⟨hv, hv0⟩ w ⟨hw, hw0⟩ e
  rw [mem_ball_zero_iff] at hv hw
  rw [mem_singleton_iff] at hv0 hw0
  have hv' := norm_pos_iff.2 hv0
  have hw' := norm_pos_iff.2 hw0
  have e' := ballShrink_injective e
  have hn := congrArg norm e'
  simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_inv, abs_of_pos hv', abs_of_pos hw',
    abs_of_pos (sub_pos.2 hv), abs_of_pos (sub_pos.2 hw), div_mul_cancel₀ _ hv'.ne',
    div_mul_cancel₀ _ hw'.ne', inv_inj] at hn
  obtain hn : ‖v‖ = ‖w‖ := by linarith
  rw [hn] at e'
  exact smul_right_injective E (div_pos (inv_pos.2 (sub_pos.2 hw)) hw').ne' e'

private theorem isLocalDiffeomorphAt_shellPush {v : E} (hv : v ∈ ball (0 : E) 1 \ {0}) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ shellPush v := by
  obtain ⟨hv1, hv0⟩ := hv
  rw [mem_ball_zero_iff] at hv1
  rw [mem_singleton_iff] at hv0
  set c : E → ℝ := fun w => (1 - ‖w‖)⁻¹ / ‖w‖ with hc
  set U : Set E := ball (0 : E) 1 \ {0}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hcs : ∀ w ∈ U, ContDiffAt ℝ ∞ c w := fun w hw =>
    ((contDiffAt_const.sub (contDiffAt_norm ℝ hw.2)).inv
      (sub_pos.2 (mem_ball_zero_iff.1 hw.1)).ne').div (contDiffAt_norm ℝ hw.2)
      (norm_ne_zero_iff.2 hw.2)
  have hinj : InjOn (fun w => c w • w) U := fun a ha b hb e =>
    shellPush_injOn ha hb (congrArg ballShrink e)
  refine (isLocalDiffeomorphAt_of_injOn hU
    (fun w hw => ((hcs w hw).smul contDiffAt_id).contMDiffAt.contMDiffWithinAt) hinj
    (fun w hw => ?_) ⟨mem_ball_zero_iff.2 hv1, hv0⟩).comp (g := ballShrink)
    (hg := isLocalDiffeomorph_ballShrink _)
  rw [mfderiv_eq_fderiv]
  have hw1 := mem_ball_zero_iff.1 hw.1
  have hw' := norm_pos_iff.2 hw.2
  have hF : HasFDerivAt (fun z => c z • z)
      (c w • ContinuousLinearMap.id ℝ E + (fderiv ℝ c w).smulRight w) w :=
    ((hcs w hw).differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id w)
  show Bijective (fderiv ℝ (fun z => c z • z) w)
  rw [hF.fderiv]
  set L := c w • ContinuousLinearMap.id ℝ E + (fderiv ℝ c w).smulRight w with hL
  obtain ⟨u, hu, hwu⟩ := exists_smul_eq hw.2
  have hline : HasDerivAt (fun t : ℝ => c (t • u) • t • u) (L u) ‖w‖ := by
    have := hF.comp_hasDerivAt_of_eq (x := ‖w‖) ((hasDerivAt_id ‖w‖).smul_const u) hwu.symm
    simpa [Function.comp_def] using this
  have hr : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (((1 - ‖w‖) ^ 2)⁻¹) ‖w‖ := by
    refine (((hasDerivAt_id ‖w‖).const_sub 1).inv (sub_pos.2 hw1).ne').congr_deriv ?_
    simp
  have hLu : L u = ((1 - ‖w‖) ^ 2)⁻¹ • u := hline.unique ((hr.smul_const u).congr_of_eventuallyEq
    (eventually_of_mem (lt_mem_nhds hw') fun t (ht : 0 < t) => by
      simp only [c, smul_smul, norm_smul, hu, Real.norm_of_nonneg ht.le, mul_one,
        div_mul_cancel₀ _ ht.ne']))
  have hcpos : 0 < c w := div_pos (inv_pos.2 (sub_pos.2 hw1)) hw'
  have hLinj : Injective L := (injective_iff_map_eq_zero L).2 fun z hz => by
    have e : c w • z + fderiv ℝ c w z • w = 0 := by simpa [hL] using hz
    have hzw : z = (-(fderiv ℝ c w z) * ‖w‖ / c w) • u := by
      have : c w • z = -(fderiv ℝ c w z) • w := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left e
      rw [div_eq_inv_mul, ← smul_smul, ← smul_smul, hwu, ← this, smul_smul,
        inv_mul_cancel₀ hcpos.ne', one_smul]
    rw [hzw, map_smul, hLu, smul_smul] at hz
    rcases smul_eq_zero.1 hz with h0 | h0
    · rw [hzw, (mul_eq_zero.1 h0).resolve_right (inv_ne_zero (pow_ne_zero 2 (sub_pos.2 hw1).ne')),
        zero_smul]
    · rw [h0, norm_zero] at hu
      exact absurd hu one_ne_zero.symm
  exact ⟨hLinj, LinearMap.injective_iff_surjective.1 hLinj⟩

private theorem isPreconnected_puncturedBall : IsPreconnected (ball (0 : E) 1 \ {0}) := by
  have e : ball (0 : E) 1 \ {0} =
      (fun p : ℝ × E => p.1 • p.2) '' (Ioo (0 : ℝ) 1 ×ˢ sphere (0 : E) 1) := by
    ext v
    constructor
    · rintro ⟨hv, hv0⟩
      obtain ⟨u, hu, hvu⟩ := exists_smul_eq hv0
      exact ⟨(‖v‖, u), ⟨⟨norm_pos_iff.2 hv0, mem_ball_zero_iff.1 hv⟩,
        mem_sphere_zero_iff_norm.2 hu⟩, hvu⟩
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      refine ⟨?_, smul_ne_zero ht.1.ne' (norm_ne_zero_iff.1 (by simp [hu]))⟩
      rw [mem_ball_zero_iff, norm_smul, hu, Real.norm_of_nonneg ht.1.le, mul_one]
      exact ht.2
  rw [e]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)).image _
    (continuous_fst.smul continuous_snd).continuousOn

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {o : ManifoldOrientation (𝓡 3) P}

/-- A manifold is its connected sum with the three-sphere along any disc of it and a disc about
the pole, by maps that are the inclusion off the closed unit ball and a homothety into the disc
about the origin. -/
theorem IsOrientedDisc.exists_sphereSummand [T2Space P] {i : EuclideanSpace ℝ (Fin 3) → P}
    (hi : IsOrientedDisc o i) (hc : 0 < c) :
    ∃ (θ₁ : puncturedAt (𝓡 3) (i 0) → P) (θ₂ : puncturedAt (𝓡 3) (poleDisc c 0) → P),
      IsOrientedConnectedSumBy o (ManifoldOrientation.sphere 3) o i (poleDisc c) θ₁ θ₂ ∧
      (∀ a : puncturedAt (𝓡 3) (i 0), (a : P) ∉ i '' closedBall 0 1 → θ₁ a = a) ∧
      ∀ (y : EuclideanSpace ℝ (Fin 3)) (h : toSphereThree y ∈ puncturedAt (𝓡 3) (poleDisc c 0)),
        ‖y‖ ≤ c / 2 → θ₂ ⟨toSphereThree y, h⟩ = i (c⁻¹ • y) := by
  classical
  have : Nonempty P := ⟨i 0⟩
  set inv := invFun i
  have hii := hi.isOpenEmbedding.injective
  have hinv : ∀ v, inv (i v) = v := fun v => leftInverse_invFun hii v
  let F : P → P := fun x => if x ∈ i '' ball 0 1 then i (shellPush (inv x)) else x
  let G : SphereThree → P := fun q => i (ballShrink (c⁻¹ • ofSphereThree q))
  have hFi : ∀ v, ‖v‖ < 1 → F (i v) = i (shellPush v) := fun v hv => by
    rw [show F (i v) = _ from if_pos (mem_image_of_mem i (mem_ball_zero_iff.2 hv)), hinv]
  have hFo : ∀ x, x ∉ i '' closedBall 0 (3 / 4) → F x = x := fun x hx => by
    by_cases h : x ∈ i '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := h
      rw [mem_ball_zero_iff] at hv
      rw [hFi v hv, shellPush_of_ge (not_lt.1 fun hlt => hx
        ⟨v, mem_closedBall_zero_iff.2 hlt.le, rfl⟩) hv]
    · exact if_neg h
  have hclosed : IsClosed (i '' closedBall 0 (3 / 4)) :=
    ((isCompact_closedBall _ _).image hi.isOpenEmbedding.continuous).isClosed
  have hF : ∀ x, x ≠ i 0 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ F x ∧ PreservesOrientationAt o o F x := by
    intro x hx
    by_cases h : x ∈ i '' closedBall 0 (3 / 4)
    · obtain ⟨v, hv, rfl⟩ := h
      have hv0 : v ≠ 0 := fun e => hx (by rw [e])
      have hvU : v ∈ ball (0 : E) 1 \ {0} :=
        ⟨closedBall_subset_ball (by norm_num) hv, hv0⟩
      have hl := (isLocalDiffeomorphAt_shellPush hvU).comp (g := i)
        (hg := hi.isLocalDiffeomorph _)
      have he : F ∘ i =ᶠ[𝓝 v] i ∘ shellPush := eventually_of_mem
        (isOpen_ball.mem_nhds hvU.1) fun w hw => hFi w (mem_ball_zero_iff.1 hw)
      refine ⟨(hi.isLocalDiffeomorph v).contMDiffAt_comp_iff_o.1
        (hl.contMDiffAt.congr_of_eventuallyEq he), ?_⟩
      refine PreservesOrientationAt.of_comp_right (g := F) (hi.preservesOrientationAt v)
        (PreservesOrientationAt.congr ?_ he)
        (((hi.isLocalDiffeomorph v).contMDiffAt_comp_iff_o.1
          (hl.contMDiffAt.congr_of_eventuallyEq he)).mdifferentiableAt (by simp))
        ((hi.isLocalDiffeomorph v).mdifferentiableAt (by simp))
      set w₀ : E := EuclideanSpace.single 0 (4 / 5 : ℝ)
      have hw₀ : ‖w₀‖ = 4 / 5 := by simp [w₀]
      have hid : i ∘ shellPush =ᶠ[𝓝 w₀] i := eventually_of_mem
        ((isOpen_Ioo.preimage continuous_norm).mem_nhds
          (show ‖w₀‖ ∈ Ioo (3 / 4 : ℝ) 1 by rw [hw₀]; norm_num))
        fun w hw => congrArg i (shellPush_of_ge hw.1.le hw.2)
      exact (PreservesOrientationAt.congr (hi.preservesOrientationAt w₀)
        hid).of_isPreconnected isPreconnected_puncturedBall
        (fun w hw => ((isLocalDiffeomorphAt_shellPush hw).comp (g := i)
          (hg := hi.isLocalDiffeomorph _)).contMDiffAt.of_le (by simp))
        (fun w hw => bijective_differential ((isLocalDiffeomorphAt_shellPush hw).comp (g := i)
          (hg := hi.isLocalDiffeomorph _)) (by simp))
        ⟨by rw [mem_ball_zero_iff, hw₀]; norm_num,
          fun e : w₀ = 0 => by rw [e, norm_zero] at hw₀; norm_num at hw₀⟩ hvU
    · have he : F =ᶠ[𝓝 x] id := eventually_of_mem (hclosed.isOpen_compl.mem_nhds h) hFo
      exact ⟨contMDiffAt_id.congr_of_eventuallyEq he,
        PreservesOrientationAt.congr (preservesOrientationAt_id x) he⟩
  have hGt : ∀ y, G (toSphereThree y) = i (ballShrink (c⁻¹ • y)) := fun y => by
    simp only [G, ofSphereThree_toSphereThree]
  have hshr : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun y : E => ballShrink (c⁻¹ • y) := fun y =>
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E)
      (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))).toDiffeomorph.isLocalDiffeomorph y).comp
      (g := ballShrink) (hg := isLocalDiffeomorph_ballShrink _)
  have hG : ∀ q ≠ northPole, ContMDiffAt (𝓡 3) (𝓡 3) ∞ G q ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) o G q := by
    intro q hq
    obtain ⟨y, rfl⟩ : ∃ y, toSphereThree y = q := ⟨_, toSphereThree_ofSphereThree hq⟩
    have he : G ∘ toSphereThree = i ∘ fun y : E => ballShrink (c⁻¹ • y) := funext hGt
    have hl := isLocalDiffeomorphAt_chart y
    have hlc := (hshr y).comp (g := i) (hg := hi.isLocalDiffeomorph _)
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ G (toSphereThree y) :=
      hl.contMDiffAt_comp_iff_o.1 (he ▸ hlc.contMDiffAt)
    refine ⟨hs, PreservesOrientationAt.of_comp_right (g := G)
      (preservesOrientationAt_toSphereThree y) ?_ (hs.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))⟩
    rw [he]
    refine (hi.preservesOrientationAt _).comp
      (preservesOrientationAt_of_smul (inv_pos.2 hc) hshr (eventually_of_mem
        (ball_mem_nhds (0 : E) (show 0 < c / 2 by positivity)) fun w hw => ?_) y)
      ((hi.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      ((hshr y).mdifferentiableAt (by simp))
    rw [mem_ball_zero_iff] at hw
    refine ballShrink_of_norm_le ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, inv_mul_le_iff₀ hc]
    linarith
  have hne : ∀ q : puncturedAt (𝓡 3) (poleDisc c 0), (q : SphereThree) ≠ northPole :=
    fun q e => q.2 (e.trans (poleDisc_zero c).symm)
  have hout : ∀ x, x ∉ i '' ball 0 1 → F x = x := fun x hx => if_neg hx
  have hin : ∀ x ∈ i '' ball 0 1, x ≠ i 0 → ∃ v ∈ ball (0 : E) 1 \ {0},
      x = i v ∧ F x = i (shellPush v) := by
    rintro _ ⟨v, hv, rfl⟩ hv0
    exact ⟨v, ⟨hv, fun e => hv0 (congrArg i (mem_singleton_iff.1 e))⟩, rfl,
      hFi v (mem_ball_zero_iff.1 hv)⟩
  refine ⟨fun a => F a, fun q => G q, .of_contMDiff hi (isOrientedDisc_poleDisc hc)
    (fun a => (hF a a.2).1.comp a contMDiff_subtype_val.contMDiffAt)
    (fun q => (hG q (hne q)).1.comp q contMDiff_subtype_val.contMDiffAt)
    (fun a b e => Subtype.ext ?_) (fun p q e => Subtype.ext ?_)
    (fun a => (hF a a.2).2.comp (o.isOrientationPreserving_restrict _ a)
      ((hF a a.2).1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) a))
    (fun q => (hG q (hne q)).2.comp
      ((ManifoldOrientation.sphere 3).isOrientationPreserving_restrict _ q)
      ((hG q (hne q)).1.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) q))
    (eq_univ_of_forall fun x => ?_) fun a q => ⟨fun e => ?_, ?_⟩, fun a ha => hout a
      fun ⟨v, hv, e⟩ => ha ⟨v, ball_subset_closedBall hv, e⟩, fun y _ hy => ?_⟩
  · -- the first map is injective
    by_cases ha : (a : P) ∈ i '' ball 0 1 <;> by_cases hb : (b : P) ∈ i '' ball 0 1
    · obtain ⟨v, hv, hav, hFa⟩ := hin _ ha a.2
      obtain ⟨w, hw, hbw, hFb⟩ := hin _ hb b.2
      rw [hFa, hFb] at e
      rw [hav, hbw, shellPush_injOn hv hw (hii e)]
    · obtain ⟨v, hv, hav, hFa⟩ := hin _ ha a.2
      rw [hFa, hout _ hb] at e
      exact absurd ⟨_, mem_ball_zero_iff.2 (norm_ballShrink_lt _), e⟩ hb
    · obtain ⟨w, hw, hbw, hFb⟩ := hin _ hb b.2
      rw [hFb, hout _ ha] at e
      exact absurd ⟨_, mem_ball_zero_iff.2 (norm_ballShrink_lt _), e.symm⟩ ha
    · rwa [hout _ ha, hout _ hb] at e
  · have h := smul_right_injective E (inv_ne_zero hc.ne') (ballShrink_injective (hii e))
    rw [← toSphereThree_ofSphereThree (hne p), ← toSphereThree_ofSphereThree (hne q), h]
  · by_cases hx : x ∈ i '' ball 0 1
    · obtain ⟨v, hv, rfl⟩ := hx
      refine .inr ⟨⟨toSphereThree (c • ballStretch v), fun e =>
        toSphereThree_ne_northPole _ ((mem_singleton_iff.1 e).trans (poleDisc_zero c))⟩, ?_⟩
      show G (toSphereThree _) = i v
      rw [hGt, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
        ballShrink_ballStretch (mem_ball_zero_iff.1 hv)]
    · exact .inl ⟨⟨x, fun e => hx ⟨0, mem_ball_self one_pos, (mem_singleton_iff.1 e).symm⟩⟩,
        hout x hx⟩
  · by_cases ha : (a : P) ∈ i '' ball 0 1
    · obtain ⟨v, hv, hav, hFa⟩ := hin _ ha a.2
      rw [hFa] at e
      have hv1 := mem_ball_zero_iff.1 hv.1
      obtain ⟨u, hu, hvu⟩ := exists_smul_eq hv.2
      have h1 : (0 : ℝ) < 1 - ‖v‖ := sub_pos.2 hv1
      refine ⟨u, mem_sphere_zero_iff_norm.2 hu, ‖v‖, ⟨norm_pos_iff.2 hv.2, hv1⟩,
        by rw [hvu]; exact hav, ?_⟩
      rw [← hvu, shellPush_smul hu (norm_pos_iff.2 hv.2)] at e
      have h := ballShrink_injective (hii e)
      have hy : ofSphereThree q = (c * (1 - ‖v‖)⁻¹) • u := by
        rw [← smul_smul, h, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      refine ((toSphereThree_ofSphereThree (hne q)).symm.trans ?_).trans
        (poleDisc_of_norm_le c
          (by rw [norm_smul, hu, Real.norm_of_nonneg h1.le]; linarith [norm_nonneg v])).symm
      rw [inversionDisc_apply hc.ne' (smul_ne_zero h1.ne' (norm_ne_zero_iff.1 (by simp [hu]))),
        norm_smul, hu, Real.norm_of_nonneg h1.le, hy, smul_smul]
      congr 2
      field_simp
    · rw [hout _ ha] at e
      exact absurd ⟨_, mem_ball_zero_iff.2 (norm_ballShrink_lt _), e.symm⟩ ha
  · rintro ⟨u, hu, t, ⟨ht0, ht1⟩, hp, hq⟩
    rw [mem_sphere_zero_iff_norm] at hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by simp [hu])
    have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht1
    show F _ = G _
    rw [hp, hq, hFi _ (by rw [norm_smul, hu, Real.norm_of_nonneg ht0.le, mul_one]; exact ht1),
      shellPush_smul hu ht0,
      poleDisc_of_norm_le c (by rw [norm_smul, hu, Real.norm_of_nonneg h1.le]; linarith),
      inversionDisc_apply hc.ne' (smul_ne_zero h1.ne' hu0), hGt, smul_smul, smul_smul,
      norm_smul, hu, Real.norm_of_nonneg h1.le]
    congr 3
    field_simp
  · show G (toSphereThree y) = _
    rw [hGt, ballShrink_of_norm_le]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, inv_mul_le_iff₀ hc]
    linarith

end Canon

end
