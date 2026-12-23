import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SelfPair
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The product of circle and sphere as a sum of the three-sphere with itself

Pushing space less the origin radially onto a shell a little wider than a fundamental domain of
the dilation makes the three-sphere less the origin and the pole cover `S¹ × S²`, identifying the
punctured discs about these two points by reversal of the radius.

## Main result

* `Canon.exists_isSelfSumBy_circleTimesSphere`
-/

noncomputable section

open Set Function Metric Topology Filter Module Real
open scoped Manifold ContDiff

namespace Canon

open CircleSurgery SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The logarithmic height to which the radius `r` is pushed: affine inside the unit ball, affine
in the inverse radius outside the ball of radius thirty-two, monotone in between. -/
private def neckHeight (r : ℝ) : ℝ :=
  (1 - smoothTransition ((r - 1) / 31)) * ((2 * r - 1) / 32) +
    smoothTransition ((r - 1) / 31) * (2 * π + (1 - 64 / r) / 32)

private theorem neckHeight_of_le {r : ℝ} (hr : r ≤ 1) : neckHeight r = (2 * r - 1) / 32 := by
  rw [neckHeight, smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem neckHeight_of_ge {r : ℝ} (hr : 32 ≤ r) :
    neckHeight r = 2 * π + (1 - 64 / r) / 32 := by
  rw [neckHeight, smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem contDiffAt_neckHeight {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ ∞ neckHeight r := by
  have hs : ContDiffAt ℝ ∞ (fun r : ℝ => smoothTransition ((r - 1) / 31)) r :=
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).contDiffAt
  exact ((contDiffAt_const.sub hs).mul
      (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).div_const _)).add
    (hs.mul (contDiffAt_const.add
      ((contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr.ne')).div_const _)))

private theorem exists_hasDerivAt_neckHeight {r : ℝ} (hr : 0 < r) :
    ∃ d, 0 < d ∧ HasDerivAt neckHeight d r := by
  have hA : HasDerivAt (fun r : ℝ => (2 * r - 1) / 32) (2 / 32) r := by
    simpa using (((hasDerivAt_id r).const_mul 2).sub_const 1).div_const 32
  have hB : HasDerivAt (fun r : ℝ => 2 * π + (1 - 64 / r) / 32) (2 / r ^ 2) r := by
    have := ((((hasDerivAt_const r (64 : ℝ)).div (hasDerivAt_id r) hr.ne').const_sub 1).div_const
      32).const_add (2 * π)
    refine this.congr_deriv ?_
    simp only [id_eq]
    ring
  rcases lt_or_ge r 1 with h1 | h1
  · exact ⟨2 / 32, by norm_num, hA.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h1) fun s hs => neckHeight_of_le (le_of_lt hs))⟩
  rcases lt_or_ge 32 r with h2 | h2
  · exact ⟨2 / r ^ 2, by positivity, hB.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds h2) fun s hs => neckHeight_of_ge (le_of_lt hs))⟩
  have hT : HasDerivAt (fun r : ℝ => smoothTransition ((r - 1) / 31))
      (deriv smoothTransition ((r - 1) / 31) * (1 / 31)) r :=
    (smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp r
      (by simpa using ((hasDerivAt_id r).sub_const 1).div_const 31)
  refine ⟨_, ?_, ((hT.const_sub 1).mul hA).add (hT.mul hB)⟩
  have hd := smoothTransition.monotone.deriv_nonneg (x := (r - 1) / 31)
  have h0 := smoothTransition.nonneg ((r - 1) / 31)
  have h3 := smoothTransition.le_one ((r - 1) / 31)
  have hq : 0 < 2 / r ^ 2 := by positivity
  have hr64 : 64 / r ≤ 64 := div_le_self (by norm_num) h1
  have hgap : 0 ≤ 2 * π + (1 - 64 / r) / 32 - (2 * r - 1) / 32 := by linarith [pi_gt_three]
  rcases h3.lt_or_eq with h | h
  · nlinarith [mul_nonneg (mul_nonneg hd (show (0 : ℝ) ≤ 1 / 31 by norm_num)) hgap,
      mul_nonneg h0 hq.le]
  · rw [h]
    nlinarith [mul_nonneg (mul_nonneg hd (show (0 : ℝ) ≤ 1 / 31 by norm_num)) hgap]

private theorem strictMonoOn_neckHeight : StrictMonoOn neckHeight (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun r hr => (contDiffAt_neckHeight hr).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ioi] at hr
  obtain ⟨d, hd, hdr⟩ := exists_hasDerivAt_neckHeight hr
  rwa [hdr.deriv]

private theorem neckHeight_mem {r : ℝ} (hr : 0 < r) :
    neckHeight r ∈ Ioo (-(1 / 32)) (2 * π + 1 / 32) := by
  constructor
  · rcases le_or_gt r 1 with h | h
    · rw [neckHeight_of_le h]; linarith
    · refine lt_trans ?_ (strictMonoOn_neckHeight (mem_Ioi.2 one_pos) hr h)
      rw [neckHeight_of_le le_rfl]; norm_num
  · rcases le_or_gt 32 r with h | h
    · rw [neckHeight_of_ge h]; linarith [show 0 < 64 / r by positivity]
    · refine (strictMonoOn_neckHeight hr (mem_Ioi.2 (by norm_num)) h).trans ?_
      rw [neckHeight_of_ge le_rfl]; norm_num

private theorem lt_one_of_neckHeight_lt {r : ℝ} (h : neckHeight r < 1 / 32) : r < 1 :=
  not_le.1 fun hle => absurd h (not_lt.2 (le_trans (by rw [neckHeight_of_le le_rfl]; norm_num)
    (strictMonoOn_neckHeight.monotoneOn (mem_Ioi.2 one_pos) (mem_Ioi.2 (one_pos.trans_le hle))
      hle)))

private theorem lt_of_lt_neckHeight {r : ℝ} (hr : 0 < r) (h : 2 * π - 1 / 32 < neckHeight r) :
    32 < r :=
  not_le.1 fun hle => absurd h (not_lt.2 ((strictMonoOn_neckHeight.monotoneOn hr
    (mem_Ioi.2 (by norm_num)) hle).trans (by rw [neckHeight_of_ge le_rfl]; norm_num)))

/-- Space less the origin pushed radially onto the shell. -/
private def neckPush : E → E := PuncturedSum.radial 2 fun r => exp (neckHeight r) / r

private theorem neckPush_apply (x : E) : neckPush x = (exp (neckHeight ‖x‖) / ‖x‖) • x := rfl

private theorem norm_neckPush {x : E} (hx : x ≠ 0) : ‖neckPush x‖ = exp (neckHeight ‖x‖) := by
  rw [neckPush_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

private theorem neckPush_ne_zero {x : E} (hx : x ≠ 0) : neckPush x ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_neckPush hx]; exact exp_pos _)

private theorem injOn_neckPush : InjOn neckPush {0}ᶜ := fun x hx y hy e => by
  have hn := congrArg norm e
  rw [norm_neckPush hx, norm_neckPush hy, exp_eq_exp] at hn
  have hxy : ‖x‖ = ‖y‖ :=
    strictMonoOn_neckHeight.injOn (norm_pos_iff.2 hx) (norm_pos_iff.2 hy) hn
  rw [neckPush_apply, neckPush_apply, hxy] at e
  exact smul_right_injective E (div_pos (exp_pos _) (norm_pos_iff.2 hy)).ne' e

private theorem neckPush_regular {x : E} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ neckPush x ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) neckPush x := by
  have key : ∀ y : E, y ≠ 0 →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ neckPush y ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) neckPush y := by
    intro y hy
    have hy' := norm_pos_iff.2 hy
    refine ⟨PuncturedSum.contMDiffAt_radial 2 hy
      ((contDiff_exp.contDiffAt.comp _ (contDiffAt_neckHeight hy')).div contDiffAt_id hy'.ne'), ?_⟩
    obtain ⟨d, hd, hdr⟩ := exists_hasDerivAt_neckHeight hy'
    have hg : HasDerivAt (fun r => exp (neckHeight r) / r)
        ((exp (neckHeight ‖y‖) * d * ‖y‖ - exp (neckHeight ‖y‖) * 1) / ‖y‖ ^ 2) ‖y‖ :=
      hdr.exp.div (hasDerivAt_id ‖y‖) hy'.ne'
    refine PuncturedSum.preservesOrientationAt_of_hasFDerivAt 2
      (PuncturedSum.hasFDerivAt_radial 2 hy hg) ?_
    rw [PuncturedSum.det_radial 2 (g := fun r => exp (neckHeight r) / r) hy (by positivity)]
    have e : exp (neckHeight ‖y‖) / ‖y‖ + (exp (neckHeight ‖y‖) * d * ‖y‖ -
        exp (neckHeight ‖y‖) * 1) / ‖y‖ ^ 2 * ‖y‖ = exp (neckHeight ‖y‖) * d := by
      field_simp
      ring
    simp only [e]
    positivity
  exact ⟨isLocalDiffeomorphAt_of_injOn isOpen_compl_singleton
    (fun y hy => (key y hy).1.contMDiffWithinAt) injOn_neckPush
    (fun y hy => (key y hy).2.bijective) hx, (key x hx).2⟩

/-- Two pushed points differ by one dilation exactly when they lie in the two punctured discs, at
radii corresponding by reversal. -/
private theorem exp_smul_neckPush_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    neckPush x = exp (2 * π) • neckPush y ↔
      ∃ u ∈ sphere (0 : E) 1, ∃ t ∈ Ioo (0 : ℝ) 1, y = t • u ∧ x = (32 / (1 - t)) • u := by
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  constructor
  · intro e
    have hn := congrArg norm e
    rw [norm_smul, norm_neckPush hx, norm_neckPush hy, Real.norm_of_nonneg (exp_pos _).le,
      ← exp_add, exp_eq_exp] at hn
    have hy1 : ‖y‖ < 1 := lt_one_of_neckHeight_lt (by linarith [(neckHeight_mem hx').2])
    have hx32 : 32 < ‖x‖ := lt_of_lt_neckHeight hx' (by linarith [(neckHeight_mem hy').1])
    have hn' := hn
    rw [neckHeight_of_le hy1.le, neckHeight_of_ge hx32.le] at hn'
    have hr : ‖x‖ = 32 / (1 - ‖y‖) := by
      rw [eq_div_iff (by linarith : (1 - ‖y‖) ≠ 0)]
      have h64 : 64 / ‖x‖ = 2 - 2 * ‖y‖ := by linarith
      rw [div_eq_iff hx'.ne'] at h64
      linarith
    refine ⟨‖y‖⁻¹ • y, by simp [norm_smul, hy'.ne'], ‖y‖, ⟨hy', hy1⟩,
      by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul], ?_⟩
    rw [neckPush_apply, neckPush_apply, hn, exp_add] at e
    have hdir : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := smul_right_injective E
      (mul_pos (exp_pos (2 * π)) (exp_pos (neckHeight ‖y‖))).ne' (by
        simpa [smul_smul, div_eq_mul_inv, mul_assoc] using e)
    rw [← hdir, smul_smul, ← hr, mul_inv_cancel₀ hx'.ne', one_smul]
  · rintro ⟨u, hu, t, ⟨ht0, ht1⟩, rfl, rfl⟩
    have h1 : 0 < 1 - t := sub_pos.2 ht1
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have hge : 32 ≤ 32 / (1 - t) := by rw [le_div_iff₀ h1]; linarith
    rw [neckPush_apply, neckPush_apply, norm_smul, norm_smul, hu1,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg ht0.le, mul_one, mul_one,
      neckHeight_of_le ht1.le, neckHeight_of_ge hge, smul_smul, smul_smul, smul_smul,
      div_mul_cancel₀ _ (by positivity : 32 / (1 - t) ≠ 0), mul_assoc,
      div_mul_cancel₀ _ ht0.ne', ← exp_add]
    congr 2
    field_simp
    ring

/-- The three-sphere less the origin and the pole pushed onto the product. -/
private def neckMap (A : E ≃ₗᵢ[ℝ] E) (q : SphereThree) : CircleTimesSphere :=
  quotientMapAll (A (neckPush (ofSphereThree q)))

/-- The product of circle and sphere is the sum of the three-sphere with itself along the discs
about the origin and about the pole. -/
theorem exists_isSelfSumBy_circleTimesSphere :
    ∃ ψ : ↥(puncturedAt (𝓡 3) (toSphereThree 0) ⊓ puncturedAt (𝓡 3) (inversionDisc 32 0)) →
        circleTimesSphereManifold.carrier,
      IsSelfSumBy (ManifoldOrientation.sphere 3) circleTimesSphereManifold.orientation
        toSphereThree (inversionDisc 32) ψ := by
  have : Nonempty SphereThree := ⟨northPole⟩
  obtain ⟨A, hA⟩ := exists_isometry_quotientMapAll
  have h32 : (32 : ℝ) ≠ 0 := by norm_num
  have hchart : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x := fun x =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn
      (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)
  set U := puncturedAt (𝓡 3) (toSphereThree 0) ⊓ puncturedAt (𝓡 3) (inversionDisc 32 0)
  have hpt : ∀ q : U, ∃ x : E, x ≠ 0 ∧ toSphereThree x = (q : SphereThree) := fun q => by
    have h2 : (q : SphereThree) ≠ northPole := fun e =>
      q.2.2 (e.trans (inversionDisc_zero 32).symm)
    refine ⟨ofSphereThree q, fun e => q.2.1 ?_, toSphereThree_ofSphereThree h2⟩
    rw [← toSphereThree_ofSphereThree h2, e]
    rfl
  have hmap : ∀ x, neckMap A (toSphereThree x) = quotientMapAll (A (neckPush x)) := fun x => by
    rw [neckMap, ofSphereThree_toSphereThree]
  have hinv : ∀ u ∈ sphere (0 : E) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      toSphereThree ((32 / (1 - t)) • u) = inversionDisc 32 ((1 - t) • u) := fun u hu t ht => by
    have h1 : 0 < 1 - t := sub_pos.2 ht.2
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    rw [inversionDisc_apply h32 (smul_ne_zero h1.ne' (norm_ne_zero_iff.1 (by simp [hu1]))),
      norm_smul, hu1, Real.norm_of_nonneg h1.le, smul_smul]
    congr 2
    field_simp
  have hreg : ∀ q : U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (neckMap A) q ∧
      PreservesOrientationAt (ManifoldOrientation.sphere 3) flatOrientation (neckMap A) q := by
    intro q
    obtain ⟨x, hx, hxq⟩ := hpt q
    rw [← hxq]
    obtain ⟨hl, ho⟩ := hA _ (neckPush_ne_zero hx)
    obtain ⟨hnl, hno⟩ := neckPush_regular hx
    have he : neckMap A ∘ toSphereThree = (quotientMapAll ∘ A) ∘ neckPush := funext hmap
    have hd := (hchart x).of_comp_right (h := neckMap A)
      (he.symm ▸ hnl.comp (g := quotientMapAll ∘ A) (hg := hl))
    exact ⟨hd, (preservesOrientationAt_toSphereThree x).of_comp_right
      (he.symm ▸ PreservesOrientationAt.comp (g := quotientMapAll ∘ A) (f := neckPush) ho hno
        (hl.mdifferentiableAt (by simp)) (hnl.mdifferentiableAt (by simp)))
      (hd.mdifferentiableAt (by simp)) ((hchart x).mdifferentiableAt (by simp))⟩
  refine ⟨fun q => neckMap A q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact .of_isOrientationPreserving isOpenEmbedding_toSphereThree hchart
      fun x => preservesOrientationAt_toSphereThree x
  · exact .of_isOrientationPreserving (isOpenEmbedding_inversionDisc h32)
      (isLocalDiffeomorph_inversionDisc h32) fun v =>
      preservesOrientationAt_inversionDisc (by norm_num) v
  · rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    rw [mem_closedBall_zero_iff] at hv hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact toSphereThree_ne_northPole v (e.symm.trans (inversionDisc_zero 32))
    have hwp := norm_pos_iff.2 hw0
    have h := congrArg norm (toSphereThree_injective ((inversionDisc_apply h32 hw0).symm.trans e))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 hwp.ne')] at h
    nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg ‖w‖),
      mul_le_mul_of_nonneg_right hw hwp.le]
  · exact fun q => (U.isLocalDiffeomorph_val q).comp (g := neckMap A) (hg := (hreg q).1)
  · exact fun q => (hreg q).2.comp ((ManifoldOrientation.sphere 3).isOrientationPreserving_restrict
      U q) ((hreg q).1.mdifferentiableAt (by simp))
      ((U.isLocalDiffeomorph_val q).mdifferentiableAt (n := ∞) (by simp))
  · intro z
    obtain ⟨s₀, hs₀⟩ := Circle.exp_surjective z.1
    set s := toIcoMod two_pi_pos 0 s₀
    have hs : s ∈ Ico 0 (2 * π) := by simpa using toIcoMod_mem_Ico two_pi_pos 0 s₀
    have hexp : Circle.exp s = z.1 := by
      rw [← hs₀, Circle.exp_eq_exp]
      exact ⟨-toIcoDiv two_pi_pos 0 s₀, by
        simp only [s, toIcoMod, zsmul_eq_mul]
        push_cast
        ring⟩
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 64 by norm_num)
      (fun r hr => (contDiffAt_neckHeight
        (lt_of_lt_of_le (by norm_num) hr.1)).continuousAt.continuousWithinAt)
      (show s ∈ Icc (neckHeight (1 / 2)) (neckHeight 64) by
        rw [neckHeight_of_le (by norm_num), neckHeight_of_ge (by norm_num)]
        norm_num
        exact ⟨hs.1, hs.2.le⟩)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    set x : E := r • A.symm (z.2 : E)
    have hxn : ‖x‖ = r := by
      rw [norm_smul, A.symm.norm_map, mem_sphere_zero_iff_norm.1 z.2.2, mul_one,
        Real.norm_of_nonneg hr0.le]
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hxn ▸ hr0)
    refine ⟨⟨toSphereThree x, fun e => hx0 (toSphereThree_injective (mem_singleton_iff.1 e)),
      fun e => toSphereThree_ne_northPole x ((mem_singleton_iff.1 e).trans
        (inversionDisc_zero 32))⟩, ?_⟩
    refine (hmap x).trans ?_
    have hpol : A (neckPush x) = CircleProdSphere.polar (s, z.2) := by
      rw [CircleProdSphere.polar, neckPush_apply, hxn, hrs, smul_smul,
        div_mul_cancel₀ _ hr0.ne', map_smul, A.apply_symm_apply]
    rw [hpol, quotientMapAll, CircleProdSphere.quotientMap_polar, hexp]
    rfl
  · intro p q
    obtain ⟨x, hx, hxp⟩ := hpt p
    obtain ⟨y, hy, hyq⟩ := hpt q
    have hval : ∀ {x y : E}, x ≠ 0 → y ≠ 0 → neckPush x = exp (2 * π) • neckPush y →
        ∃ u ∈ sphere (0 : E) 1, ∃ t ∈ Ioo (0 : ℝ) 1, toSphereThree y = toSphereThree (t • u) ∧
          toSphereThree x = inversionDisc 32 ((1 - t) • u) := fun hx hy e => by
      obtain ⟨u, hu, t, ht, h1, h2⟩ := (exp_smul_neckPush_iff hx hy).1 e
      exact ⟨u, hu, t, ht, congrArg toSphereThree h1, by rw [h2, hinv u hu t ht]⟩
    rw [← hxp, ← hyq, hmap, hmap]
    constructor
    · intro e
      have hgx := neckPush_ne_zero hx
      have hgy := neckPush_ne_zero hy
      obtain ⟨k, hk, hkx⟩ := CircleProdSphere.exists_int_smul
        ((map_ne_zero_iff _ A.injective).2 hgx) ((map_ne_zero_iff _ A.injective).2 hgy) e
      rw [A.norm_map, A.norm_map, norm_neckPush hx, norm_neckPush hy, log_exp, log_exp] at hk
      rw [← map_smul] at hkx
      have hkx' := A.injective hkx
      have hmx := neckHeight_mem (norm_pos_iff.2 hx)
      have hmy := neckHeight_mem (norm_pos_iff.2 hy)
      have hk1 : (k : ℝ) < 2 := by nlinarith [hmx.2, hmy.1, pi_gt_three]
      have hk2 : (-2 : ℝ) < k := by nlinarith [hmx.1, hmy.2, pi_gt_three]
      obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by
        norm_cast at hk1 hk2
        omega
      · refine .inr ?_
        push_cast at hkx'
        obtain ⟨u, hu, t, ht, h1, h2⟩ := hval hy hx (by
          rw [hkx', smul_smul, ← exp_add]
          simp)
        exact ⟨u, hu, t, ht, .inl ⟨hxp ▸ h1, hyq ▸ h2⟩⟩
      · refine .inl (Subtype.ext ?_)
        rw [← hxp, ← hyq, injOn_neckPush hx hy (by simpa using hkx')]
      · refine .inr ?_
        push_cast at hkx'
        obtain ⟨u, hu, t, ht, h1, h2⟩ := hval hx hy (by simpa using hkx')
        exact ⟨u, hu, t, ht, .inr ⟨hyq ▸ h1, hxp ▸ h2⟩⟩
    · have hper : ∀ v : E, v ≠ 0 →
          quotientMapAll (A (exp (2 * π) • v)) = quotientMapAll (A v) := fun v hv => by
        have h := dilationProj_dilate 1 ⟨A v, (map_ne_zero_iff _ A.injective).2 hv⟩
        rw [map_smul]
        simpa [dilationProj, dilate, quotientMapAll] using h
      have hglue : ∀ {x y : E}, x ≠ 0 → y ≠ 0 → ∀ u ∈ sphere (0 : E) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
          toSphereThree y = toSphereThree (t • u) →
          toSphereThree x = inversionDisc 32 ((1 - t) • u) →
          quotientMapAll (A (neckPush x)) = quotientMapAll (A (neckPush y)) := by
        intro x y hx hy u hu t ht h1 h2
        rw [(exp_smul_neckPush_iff hx hy).2 ⟨u, hu, t, ht, toSphereThree_injective h1,
          toSphereThree_injective (h2.trans (hinv u hu t ht).symm)⟩, hper _ (neckPush_ne_zero hy)]
      rintro (rfl | ⟨u, hu, t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · rw [toSphereThree_injective (hxp.trans hyq.symm)]
      · exact (hglue hy hx u hu t ht h1 h2).symm
      · exact hglue hx hy u hu t ht h1 h2

end Canon

end
