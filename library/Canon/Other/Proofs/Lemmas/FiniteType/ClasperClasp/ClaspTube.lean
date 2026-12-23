import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.TamingMap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FibreSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# A tube about one oval around the disc of the other

In every neighbourhood of the left oval and of the disc of the right oval there is a tube about
the left oval which carries the unit circle of one disc onto the right oval, so that the two ovals
are a knot and a meridian of it. The tube comes from the sphere, where a conformal motion along
the first circle shrinks the second one into a meridian disc.

## Main results

* `Canon.ClaspModel.exists_claspTube`
-/

noncomputable section

open Complex Set Topology Function Module
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon.ClaspModel

open UnknotTube (V contDiff_coord)
open ClasperCharts (flipLinear flipLinear_apply)

/-! ### The motion of the sphere -/

/-- The conformal motion of the sphere along the real axis of the first factor. -/
def boost (c : ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨(q.1.re + c) / (1 + c * q.1.re), √(1 - c ^ 2) * q.1.im / (1 + c * q.1.re)⟩,
    (√(1 - c ^ 2) / (1 + c * q.1.re)) • q.2)

/-- The denominator of the motion is positive on the sphere. -/
lemma boost_den_pos {c : ℝ} (hc : |c| < 1) {q : ℂ × ℂ} (hq : q ∈ unitPairs) :
    0 < 1 + c * q.1.re := by
  have h : q.1.re ^ 2 ≤ 1 := by
    have hq' : normSq q.1 + normSq q.2 = 1 := hq
    rw [normSq_apply q.1] at hq'
    nlinarith [normSq_nonneg q.2, mul_self_nonneg q.1.im]
  have hc2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc
  nlinarith [sq_nonneg (c + q.1.re)]

/-- The motion keeps the sphere and is undone by the opposite motion. -/
lemma boost_props {c : ℝ} (hc : |c| < 1) {q : ℂ × ℂ} (hq : q ∈ unitPairs) :
    boost c q ∈ unitPairs ∧ boost (-c) (boost c q) = q := by
  have hd := (boost_den_pos hc hq).ne'
  have hc2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc
  have hs : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hd' : 1 + -c * ((q.1.re + c) / (1 + c * q.1.re)) = √(1 - c ^ 2) ^ 2 / (1 + c * q.1.re) := by
    rw [hs]; field_simp; ring
  have hs0 : √(1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨a, b⟩, ⟨x, y⟩⟩ := q
    simp only [unitPairs, mem_ofPred_eq, normSq_mk, boost, Complex.real_smul, map_mul,
      normSq_ofReal] at hq hd ⊢
    generalize hD : 1 + c * a = D at hd ⊢
    field_simp
    linear_combination (b ^ 2 + x ^ 2 + y ^ 2) * hs + (1 - c ^ 2) * hq +
      (1 + c * a + D) * hD
  · obtain ⟨⟨a, b⟩, ⟨x, y⟩⟩ := q
    simp only [boost, neg_sq, hd'] at *
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · rw [hs, div_add' _ _ _ hd, div_div_div_cancel_right₀ hd,
        div_eq_iff (by linarith : (1 : ℝ) - c ^ 2 ≠ 0)]
      ring
    · field_simp
    · rw [smul_smul]
      convert one_smul ℝ _
      field_simp

/-- The motion is smooth on the sphere. -/
lemma contDiffAt_boost {c : ℝ} (hc : |c| < 1) {q : ℂ × ℂ} (hq : q ∈ unitPairs) :
    ContDiffAt ℝ ∞ (boost c) q := by
  have hre : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1.re) q :=
    reCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  have him : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1.im) q :=
    imCLM.contDiff.contDiffAt.comp q contDiffAt_fst
  have hd : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => 1 + c * p.1.re) q :=
    contDiffAt_const.add (contDiffAt_const.mul hre)
  have h0 := (boost_den_pos hc hq).ne'
  refine ContDiffAt.prodMk ?_ ((contDiffAt_const.div hd h0).smul contDiffAt_snd)
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp q
    (((hre.add contDiffAt_const).div hd h0).prodMk ((contDiffAt_const.mul him).div hd h0))

/-- The motion in space, defined off the point that goes to infinity. -/
def spaceBoost (c : ℝ) (x : V) : V := ofPair (boost c (toPair x))

/-- The points of space that the motion keeps in space. -/
def boostSource (c : ℝ) : Set V := {x | boost c (toPair x) ≠ pole}

section spaceBoost

variable {c : ℝ} (hc : |c| < 1)

include hc

/-- The motion in space and the opposite one are mutually inverse. -/
lemma spaceBoost_props {x : V} (hx : x ∈ boostSource c) :
    spaceBoost c x ∈ boostSource (-c) ∧ spaceBoost (-c) (spaceBoost c x) = x := by
  obtain ⟨h1, h2⟩ := boost_props hc (toPair_mem x)
  simp only [spaceBoost, boostSource, mem_ofPred_eq, toPair_ofPair h1 hx, h2, ofPair_toPair]
  exact ⟨toPair_ne_pole x, trivial⟩

/-- The motion in space is defined on an open set and smooth there. -/
lemma isOpen_boostSource :
    IsOpen (boostSource c) ∧ ∀ x ∈ boostSource c, ContDiffAt ℝ ∞ (spaceBoost c) x := by
  have hs : ∀ x, ContDiffAt ℝ ∞ (fun y => boost c (toPair y)) x := fun x =>
    (contDiffAt_boost hc (toPair_mem x)).comp x contDiff_toPair.contDiffAt
  exact ⟨isOpen_ne.preimage (continuous_iff_continuousAt.2 fun x => (hs x).continuousAt),
    fun x hx =>
      (contDiffAt_ofPair (den_ne_zero (boost_props hc (toPair_mem x)).1 hx)).comp x (hs x)⟩

/-- The motion in space is a local diffeomorphism. -/
lemma isLocalDiffeomorphAt_spaceBoost {x : V} (hx : x ∈ boostSource c) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (spaceBoost c) x :=
  have hc' : |(-c)| < 1 := by rwa [abs_neg]
  ⟨{  toFun := spaceBoost c
      invFun := spaceBoost (-c)
      source := boostSource c
      target := boostSource (-c)
      map_source' := fun _ h => (spaceBoost_props hc h).1
      map_target' := fun _ h => by simpa using (spaceBoost_props hc' h).1
      left_inv' := fun _ h => (spaceBoost_props hc h).2
      right_inv' := fun _ h => by simpa using (spaceBoost_props hc' h).2
      open_source := (isOpen_boostSource hc).1
      open_target := (isOpen_boostSource hc').1
      contMDiffOn_toFun := fun y h =>
        ((isOpen_boostSource hc).2 y h).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := fun y h =>
        ((isOpen_boostSource hc').2 y h).contMDiffAt.contMDiffWithinAt }, hx, fun _ _ => rfl⟩

end spaceBoost

/-! ### The disc of the right oval -/

/-- The squeeze of a line is odd and increasing, so it keeps the order of absolute values. -/
lemma abs_clamp_le {b B s t : ℝ} (hb : 0 ≤ b) (hB : b < B) (h : |s| ≤ t) :
    |clamp b B s| ≤ clamp b B t := by
  have hm : Monotone (clamp b B) := (strictMono_of_deriv_pos fun r => by
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_clamp hb hB r
    rwa [hd'.deriv]).monotone
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact abs_le.2 ⟨by rw [← clamp_neg]; exact hm h1, hm h2⟩

/-- The left oval lies in its plane, between its ends and within height one. -/
lemma leftOval_bounds {x : V} (hx : x ∈ leftOval) :
    x 2 = 0 ∧ x 0 ∈ Icc (-23 / 2 : ℝ) (3 / 2) ∧ |x 1| ≤ 1 := by
  obtain ⟨h2, h⟩ := mem_leftOval.1 hx
  have hf := Clasper.ovalFactor_pos (x 0 + 10)
  have h0 := div_nonneg (sq_nonneg (x 1)) hf.le
  obtain ⟨ha, hb⟩ := abs_le_of_sq_le_sq' (show (x 0 + 5) ^ 2 ≤ (13 / 2) ^ 2 by linarith)
    (by norm_num)
  refine ⟨h2, ⟨by linarith, by linarith⟩, abs_le_one_iff_mul_self_le_one.2 ?_⟩
  have e : x 1 * x 1 = Clasper.ovalFactor (x 0 + 10) * (169 / 4 - (x 0 + 10 - 5) ^ 2) := by
    rw [show 169 / 4 - (x 0 + 10 - 5) ^ 2 = x 1 ^ 2 / Clasper.ovalFactor (x 0 + 10) by linarith,
      mul_div_cancel₀ _ hf.ne']
    ring
  rw [e]
  rcases le_total (x 0 + 10) 6 with h6 | h6
  · rw [Clasper.ovalFactor_mul h6]; exact Clasper.profile_le_one _
  · rw [← Clasper.ovalFactor_symm, show (x 0 + 10 - 5) ^ 2 = (10 - (x 0 + 10) - 5) ^ 2 by ring,
      Clasper.ovalFactor_mul (by linarith)]
    exact Clasper.profile_le_one _

/-- The placement carries the disc of the vertical circle into the box about the disc of the
right oval. -/
lemma place_disc_bounds {v : V} (h1 : v 1 = 0) (h : (v 0 - 1) ^ 2 + v 2 ^ 2 ≤ 2) :
    place v 1 = 0 ∧ place v 0 ∈ Icc (-3 / 2 : ℝ) (23 / 2) ∧ |place v 2| ≤ 1 := by
  have hnn : 0 ≤ 2 - (-v 0 + 1) ^ 2 := by nlinarith [sq_nonneg (v 2)]
  let u : V := !₂[-v 0, √(2 - (-v 0 + 1) ^ 2), 0]
  have hu : place u ∈ leftOval := by
    rw [← place_image_circleA]
    refine mem_image_of_mem _ (mem_circleA.2 ⟨?_, rfl⟩)
    show (-v 0 + 1) ^ 2 + √(2 - (-v 0 + 1) ^ 2) ^ 2 = 2
    rw [Real.sq_sqrt hnn]; ring
  obtain ⟨-, hb0, hb1⟩ := leftOval_bounds hu
  have e := place_flipLinear v
  have e0 : place u 0 = -place v 0 := by
    have := congrArg (fun p : V => p 0) e
    simpa [place, u, flipLinear_apply] using this
  refine ⟨?_, ⟨by linarith [hb0.2], by linarith [hb0.1]⟩, le_trans ?_ (abs_le.1 hb1).2⟩
  · simp [place, h1, (clamp_props (b := 1) (B := 2) (by norm_num) (by norm_num) 0).1 (by simp)]
  · simp only [place, u, PiLp.toLp_apply]
    refine abs_clamp_le (by norm_num) (by norm_num) ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul,
      abs_of_pos (stretch_props.2 _)]
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (by linarith)) (stretch_props.2 _).le

/-! ### The tube -/

/-- The length of the motion: it carries the circle of radius `2/5` about the first circle onto
the second circle. -/
def boostLength : ℝ := √(1 - (2 / 5) ^ 2)

/-- The motion is short of the whole axis, and its factor is `2/5`. -/
lemma boostLength_props :
    |boostLength| < 1 ∧ √(1 - boostLength ^ 2) = 2 / 5 ∧ 0 ≤ boostLength := by
  have h : boostLength ^ 2 = 1 - (2 / 5) ^ 2 := Real.sq_sqrt (by norm_num)
  refine ⟨(sq_lt_one_iff_abs_lt_one _).1 (by rw [h]; norm_num), ?_, Real.sqrt_nonneg _⟩
  rw [h, sub_sub_cancel, Real.sqrt_sq (by norm_num)]

/-- The solid torus about the horizontal circle, moved along it. -/
def movedTube (q : Circle × ℂ) : V := spaceBoost boostLength (circleTube (coreHalfTurn q))

/-- The part of the solid torus on which the moved tube is defined. -/
def movedSource : Set (Circle × ℂ) :=
  coreHalfTurn ⁻¹' (thinRim ∩ circleTube ⁻¹' boostSource boostLength)

/-- The opposite point of the circle. -/
lemma coe_coreHalfTurn_fst (q : Circle × ℂ) : ((coreHalfTurn q).1 : ℂ) = -(q.1 : ℂ) := by
  simp [coreHalfTurn_apply, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The moved tube on the sphere. -/
lemma toPair_movedTube {q : Circle × ℂ} (hq : q ∈ movedSource) :
    toPair (movedTube q) = boost boostLength (rim (coreHalfTurn q)) := by
  obtain ⟨h1, h2⟩ := hq
  have e := toPair_circleTube h1
  show toPair (ofPair (boost boostLength (toPair (circleTube (coreHalfTurn q))))) = _
  rw [toPair_ofPair (boost_props boostLength_props.1 (toPair_mem _)).1 h2, e]

/-- The moved tube is defined on an open set and is a local diffeomorphism there. -/
lemma movedTube_props : IsOpen movedSource ∧ InjOn movedTube movedSource ∧
    ∀ q ∈ movedSource, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ movedTube q := by
  refine ⟨?_, fun p hp q hq e => ?_, fun q hq => ?_⟩
  · exact (ContinuousOn.isOpen_inter_preimage
      (fun q hq => (contMDiffAt_circleTube hq).continuousAt.continuousWithinAt)
      isOpen_thinRim.1 (isOpen_boostSource boostLength_props.1).1).preimage coreHalfTurn.continuous
  · have h := congrArg (spaceBoost (-boostLength)) e
    simp only [movedTube, (spaceBoost_props boostLength_props.1 hp.2).2,
      (spaceBoost_props boostLength_props.1 hq.2).2] at h
    have h' := congrArg circleCoord h
    rw [(circleCoord_circleTube hp.1).2, (circleCoord_circleTube hq.1).2] at h'
    exact coreHalfTurn.injective h'
  · exact ((coreHalfTurn.isLocalDiffeomorph q).comp _ _
      (isLocalDiffeomorphAt_circleTube hq.1)).comp _ _
      (isLocalDiffeomorphAt_spaceBoost boostLength_props.1 hq.2)

/-- Along the core the moved tube runs round the horizontal circle. -/
lemma movedTube_core :
    (∀ z : Circle, (z, (0 : ℂ)) ∈ movedSource) ∧
      range (fun z : Circle => movedTube (z, 0)) = circleA := by
  obtain ⟨hc, -, -⟩ := boostLength_props
  have hmem : ∀ z : Circle, (z, (0 : ℂ)) ∈ movedSource := fun z => by
    have hq : coreHalfTurn (z, (0 : ℂ)) ∈ thinRim := by simp [thinRim, coreHalfTurn_apply]
    refine ⟨hq, fun e => ?_⟩
    rw [toPair_circleTube hq] at e
    have := congrArg Prod.snd e
    have h2 := two_mul_halfRoot_sq
    simp [boost, rim, coreHalfTurn_apply, pole] at this
    rw [show halfRoot = 0 from Complex.ofReal_eq_zero.1 this.symm] at h2
    norm_num at h2
  refine ⟨hmem, Subset.antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩
    show (toPair (movedTube (z, 0))).2 = 0
    rw [toPair_movedTube (hmem z)]
    simp [boost, rim, coreHalfTurn_apply]
  · have hc' : |(-boostLength)| < 1 := by rwa [abs_neg]
    have hs : x ∈ boostSource (-boostLength) := fun e => by
      have := congrArg Prod.snd e
      have h2 := two_mul_halfRoot_sq
      simp [boost, show (toPair x).2 = 0 from hx, pole] at this
      rw [show halfRoot = 0 from Complex.ofReal_eq_zero.1 this.symm] at h2
      norm_num at h2
    have hmem' := (spaceBoost_props hc' hs).1
    have hA : (toPair (spaceBoost (-boostLength) x)).2 = 0 := by
      show (toPair (ofPair _)).2 = 0
      rw [toPair_ofPair (boost_props hc' (toPair_mem x)).1 hs]
      simp [boost, show (toPair x).2 = 0 from hx]
    have hn : spaceBoost (-boostLength) x ∈ nearA := by simp [nearA, hA]
    obtain ⟨-, -, hx'⟩ := circleTube_circleCoord hn
    set w := circleCoord (spaceBoost (-boostLength) x) with hw
    have hw2 : w.2 = 0 := hA
    refine ⟨(coreHalfTurn.symm w).1, ?_⟩
    have e : coreHalfTurn ((coreHalfTurn.symm w).1, (0 : ℂ)) = w := by
      rw [show ((coreHalfTurn.symm w).1, (0 : ℂ)) = coreHalfTurn.symm w from
        Prod.ext rfl hw2.symm, Diffeomorph.apply_symm_apply]
    show spaceBoost boostLength (circleTube (coreHalfTurn ((coreHalfTurn.symm w).1, 0))) = x
    rw [e, hx']
    simpa using (spaceBoost_props hc' hs).2

/-- The slice at angle one carries the circle of radius `2/5` onto the vertical circle and its
disc into the disc of that circle. -/
lemma movedTube_slice {w : ℂ} (hw : ‖w‖ ≤ 2 / 5) :
    ((1 : Circle), w) ∈ movedSource ∧ movedTube (1, w) 1 = 0 ∧
      (movedTube (1, w) 0 - 1) ^ 2 + movedTube (1, w) 2 ^ 2 ≤ 2 ∧
      (‖w‖ = 2 / 5 → toPair (movedTube (1, w)) = (0, (5 / 2 : ℝ) • w)) := by
  obtain ⟨hc, hs, hc0⟩ := boostLength_props
  have hlen : boostLength = √(1 - (2 / 5) ^ 2) := rfl
  have hr : boostLength ≤ √(1 - ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
  have hq : coreHalfTurn ((1 : Circle), w) ∈ thinRim :=
    show ‖w‖ < 1 / 2 by linarith
  have hrim : rim (coreHalfTurn ((1 : Circle), w)) = (((-√(1 - ‖w‖ ^ 2) : ℝ) : ℂ), w) := by
    refine Prod.ext ?_ rfl
    simp only [rim, coe_coreHalfTurn_fst]
    simp [coreHalfTurn_apply]
  have hp : rim (coreHalfTurn ((1 : Circle), w)) ∈ unitPairs := (rim_mem hq).1
  have hd := boost_den_pos hc hp
  rw [hrim] at hd
  simp only [ofReal_re] at hd
  have hb : boost boostLength (rim (coreHalfTurn ((1 : Circle), w))) =
      (⟨(-√(1 - ‖w‖ ^ 2) + boostLength) / (1 + boostLength * -√(1 - ‖w‖ ^ 2)), 0⟩,
        ((2 / 5 : ℝ) / (1 + boostLength * -√(1 - ‖w‖ ^ 2))) • w) := by
    rw [hrim]
    simp only [boost, ofReal_re, ofReal_im, mul_zero, zero_div, hs]
  have hneg : (-√(1 - ‖w‖ ^ 2) + boostLength) / (1 + boostLength * -√(1 - ‖w‖ ^ 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have hsrc : ((1 : Circle), w) ∈ movedSource := by
    refine ⟨hq, fun e => ?_⟩
    rw [toPair_circleTube hq] at e
    have := congrArg (fun p : ℂ × ℂ => p.1.re) (hb.symm.trans e)
    simp only [pole, ofReal_re] at this
    have h2 := two_mul_halfRoot_sq
    have hh : (0 : ℝ) ≤ halfRoot := by unfold halfRoot; positivity
    nlinarith
  have e := toPair_movedTube hsrc
  rw [hb] at e
  set x := movedTube (1, w) with hx
  have hx3 := sq3_add_one_pos x
  have hh : 0 < halfRoot := by unfold halfRoot; positivity
  have him : x 1 = 0 := by
    have := congrArg (fun p : ℂ × ℂ => p.1.im) e
    simpa [toPair, hx3.ne'] using this
  refine ⟨hsrc, him, ?_, fun hn => ?_⟩
  · have h := congrArg (fun p : ℂ × ℂ => p.1.re) e
    simp only [toPair] at h
    rw [← h] at hneg
    have h' : (sq3 x - 1 - 2 * x 0) / (sq3 x + 1) ≤ 0 := nonpos_of_mul_nonpos_right hneg hh
    rw [div_nonpos_iff] at h'
    rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
    · linarith
    · rw [sq3, him] at h'
      nlinarith
  · have e2 : √(1 - ‖w‖ ^ 2) = boostLength := by rw [hn, hlen]
    have hsq : boostLength ^ 2 = 1 - (2 / 5) ^ 2 := Real.sq_sqrt (by norm_num)
    rw [e, e2]
    refine Prod.ext (Complex.ext (by simp) (by simp)) ?_
    show ((2 / 5 : ℝ) / _) • w = _
    congr 1
    rw [show 1 + boostLength * -boostLength = (2 / 5) ^ 2 by linarith]
    norm_num

/-- Real discs of the moved tube lie in the horizontal plane. -/
lemma movedTube_ofReal_two {q : Circle × ℂ} (hq : q ∈ movedSource) (h : q.2.im = 0) :
    movedTube q 2 = 0 := by
  have h0 : (boost boostLength (rim (coreHalfTurn q))).2.im = 0 := by
    simp only [boost, Complex.smul_im, rim, coreHalfTurn_apply, h, smul_zero]
  have := congrArg (fun p : ℂ × ℂ => p.2.im) (toPair_movedTube hq)
  simpa [toPair, h0, (sq3_add_one_pos _).ne'] using this

/-- The slice at angle one lies in the vertical plane. -/
lemma movedTube_one {w : ℂ} (hq : ((1 : Circle), w) ∈ movedSource) : movedTube (1, w) 1 = 0 := by
  have := congrArg (fun p : ℂ × ℂ => p.1.im) (toPair_movedTube hq)
  simpa [toPair, boost, rim, coe_coreHalfTurn_fst, (sq3_add_one_pos _).ne'] using this

/-- In every neighbourhood of the left oval and of the disc of the right oval there is a tube
about the left oval, its real annulus in the horizontal plane, whose disc at angle one lies in
the vertical plane and carries the unit circle onto the right oval. -/
theorem exists_claspTube {O : Set V} (hO : IsOpen O) (hA : leftOval ⊆ O)
    (hB : ∀ x : V, x 1 = 0 → x 0 ∈ Icc (-3 / 2 : ℝ) (23 / 2) → |x 2| ≤ 1 → x ∈ O) :
    ∃ Φ : Circle × ℂ → V, IsOrientedTube (standardOrientation 3) leftOval Φ ∧ range Φ ⊆ O ∧
      (∀ z (t : ℝ), Φ (z, (t : ℂ)) 2 = 0) ∧ (∀ w : ℂ, Φ (1, w) 1 = 0) ∧
      range (fun u : Circle => Φ (1, (u : ℂ))) = rightOval := by
  obtain ⟨hpe, hpl, -⟩ := place_props
  obtain ⟨hSo, hSi, hSl⟩ := movedTube_props
  set W := movedSource ∩ (place ∘ movedTube) ⁻¹' O with hWdef
  have hW : IsOpen W := ContinuousOn.isOpen_inter_preimage
    (fun q hq => (hpe.continuous.continuousAt.comp
      (hSl q hq).contMDiffAt.continuousAt).continuousWithinAt) hSo hO
  obtain ⟨hcore, hcA⟩ := movedTube_core
  have hW0 : ∀ q : Circle × ℂ, q.2 = 0 → q ∈ W := by
    rintro ⟨z, w⟩ (rfl : w = 0)
    refine ⟨hcore z, hA ?_⟩
    rw [← place_image_circleA, ← hcA]
    exact mem_image_of_mem _ ⟨z, rfl⟩
  have hW1 : ∀ w : ℂ, ‖w‖ ≤ 2 / 5 → ((1 : Circle), w) ∈ W := fun w hw => by
    obtain ⟨h1, h2, h3, -⟩ := movedTube_slice hw
    obtain ⟨a, b, c⟩ := place_disc_bounds h2 h3
    exact ⟨h1, hB _ a b c⟩
  obtain ⟨S, hSld, hSinj, hS, hS0, hS1, hSre, hScirc⟩ := SlamDunk.exists_fibreSqueeze hW
    (r₀ := 2 / 5) (by norm_num) (fun z => hW0 (z, 0) rfl) hW1
  let Φ : Circle × ℂ → V := place ∘ movedTube ∘ S
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ := fun q =>
    ((hSld q).comp _ _ (hSl _ (hS q).1)).comp _ _ (hpl _)
  have he : IsOpenEmbedding Φ := IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph
    fun p q e => hSinj (hSi (hS p).1 (hS q).1 (hpe.injective e))
  have hK : range (fun z : Circle => Φ (z, 0)) = leftOval := by
    rw [← place_image_circleA, ← hcA, ← range_comp]
    congr 1
    funext z
    simp [Φ, hS0]
  have hre : ∀ z (t : ℝ), Φ (z, (t : ℂ)) 2 = 0 := fun z t =>
    place_two_eq_zero (movedTube_ofReal_two (hS _).1 (hSre _ (Complex.ofReal_im t)))
  have hone : ∀ w : ℂ, Φ (1, w) 1 = 0 := fun w => by
    show place (movedTube (S (1, w))) 1 = 0
    have e : S (1, w) = (1, (S (1, w)).2) := Prod.ext (hS1 (1, w)) rfl
    have h := (hS (1, w)).1
    rw [e] at h ⊢
    simp only [place, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      movedTube_one h, mul_zero]
    exact (clamp_props (by norm_num) (by norm_num) 0).1 (by simp)
  have hcirc : range (fun u : Circle => Φ (1, (u : ℂ))) = rightOval := by
    have hu := hScirc
    have hnorm : ∀ u : Circle, ‖(2 / 5 : ℝ) • (u : ℂ)‖ = 2 / 5 := fun u => by
      rw [norm_smul, Circle.norm_coe]; norm_num
    have hto : ∀ u : Circle, toPair (movedTube (S (1, (u : ℂ)))) = (0, (u : ℂ)) := fun u => by
      rw [hu, (movedTube_slice (hnorm u).le).2.2.2 (hnorm u), smul_smul]
      norm_num
    have hB' : range (fun u : Circle => movedTube (S (1, (u : ℂ)))) = circleB := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨u, rfl⟩
        exact congrArg Prod.fst (hto u)
      · have hn := toPair_mem x
        have hx' : (toPair x).1 = 0 := hx
        simp only [unitPairs, mem_ofPred_eq, hx', map_zero, zero_add] at hn
        let z : Circle := ⟨(toPair x).2, mem_sphere_zero_iff_norm.2
          (by rw [Complex.norm_def, hn, Real.sqrt_one])⟩
        refine ⟨z, ?_⟩
        show movedTube (S (1, (z : ℂ))) = x
        rw [← ofPair_toPair (movedTube (S (1, (z : ℂ)))), hto,
          show ((0 : ℂ), (z : ℂ)) = toPair x from Prod.ext hx'.symm rfl, ofPair_toPair]
    rw [show (fun u : Circle => Φ (1, (u : ℂ))) =
        place ∘ fun u : Circle => movedTube (S (1, (u : ℂ))) from
      rfl, range_comp, hB', ← flipLinear_image_circleA, rightOval, ← place_image_circleA,
      image_image, image_image]
    simp only [place_flipLinear]
  have hrange : range Φ ⊆ O := range_subset_iff.2 fun q => (hS q).2
  rcases isOrientedTube_or_discConj (o := standardOrientation 3) he hl hK with h | h
  · exact ⟨Φ, h, hrange, hre, hone, hcirc⟩
  · have hconj : ∀ (z : Circle) (w : ℂ), discConj (z, w) = (z, conj w) := fun _ _ => rfl
    refine ⟨Φ ∘ discConj, h, (range_comp_subset_range _ _).trans hrange, fun z t => ?_,
      fun w => ?_, ?_⟩
    · rw [comp_apply, hconj, Complex.conj_ofReal]; exact hre z t
    · rw [comp_apply, hconj]; exact hone _
    · rw [← hcirc, show (fun u : Circle => (Φ ∘ discConj) (1, (u : ℂ))) =
        (fun u : Circle => Φ (1, (u : ℂ))) ∘ Inv.inv from funext fun u => by
          simp only [comp_apply, hconj, Circle.coe_inv_eq_conj]]
      exact inv_surjective.range_comp _

end Canon.ClaspModel
