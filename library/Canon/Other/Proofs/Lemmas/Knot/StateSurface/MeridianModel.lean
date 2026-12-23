import Canon.Other.Proofs.Lemmas.Knot.StateSurface.MeridianTransfer
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Spine
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.StraightTube
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sweep

/-!
# No loop of the surface is a multiple of a meridian of the straightened tube

Over the centre of a crossing the section of the surface across the upper strand points straight
down at every small radius, so there the tube that straightens the surface has round loops for its
meridians, up to the radius. Slid along the band these become the meridian of the upper strand for
which the surface of an adequate diagram has the meridian condition.

## Main results

* `Canon.StateSurface.Crossings.eq_zero_of_straightened_meridian`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.StateSurface

/-- Going `j` times round a loop is the `j`th power of going round once. -/
theorem fromPath_circle_zpow {Y : Type*} [TopologicalSpace Y] (L : C(Circle, Y)) {y : Y}
    (p : Path y y) (hp : ∀ t, p t = L (Circle.exp (2 * π * t))) (j : ℤ) (q : Path y y)
    (hq : ∀ t, q t = L (Circle.exp (2 * π * j * t))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ^ j := by
  let Ψ : C(ℝ, Y) := ⟨fun s => L (Circle.exp (2 * π * s)), by fun_prop⟩
  have hy : ∀ n : ℤ, Ψ n = y := fun n => by
    rw [← p.source, hp]
    exact congrArg L (Eq.trans (Circle.exp_eq_one.2 ⟨n, by ring⟩) (by simp))
  let P : ∀ n : ℤ, Path y y := fun n =>
    ((Path.segment (0 : ℝ) n).map Ψ.continuous).cast (by simpa using (hy 0).symm) (hy n).symm
  have hP : ∀ (n : ℤ) t, P n t = L (Circle.exp (2 * π * n * t)) := fun n t => by
    simp only [P, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.segment_apply,
      AffineMap.lineMap_apply_ring', Ψ, ContinuousMap.coe_mk]
    congr 2
    ring
  let Q : Multiplicative ℤ → FundamentalGroup Y y := fun n =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (P n.toAdd))
  have hQ : ∀ m n, Q (m * n) = Q m * Q n := by
    intro m n
    refine (congrArg FundamentalGroup.fromPath ?_ :
      _ = FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (P n.toAdd)).trans
        (Path.Homotopic.Quotient.mk (P m.toAdd))))
    rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq, toAdd_mul]
    obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic
      (Path.segment (0 : ℝ) ((m.toAdd + n.toAdd : ℤ) : ℝ))
      ((Path.segment (0 : ℝ) (n.toAdd : ℝ)).trans
        ((Path.segment (n.toAdd : ℝ) ((m.toAdd + n.toAdd : ℤ) : ℝ))))).map Ψ
    refine ⟨{ H with
      map_zero_left := fun t => H.apply_zero t
      map_one_left := fun t => (H.apply_one t).trans ?_
      prop' := fun s t ht => H.prop' s t ht }⟩
    simp only [Path.coe_toContinuousMap, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · rfl
    · rw [hP]
      simp only [Ψ, ContinuousMap.coe_mk, Path.segment_apply, AffineMap.lineMap_apply_ring']
      refine congrArg L (Circle.exp_eq_exp.2 ⟨n.toAdd, ?_⟩)
      push_cast
      ring
  have hone : ∀ (n : ℤ) (r : Path y y), (∀ t, r t = L (Circle.exp (2 * π * n * t))) →
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) = Q (Multiplicative.ofAdd n) :=
    fun n r hr => by
      rw [show r = P n from Path.ext (funext fun t => (hr t).trans (hP n t).symm)]
      rfl
  rw [hone j q hq, hone 1 p (fun t => by rw [hp, Int.cast_one, mul_one])]
  show MonoidHom.mk' Q hQ (Multiplicative.ofAdd j) =
    MonoidHom.mk' Q hQ (Multiplicative.ofAdd 1) ^ j
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_one, Int.cast_id]

/-- The real part of a point of the circle given by its angle. -/
lemma re_circleExp (r : ℝ) : ((Circle.exp r : Circle) : ℂ).re = Real.cos r := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of a point of the circle given by its angle. -/
lemma im_circleExp (r : ℝ) : ((Circle.exp r : Circle) : ℂ).im = Real.sin r := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The unit pointing straight down. -/
def downUnit : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The gauge of the unit pointing down is one. -/
lemma slopeGauge_downUnit : slopeGauge (downUnit : ℂ) = 1 := by
  simp [slopeGauge_apply, downUnit]

namespace Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

/-- Near the upper strand in a square only the strand is on the knot. -/
lemma square_upper_notMem_image (c : Fin D.numCrossings) {u : ℝ} (hu : |u| ≤ 1) {x : ℂ}
    (hx : x ≠ 0) (hre : |x.re| ≤ 1) (him : |x.im| < 2) :
    planeHeightHomeomorph (X.square c (u, x.re), 1 + x.im) ∉ K.1.image := fun h => by
  obtain ⟨i, s, hs, hz⟩ := planeHeight_mem_image_iff.1 h
  obtain ⟨a, b⟩ := abs_le.1 hu
  obtain ⟨a', b'⟩ := abs_le.1 hre
  have hmem : ((u, x.re) : ℝ × ℝ) ∈ outerSquare :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rcases X.height_square hmem hs with ⟨h0, e⟩ | ⟨-, e⟩ <;> rw [e] at hz <;> simp only at hz
  · exact hx (Complex.ext h0 (by simp only [Complex.zero_im]; linarith))
  · linarith [(abs_lt.1 him).1]

/-- The round loop about the upper strand at the centre of a crossing, slid along the band, is the
meridian there. -/
theorem eq_zero_of_centre_roundLoop (hfree : ∀ i, ∃ x, X.comp x = i)
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) [Nonempty (Fin D.numCrossings)]
    (c : Fin D.numCrossings) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) (j : ℤ)
    (q : X.openStateSurface) (γ : Path q q)
    (δ : Path (X.openSurfaceMap q) (X.openSurfaceMap q))
    (hq : (q : (ℝ × ℝ) × ℝ) = (X.square c (0, 0), 1 - κ))
    (hδ : ∀ t, (δ t : EuclideanSpace ℝ (Fin 3)) = planeHeightHomeomorph
      (X.square c (0, -((D.sign c : ℝ) * (κ * Real.sin (2 * π * j * t)))),
        1 - κ * Real.cos (2 * π * j * t)))
    (h : (γ.map X.openSurfaceMap.continuous).Homotopic δ) : j = 0 := by
  -- the point of the band over `u = s / 2` and its offset from the strand
  let w : unitInterval → ℝ := fun s => -((1 - (s : ℝ)) * κ + s / 2)
  have hw : ∀ s, w s ∈ Ico (-(1 / 2) : ℝ) 0 := fun s => by
    obtain ⟨s0, s1⟩ := s.2
    simp only [w, mem_Ico]
    constructor
    · nlinarith
    · rcases s0.lt_or_eq with h | h
      · nlinarith
      · rw [← h]; linarith
  let x : unitInterval → ℂ := fun s => ⟨-((s : ℝ) / 2) * w s / (2 + w s), w s⟩
  have hre : ∀ s, 0 ≤ (x s).re ∧ (x s).re ≤ 1 / 6 := fun s => by
    obtain ⟨w1, w2⟩ := hw s
    obtain ⟨s0, s1⟩ := s.2
    refine ⟨div_nonneg (by nlinarith) (by linarith), (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩
  have hnorm : ∀ s, ‖x s‖ ≤ 2 / 3 := fun s => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_nonneg (hre s).1, show (x s).im = w s from rfl, abs_of_neg (hw s).2]
    linarith [(hw s).1, (hre s).2]
  have hxne : ∀ s, x s ≠ 0 := fun s e => (hw s).2.ne (congrArg Complex.im e)
  have hwc : Continuous w := by fun_prop
  have hxc : Continuous x := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun s : unitInterval =>
      (-((s : ℝ) / 2) * w s / (2 + w s), w s)) (Continuous.prodMk ?_ hwc)
    exact (by fun_prop : Continuous fun s : unitInterval => -((s : ℝ) / 2) * w s).div
      (continuous_const.add hwc) fun s => by linarith [(hw s).1]
  let G : C(unitInterval × Circle, K.1.complement) :=
    ⟨fun p => ⟨planeHeightHomeomorph (X.square c ((p.1 : ℝ) / 2, (x p.1 * p.2).re),
        1 + (x p.1 * p.2).im), by
      have hn : ‖x p.1 * p.2‖ ≤ 2 / 3 := by rw [norm_mul, Circle.norm_coe, mul_one]; exact hnorm _
      exact X.square_upper_notMem_image c
        (abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
        (mul_ne_zero (hxne _) (Circle.coe_ne_zero _))
        ((Complex.abs_re_le_norm _).trans (by linarith))
        ((Complex.abs_im_le_norm _).trans_lt (by linarith))⟩, by
      have := X.continuous_square c
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩
  let r : C(unitInterval, X.openStateSurface) :=
    ⟨fun s => ⟨X.bandPoint c (((s : ℝ) / 2, (x s).re), 1 + w s), by
      obtain ⟨w1, w2⟩ := hw s
      obtain ⟨r1, r2⟩ := hre s
      obtain ⟨s0, s1⟩ := s.2
      refine X.bandPoint_mem_openStateSurface ⟨?_, ?_, ?_⟩
        (abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩)
      · rw [abs_of_nonneg (by simp only; linarith)]
        simp only
        linarith
      · rw [abs_le]
        simp only
        constructor <;> linarith
      · have e : (x s).re * (2 + w s) = -((s : ℝ) / 2) * w s :=
          div_mul_cancel₀ _ (by linarith : (2 + w s) ≠ 0)
        simp only
        linarith⟩, by
      have := X.continuous_square c
      refine Continuous.subtype_mk ?_ _
      unfold bandPoint
      fun_prop⟩
  have hr : ∀ s, X.openSurfaceMap (r s) = G (s, (ContinuousMap.const _ 1 : C(unitInterval,
      Circle)) s) :=
    fun s => Subtype.ext (by simp [r, G, openSurfaceMap, bandPoint, x])
  have hq0 : q = r 0 := Subtype.ext (hq.trans (by simp [r, bandPoint, x, w, sub_eq_add_neg]))
  subst hq0
  -- the sense of the round loop
  obtain ⟨j', hj', hδ'⟩ : ∃ j' : ℤ, (j' = j ∨ j' = -j) ∧
      ∀ t, δ t = G (0, 1 * Circle.exp (2 * π * j' * t)) := by
    refine ⟨if D.isPositive c then -j else j, by split_ifs <;> simp, fun t => Subtype.ext ?_⟩
    rw [hδ]
    cases hb : D.isPositive c <;>
      simp [G, x, w, LinkDiagram.sign, hb, re_circleExp, im_circleExp, -Circle.coe_exp,
        sub_eq_add_neg]
  suffices j' = 0 by omega
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩)
  obtain ⟨γ₁, hγ₁⟩ := exists_loop_homotopic_meridian X.openSurfaceMap G r (ContinuousMap.const _ 1)
    hr j' (a₀ := 1) (PathConnectedSpace.joined _ _) γ δ hδ' h
  have hr1 : r 1 = X.meridianStart c := Subtype.ext (by
    simp [r, meridianStart, cornerPoint, bandPoint, x, w, side]; norm_num)
  let L : C(Circle, K.1.complement) := G.comp ((ContinuousMap.const _ (1 : unitInterval)).prodMk
    (ContinuousMap.id _))
  have hL : ∀ t : ℝ, L (Circle.exp (2 * π * t)) =
      ⟨X.nearUpper c (meridianOffset t), X.nearUpper_mem_complement c t⟩ := fun t => by
    refine Subtype.ext ?_
    simp [L, G, nearUpper, meridianOffset, x, w, re_circleExp, im_circleExp, -Circle.coe_exp]
    constructor <;> norm_num <;> ring_nf
  let δ₁ : Path (⟨X.nearUpper c (meridianOffset 0),
      X.nearUpper_mem_complement c 0⟩ : K.1.complement)
      ⟨X.nearUpper c (meridianOffset 0), X.nearUpper_mem_complement c 0⟩ :=
    { toFun := fun t => L (Circle.exp (2 * π * j' * t))
      continuous_toFun := by fun_prop
      source' := by simpa using hL 0
      target' := by
        rw [Icc.coe_one, mul_one, show Circle.exp (2 * π * j') = Circle.exp (2 * π * (0 : ℝ)) from
          Circle.exp_eq_exp.2 ⟨j', by ring⟩]
        exact hL 0 }
  have e0 : X.openSurfaceMap (r 1) =
      ⟨X.nearUpper c (meridianOffset 0), X.nearUpper_mem_complement c 0⟩ := by
    rw [hr1]; exact X.openSurfaceMap_meridianStart c
  have h1 := hγ₁ (δ₁.cast e0 e0) fun t => by simp [δ₁, L]
  refine X.eq_zero_of_map_eq_meridianLoop_zpow hfree hP hA hconn c
    (g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ₁.cast hr1.symm hr1.symm))) ?_
  rw [← fromPath_circle_zpow L (X.meridianLoop c) (fun t => (hL t).symm) j' δ₁ fun t => rfl,
    FundamentalGroup.mapOfEq_apply]
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  obtain ⟨H⟩ := h1
  exact ⟨{ H with
    map_zero_left := fun t => H.apply_zero t
    map_one_left := fun t => H.apply_one t
    prop' := fun s t ht => H.prop' s t ht }⟩

/-- No loop of the open surface is homotopic off the knot to a non-zero multiple of a meridian of
the tube in whose discs the surface is straight. -/
theorem eq_zero_of_straightened_meridian (hfree : ∀ i, ∃ x, X.comp x = i)
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) [Nonempty (Fin D.numCrossings)] {η : ℝ}
    (hη : η ≤ 1 / 2) {e : Circle × ℝ → Circle}
    (hsweep : ∀ z x, x ≠ 0 → slopeGauge x ≤ η →
      ((z, x) ∈ X.sweptSet ↔ Gauge.direction x = e (z, slopeGauge x)))
    {δ : ℝ} (hδ : 0 < δ) (a : ℤ)
    (hsmall : ∀ p, slopeGauge (slopeGauge.straightening e δ a p).2 ≤ η)
    (hf : IsOpenEmbedding fun p => toSphereThree (X.ribbonMap (slopeGauge.straightening e δ a p)))
    {τ : SolidTorus → SphereThree} (hτ : ∀ p : SolidTorus,
      τ p = toSphereThree (X.ribbonMap (slopeGauge.straightening e δ a (p.1, p.2))))
    (hK : tubeCore τ = K.1.sphereImage) {u : C(Circle, Circle)} (hu : ∀ z, u z = z ^ (-a))
    (hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (toSphereThree (X.ribbonMap (slopeGauge.straightening e δ a (z, w))) ∈
        planeHeightToSphere '' X.stateSurface ↔ w = ‖w‖ * (u z : ℂ))) :
    ∀ (j : ℤ) (z : (X.stateSurface \ planeHeightHomeomorph ⁻¹' K.1.image : Set ((ℝ × ℝ) × ℝ)))
      (γ : Path z z)
      (δ : Path (K.1.complementMap (sdiffToComplement K X.stateSurface z))
        (K.1.complementMap (sdiffToComplement K X.stateSurface z))) (p : Torus),
      (∀ t, (δ t : SphereThree) = τ (SolidTorus.boundaryMap
        (p.1, p.2 * Circle.exp (2 * π * j * t)))) →
      (γ.map (K.1.complementMap.comp (sdiffToComplement K X.stateSurface)).continuous).Homotopic δ →
        j = 0 := by
  obtain ⟨c⟩ := ‹Nonempty (Fin D.numCrossings)›
  set z₀ : Circle := Circle.exp (2 * π * X.time (c, true)) with hz₀
  have hs : |(D.sign c : ℝ)| = 1 := by
    cases hb : D.isPositive c <;> simp [LinkDiagram.sign, hb]
  -- over the centre of the crossing the surface points down at every small radius
  have he : ∀ s, 0 < s → s ≤ η → e (z₀, s) = downUnit := by
    intro s h0 h1
    have hne : slopeGauge.point s (e (z₀, s)) ≠ 0 := fun h => h0.ne' (by
      rw [← slopeGauge.map_point h0.le (e (z₀, s)), h, slopeGauge.map_zero])
    have hm := (hsweep z₀ _ hne ((slopeGauge.map_point h0.le _).trans_le h1)).2
      (by rw [slopeGauge.map_point h0.le, slopeGauge.direction_point h0])
    obtain ⟨b1, b2, b3⟩ :=
      bounds_of_slopeGauge_le ((slopeGauge.map_point h0.le (e (z₀, s))).trans_le h1)
    have hiff := X.mem_sweptSet_upper_iff c 0 (u := 0) (x := slopeGauge.point s (e (z₀, s)))
      (by norm_num) (by linarith) (by linarith)
    rw [mul_zero, mul_zero, Int.cast_zero, add_zero, add_zero, ← hz₀] at hiff
    obtain ⟨hw, hv⟩ := (mem_upperSection_iff (fun σ => (X.depth_le _).trans (by norm_num)) le_rfl
      (by rw [abs_neg, abs_mul, hs, one_mul]; linarith) (by linarith)).1 (hiff.1 hm)
    have hre : (slopeGauge.point s (e (z₀, s))).re = 0 := by
      rw [upperOffset, neg_zero, zero_mul, zero_div, min_eq_left (le_max_right _ _), neg_eq_zero,
        mul_eq_zero] at hv
      exact hv.resolve_left fun h => by rw [h, abs_zero] at hs; exact zero_ne_one hs
    refine (slopeGauge.direction_point h0 (e (z₀, s))).symm.trans (Circle.ext ?_)
    rw [Gauge.coe_direction hne]
    set x := slopeGauge.point s (e (z₀, s))
    have hxim : x.im < 0 := lt_of_le_of_ne hw fun h => hne (Complex.ext hre h)
    have hx : x = ((-x.im : ℝ) : ℂ) * (downUnit : ℂ) := Complex.ext (by simp [downUnit, hre])
      (by simp [downUnit])
    rw [div_eq_iff (by simpa using hne), mul_comm]
    conv_lhs => rw [hx]
    congr 1
    rw [Complex.norm_def, Complex.normSq_apply, hre, mul_zero, zero_add, ← neg_mul_neg x.im,
      Real.sqrt_mul_self (by linarith)]
  -- the disc over the centre
  set b : ℝ := δ * (√(1 + 1 ^ 2))⁻¹
  have hb : 0 < b := by positivity
  have hgpos : ∀ v : Circle, 0 < slopeGauge (v : ℂ) := fun v =>
    slopeGauge.pos _ (Circle.coe_ne_zero v)
  let m : C(Circle, ℝ) := ⟨fun v => b * slopeGauge (v : ℂ) /
      slopeGauge ((downUnit * v : Circle) : ℂ),
    (continuous_const.mul (slopeGauge.continuous.comp continuous_subtype_val)).div
      (slopeGauge.continuous.comp (continuous_subtype_val.comp (continuous_const_mul downUnit)))
      fun v => (hgpos _).ne'⟩
  have hm0 : ∀ v, 0 < m v := fun v => div_pos (mul_pos hb (hgpos v)) (hgpos _)
  have hfib : ∀ v : Circle, (slopeGauge.straightening e δ a
      (z₀, (1 : ℝ) * ((u z₀ * v : Circle) : ℂ))).2 = (m v : ℂ) * v * downUnit := fun v => by
    set w : ℂ := (1 : ℝ) * ((u z₀ * v : Circle) : ℂ) with hw
    have hy : ((z₀ ^ a : Circle) : ℂ) * OpenPartialHomeomorph.univBall (0 : ℂ) δ w =
        (b : ℂ) * v := by
      rw [Gauge.univBall_apply hδ, hw, Complex.ofReal_one, one_mul, Circle.norm_coe, Circle.coe_mul,
        hu, zpow_neg, Circle.coe_inv]
      field_simp [Circle.coe_ne_zero]
      simp only [b]
      push_cast
      ring_nf
    have hy0 : (b : ℂ) * v ≠ 0 := mul_ne_zero (by simpa using hb.ne') (Circle.coe_ne_zero v)
    have hN : 0 < slopeGauge ((b : ℂ) * v) := slopeGauge.pos _ hy0
    have hx : (slopeGauge.straightening e δ a (z₀, w)).2 = slopeGauge.point
        (slopeGauge ((b : ℂ) * v)) (e (z₀, slopeGauge ((b : ℂ) * v)) * v) := by
      simp only [Gauge.straightening, Gauge.twistFun, hy, if_neg hy0,
        Gauge.direction_ofReal_mul hb v]
    have hle : slopeGauge ((b : ℂ) * v) ≤ η := by
      have := hsmall (z₀, w)
      rwa [hx, slopeGauge.map_point hN.le] at this
    rw [hx, he _ hN hle, Gauge.point, slopeGauge.smul _ _ hb.le]
    simp only [m, ContinuousMap.coe_mk, Circle.coe_mul]
    ring
  set κ : ℝ := m 1
  have hκ : 0 < κ := hm0 1
  set x₀ : ℂ := (κ : ℂ) * downUnit
  let ρ : C(Circle, ℝ) := ⟨fun v => m v / κ, m.continuous.div_const κ⟩
  have hρx : ∀ v : Circle, (ρ v : ℂ) * v * x₀ = (m v : ℂ) * v * downUnit := fun v => by
    have : (κ : ℂ) ≠ 0 := by simpa using hκ.ne'
    simp only [ρ, x₀, ContinuousMap.coe_mk]
    push_cast
    field_simp
  have hbd : ∀ v : Circle, |((m v : ℂ) * v * downUnit).re| ≤ 1 / 2 ∧
      |((m v : ℂ) * v * downUnit).im| ≤ 1 := fun v => by
    obtain ⟨b1, b2, b3⟩ := bounds_of_slopeGauge_le (hfib v ▸ hsmall _)
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hκ1 : κ ≤ 1 / 2 := by
    have h := hfib 1 ▸ hsmall (z₀, (1 : ℝ) * ((u z₀ * 1 : Circle) : ℂ))
    rw [Circle.coe_one, mul_one, slopeGauge.smul _ _ hκ.le, slopeGauge_downUnit, mul_one] at h
    exact h.trans hη
  let Φ : C(ℂ, (ℝ × ℝ) × ℝ) := ⟨fun x => (X.square c (0, -((D.sign c : ℝ) * x.re)), 1 + x.im), by
    have := X.continuous_square c
    fun_prop⟩
  refine eq_zero_of_roundLoops hK hf hτ hray z₀ (r := 1) ⟨one_pos, one_lt_two⟩ Φ x₀ ρ
    (div_self hκ.ne') (fun v => ?_) (fun s hs' v => ?_) fun j q γ δ' hq hδ' hγ => ?_
  · rw [hρx, ← hfib]
    set x := (slopeGauge.straightening e δ a (z₀, (1 : ℝ) * ((u z₀ * v : Circle) : ℂ))).2
    have hr : X.ribbon (X.time (c, true), x.re) = X.square c (0, -((D.sign c : ℝ) * x.re)) := by
      simpa using X.ribbon_upper c (u := 0) (by norm_num) 0 x.re
    have hz : K.curve (X.time (c, true)) 2 = 1 := by
      simpa using X.curve_two_eq (c, true) (d := 0) (by simp [X.radius_pos.le]) 0
    show toSphereThree (X.ribbonMap (z₀, x)) = toSphereThree (planeHeightHomeomorph (Φ x))
    rw [hz₀, ribbonMap_exp, hr, hz]
    rfl
  · obtain ⟨s0, s1⟩ := hs'
    have hpos : 0 < (1 - s) * ρ v + s := by
      have : 0 < ρ v := div_pos (hm0 v) hκ
      rcases s0.lt_or_eq with h | h
      · nlinarith
      · rw [← h]; linarith
    set x := (((1 - s) * ρ v + s : ℝ) : ℂ) * v * x₀ with hxdef
    have hlin : x = ((1 - s : ℝ) : ℂ) * ((m v : ℂ) * v * downUnit) + (s : ℂ) * (v * x₀) := by
      rw [← hρx, hxdef]; push_cast; ring
    have hn : ‖(v : ℂ) * x₀‖ ≤ 1 / 2 := by
      simp only [x₀, norm_mul, Circle.norm_coe, Complex.norm_real, one_mul, mul_one]
      rwa [Real.norm_of_nonneg hκ.le]
    obtain ⟨m1, m2⟩ := hbd v
    have hre : |x.re| ≤ 1 := by
      rw [hlin]
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      have h2 := (Complex.abs_re_le_norm _).trans hn
      rw [abs_le] at m1 h2 ⊢
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left m1.1 (sub_nonneg.2 s1),
        mul_le_mul_of_nonneg_left m1.2 (sub_nonneg.2 s1), mul_le_mul_of_nonneg_left h2.1 s0,
        mul_le_mul_of_nonneg_left h2.2 s0]
    have him : |x.im| < 2 := by
      rw [hlin]
      simp only [Complex.add_im, Complex.im_ofReal_mul]
      have h2 := (Complex.abs_im_le_norm _).trans hn
      rw [abs_le] at m2 h2
      rw [abs_lt]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left m2.1 (sub_nonneg.2 s1),
        mul_le_mul_of_nonneg_left m2.2 (sub_nonneg.2 s1), mul_le_mul_of_nonneg_left h2.1 s0,
        mul_le_mul_of_nonneg_left h2.2 s0]
    have hne : x ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne')
      (Circle.coe_ne_zero v)) (mul_ne_zero (by simpa using hκ.ne') (Circle.coe_ne_zero _))
    refine X.square_upper_notMem_image c (u := 0) (x := ⟨-((D.sign c : ℝ) * x.re), x.im⟩)
      (by simp) (fun h => hne ?_) ?_ him
    · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
      refine Complex.ext ?_ h2
      simpa [show (D.sign c : ℝ) ≠ 0 from fun h => by rw [h, abs_zero] at hs; exact zero_ne_one hs]
        using h1
    · simpa [abs_mul, hs] using hre
  · refine X.eq_zero_of_centre_roundLoop hfree hP hA hconn c hκ hκ1 j q γ δ' ?_ (fun t => ?_) hγ
    · rw [hq]
      simp [Φ, x₀, downUnit, sub_eq_add_neg]
    · refine (hδ' t).trans ?_
      simp [Φ, x₀, downUnit, re_circleExp, im_circleExp, -Circle.coe_exp, sub_eq_add_neg,
        mul_comm κ]

end Crossings

end Canon.StateSurface

end
