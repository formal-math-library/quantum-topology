import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Cover
import Canon.Other.Proofs.Lemmas.Topology.GaugeMonodromy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Local gauges on the complement of `T(2, 2n + 1)`

For elements with `a ^ 2 = b ^ (2n + 1)` the powers of `a` that count turns about the first core
and of `b` that count turns about the second differ by locally constant factors where the two
tori meet, once both are shifted by the integer `turn`, the excess of `arg (-Q) + π` over
`2 arg w - (2n + 1) arg z` in full turns. Their monodromy represents the group of the complement.
-/

noncomputable section

open Complex Filter Set Topology
open scoped unitInterval Real ComplexConjugate

namespace Canon.TwoStrandTorusKnot

open SphereThree

variable {n : ℕ}

/-- The complement of the knot. -/
abbrev Complement (n : ℕ) := ↥(knot n)ᶜ

/-- The first torus in the complement. -/
def innerIncl (n : ℕ) : C(innerSet n, Complement n) :=
  ⟨fun x => ⟨x.1, innerSet_union_outerSet n ▸ Or.inl x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The second torus in the complement. -/
def outerIncl (n : ℕ) : C(outerSet n, Complement n) :=
  ⟨fun x => ⟨x.1, innerSet_union_outerSet n ▸ Or.inr x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The domains of two branches of the argument, cut along the negative or the positive reals. -/
def branchSet : Bool → Set ℂ
  | true => slitPlane
  | false => {z | -z ∈ slitPlane}

/-- The number of turns by which a branch exceeds the argument. -/
def branchShift : Bool → ℂ → ℤ
  | true, _ => 0
  | false, z => if z.arg < 0 then 1 else 0

/-- A branch of the argument. -/
def branchAngle (s : Bool) (z : ℂ) : ℝ := z.arg + 2 * π * branchShift s z

/-- Every number that is not zero is in one of the domains. -/
lemma exists_mem_branchSet {z : ℂ} (hz : z ≠ 0) : ∃ s, z ∈ branchSet s := by
  by_cases h : z ∈ slitPlane
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    rw [mem_slitPlane_iff] at h
    push Not at h
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rcases h.1.eq_or_lt with h' | h'
    · exact absurd (Complex.ext h' h.2) hz
    · simpa using h'

/-- The domains are open. -/
lemma isOpen_branchSet : ∀ s, IsOpen (branchSet s)
  | true => isOpen_slitPlane
  | false => isOpen_slitPlane.preimage continuous_neg

/-- A branch is continuous on its domain. -/
lemma continuousAt_branchAngle {s : Bool} {z : ℂ} (hz : z ∈ branchSet s) :
    ContinuousAt (branchAngle s) z := by
  cases s
  · have heq : branchAngle false =ᶠ[𝓝 z] fun y => (-y).arg + π := by
      filter_upwards [(isOpen_branchSet false).mem_nhds hz] with y hy
      have hy' : -y ∈ slitPlane := hy
      rw [mem_slitPlane_iff, neg_re, neg_im, neg_pos, neg_ne_zero] at hy'
      rcases lt_trichotomy y.im 0 with h | h | h
      · rw [branchAngle, branchShift, if_pos (arg_neg_iff.2 h),
          arg_neg_eq_arg_add_pi_of_im_neg h]
        push_cast; ring
      · have hre : y.re < 0 := hy'.resolve_right (absurd h)
        rw [branchAngle, branchShift, if_neg (by rw [arg_neg_iff]; linarith),
          arg_neg_eq_arg_sub_pi_iff.2 (Or.inr ⟨h, hre⟩)]
        push_cast; ring
      · rw [branchAngle, branchShift, if_neg (by rw [arg_neg_iff]; linarith),
          arg_neg_eq_arg_sub_pi_of_im_pos h]
        push_cast; ring
    refine ContinuousAt.congr ?_ heq.symm
    exact ((continuousAt_arg (show -z ∈ slitPlane from hz)).comp (f := fun y : ℂ => -y)
      continuous_neg.continuousAt).add continuousAt_const
  · exact (continuousAt_arg (show z ∈ slitPlane from hz)).congr
      (Eventually.of_forall fun y => by simp [branchAngle, branchShift])

/-- An integer whose multiple of `2 π` varies continuously is locally constant. -/
lemma eventually_eq_of_continuousAt {X : Type*} [TopologicalSpace X] {x : X} {f : X → ℤ}
    {g : X → ℝ} (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, g y = 2 * π * f y) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  filter_upwards [h, hg.eventually (Metric.ball_mem_nhds _ Real.two_pi_pos)] with y hy hd
  rw [Real.dist_eq, hy, h.self_of_nhds, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos,
    mul_lt_iff_lt_one_right Real.two_pi_pos] at hd
  have : |f y - f x| < 1 := by exact_mod_cast hd
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)

open Classical in
/-- The excess of `arg (-Q) + π` over `2 arg w - (2n + 1) arg z` in full turns, where the two
tori meet. -/
def turn (n : ℕ) (x : SphereThree) : ℤ :=
  if x ∈ innerSet n ∩ outerSet n then
    round (((-knotForm n x).arg + π - 2 * (secondCoord x).arg +
      (2 * n + 1) * (firstCoord x).arg) / (2 * π))
  else 0

/-- The excess is a whole number of turns. -/
lemma two_pi_mul_turn {x : SphereThree} (hx : x ∈ innerSet n ∩ outerSet n) :
    2 * π * turn n x = (-knotForm n x).arg + π - 2 * (secondCoord x).arg +
      (2 * n + 1) * (firstCoord x).arg := by
  have hz := firstCoord_ne_zero hx.1
  have hw := secondCoord_ne_zero hx.2
  have hang : (((-knotForm n x).arg + π : ℝ) : Real.Angle) =
      ((2 * (secondCoord x).arg - (2 * n + 1) * (firstCoord x).arg : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, arg_neg_coe_angle (knotForm_ne_zero hx), knotForm,
      arg_mul_coe_angle (pow_ne_zero _ hw) (pow_ne_zero _ ((map_ne_zero _).2 hz)),
      arg_pow_coe_angle, arg_pow_coe_angle, arg_conj_coe_angle, add_assoc,
      Real.Angle.coe_pi_add_coe_pi, add_zero, smul_neg, ← Real.Angle.coe_nsmul,
      ← Real.Angle.coe_nsmul, ← sub_eq_add_neg, ← Real.Angle.coe_sub]
    congr 1
    push_cast [nsmul_eq_mul]
    rfl
  obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hj' : ((-knotForm n x).arg + π - 2 * (secondCoord x).arg +
      (2 * n + 1) * (firstCoord x).arg) / (2 * π) = (j : ℝ) := by
    rw [div_eq_iff Real.two_pi_pos.ne']; linear_combination hj
  rw [turn, if_pos hx, hj', round_intCast]
  linear_combination -hj

/-- The members of the cover for the gauges. -/
def gaugeSet (n : ℕ) : Bool × Bool → Set (Complement n)
  | (true, s) => {x | x.1 ∈ innerSet n ∧ firstCoord x.1 ∈ branchSet s}
  | (false, s) => {x | x.1 ∈ outerSet n ∧ secondCoord x.1 ∈ branchSet s}

variable {H : Type*} [Group H]

/-- The gauges. -/
def gaugeFun (n : ℕ) (a b : H) : Bool × Bool → Complement n → H
  | (true, s), x => a ^ (turn n x.1 + branchShift s (firstCoord x.1))
  | (false, s), x => b ^ ((n : ℤ) * turn n x.1 + branchShift s (secondCoord x.1))

/-- Two branches differ by a locally constant shift. -/
lemma eventually_branchShift_sub {X : Type*} [TopologicalSpace X] {c : X → ℂ} (hc : Continuous c)
    {s s' : Bool} {x : X} (hs : c x ∈ branchSet s) (hs' : c x ∈ branchSet s') :
    ∀ᶠ y in 𝓝 x, branchShift s (c y) - branchShift s' (c y) =
      branchShift s (c x) - branchShift s' (c x) :=
  eventually_eq_of_continuousAt (f := fun y => branchShift s (c y) - branchShift s' (c y))
    (g := fun y => branchAngle s (c y) - branchAngle s' (c y))
    (((continuousAt_branchAngle hs).comp hc.continuousAt).sub
      ((continuousAt_branchAngle hs').comp hc.continuousAt))
    (Eventually.of_forall fun y => by simp only [branchAngle]; push_cast; ring)

/-- Near a point where the tori meet the quotient of the two gauges is constant. -/
lemma eventually_gauge_mixed {a b : H} (hab : a ^ 2 = b ^ (2 * n + 1)) {s s' : Bool}
    {x : Complement n} (hx : x ∈ gaugeSet n (true, s)) (hx' : x ∈ gaugeSet n (false, s')) :
    ∀ᶠ y in 𝓝 x, gaugeFun n a b (true, s) y * (gaugeFun n a b (false, s') y)⁻¹ =
      gaugeFun n a b (true, s) x * (gaugeFun n a b (false, s') x)⁻¹ := by
  set J : Complement n → ℤ := fun y => turn n y.1 +
    (2 * n + 1) * branchShift s (firstCoord y.1) - 2 * branchShift s' (secondCoord y.1) with hJ
  have key : ∀ y : Complement n, gaugeFun n a b (true, s) y * (gaugeFun n a b (false, s') y)⁻¹ =
      a ^ J y * (b ^ ((n : ℤ) * J y))⁻¹ := fun y => by
    set d := branchShift s' (secondCoord y.1) - n * branchShift s (firstCoord y.1)
    have e1 : turn n y.1 + branchShift s (firstCoord y.1) = J y + 2 * d := by
      simp only [hJ, d]; ring
    have e2 : (n : ℤ) * turn n y.1 + branchShift s' (secondCoord y.1) =
        (n : ℤ) * J y + ((2 * n + 1 : ℕ) : ℤ) * d := by
      simp only [hJ, d]; push_cast; ring
    simp only [gaugeFun]
    rw [e1, e2, zpow_add, zpow_add, _root_.mul_inv_rev, mul_assoc, ← mul_assoc (a ^ (2 * d)),
      zpow_mul a 2 d, zpow_mul b ((2 * n + 1 : ℕ) : ℤ) d, zpow_natCast, zpow_ofNat, hab,
      mul_inv_cancel, one_mul]
  have hcont : ContinuousAt (fun y : Complement n => (-knotForm n y.1).arg + π -
      2 * branchAngle s' (secondCoord y.1) + (2 * n + 1) * branchAngle s (firstCoord y.1)) x :=
    (((continuousAt_arg (mem_inter_iff.1 ⟨hx.1, hx'.1⟩)).comp
      (f := fun y : Complement n => -knotForm n y.1)
        ((continuous_knotForm n).comp continuous_subtype_val).neg.continuousAt).add
          continuousAt_const |>.sub
      (((continuousAt_branchAngle hx'.2).comp (f := fun y : Complement n => secondCoord y.1)
        (continuous_secondCoord.comp continuous_subtype_val).continuousAt).const_mul 2)).add
      (((continuousAt_branchAngle hx.2).comp (f := fun y : Complement n => firstCoord y.1)
        (continuous_firstCoord.comp continuous_subtype_val).continuousAt).const_mul _)
  have hev := eventually_eq_of_continuousAt (f := J) hcont (by
    filter_upwards [(((isOpen_innerSet n).inter (isOpen_outerSet n)).preimage
      continuous_subtype_val).mem_nhds
        (show x ∈ Subtype.val ⁻¹' (innerSet n ∩ outerSet n) from ⟨hx.1, hx'.1⟩)] with y hy
    simp only [hJ, branchAngle]
    push_cast
    linear_combination -two_pi_mul_turn hy)
  filter_upwards [hev] with y hy
  rw [key, key, hy]

/-- The gauges of two elements with `a ^ 2 = b ^ (2n + 1)` on the complement of the knot. -/
def gauges (n : ℕ) (a b : H) (hab : a ^ 2 = b ^ (2 * n + 1)) :
    LocalGauges (Complement n) H (Bool × Bool) where
  baseSet := gaugeSet n
  isOpen_baseSet := by
    rintro ⟨_ | _, s⟩
    · exact ((isOpen_outerSet n).preimage continuous_subtype_val).inter
        ((isOpen_branchSet s).preimage (continuous_secondCoord.comp continuous_subtype_val))
    · exact ((isOpen_innerSet n).preimage continuous_subtype_val).inter
        ((isOpen_branchSet s).preimage (continuous_firstCoord.comp continuous_subtype_val))
  exists_mem x := by
    have hx : x.1 ∈ innerSet n ∪ outerSet n := by rw [innerSet_union_outerSet]; exact x.2
    rcases hx with h | h
    · obtain ⟨s, hs⟩ := exists_mem_branchSet (firstCoord_ne_zero h)
      exact ⟨(true, s), h, hs⟩
    · obtain ⟨s, hs⟩ := exists_mem_branchSet (secondCoord_ne_zero h)
      exact ⟨(false, s), h, hs⟩
  gauge := gaugeFun n a b
  eventually_eq := by
    rintro ⟨_ | _, s⟩ ⟨_ | _, s'⟩ x ⟨hx, hx'⟩
    · filter_upwards [eventually_branchShift_sub
        (continuous_secondCoord.comp continuous_subtype_val) hx.2 hx'.2] with y hy
      simp only [gaugeFun, ← zpow_neg, ← zpow_add]
      congr 1
      simp only [Function.comp_apply] at hy
      linear_combination hy
    · filter_upwards [eventually_gauge_mixed hab hx' hx] with y hy
      simpa using congrArg (·⁻¹) hy
    · exact eventually_gauge_mixed hab hx hx'
    · filter_upwards [eventually_branchShift_sub
        (continuous_firstCoord.comp continuous_subtype_val) hx.2 hx'.2] with y hy
      simp only [gaugeFun, ← zpow_neg, ← zpow_add]
      congr 1
      simp only [Function.comp_apply] at hy
      linear_combination hy

/-- The exponent of `a` at a point of the first torus with an angle `θ` of `z`. -/
def innerExponent (n : ℕ) (θ : ℝ) (x : SphereThree) : ℤ :=
  turn n x + round ((θ - (firstCoord x).arg) / (2 * π))

/-- The exponent of `b` at a point of the second torus with an angle `θ` of `w`. -/
def outerExponent (n : ℕ) (θ : ℝ) (x : SphereThree) : ℤ :=
  (n : ℤ) * turn n x + round ((θ - (secondCoord x).arg) / (2 * π))

/-- An angle of a number differs from the argument by whole turns. -/
lemma two_pi_mul_round {θ : ℝ} {z : ℂ} (h : Circle.exp θ = circlePart z) :
    2 * π * round ((θ - z.arg) / (2 * π)) = θ - z.arg := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [hm]
  have : (z.arg + m * (2 * π) - z.arg) / (2 * π) = (m : ℝ) := by
    field_simp
    ring
  rw [this, round_intCast]
  ring

variable {a b : H} (hab : a ^ 2 = b ^ (2 * n + 1))

/-- Along a path in the first torus the holonomy is a power of `a`. -/
theorem holonomy_inner {x y : innerSet n} (γ : Path x y) (L : C(I, ℝ))
    (hL : ∀ t, Circle.exp (L t) = innerAngle n (γ t)) :
    (gauges n a b hab).holonomy (.mk (γ.map (innerIncl n).continuous)) =
      a ^ (innerExponent n (L 1) y.1 - innerExponent n (L 0) x.1) := by
  let φ : I → H := fun t => a ^ innerExponent n (L t) (γ t).1
  have hφ : (gauges n a b hab).IsParallel (γ.map (innerIncl n).continuous) φ := by
    intro t
    obtain ⟨s, hs⟩ := exists_mem_branchSet (firstCoord_ne_zero (γ t).2)
    refine ⟨(true, s), ⟨(γ t).2, hs⟩, ?_⟩
    have hev := eventually_eq_of_continuousAt (x := t)
      (f := fun u => round ((L u - (firstCoord (γ u).1).arg) / (2 * π)) -
        branchShift s (firstCoord (γ u).1))
      (g := fun u => L u - branchAngle s (firstCoord (γ u).1))
      (L.continuous.continuousAt.sub ((continuousAt_branchAngle hs).comp
        (f := fun u => firstCoord (γ u).1)
        (continuous_firstCoord.comp (continuous_subtype_val.comp γ.continuous)).continuousAt))
      (Eventually.of_forall fun u => by
        push_cast
        rw [mul_sub, two_pi_mul_round (hL u), branchAngle]
        ring)
    filter_upwards [hev] with u hu
    show a ^ innerExponent n (L u) (γ u).1 * (gaugeFun n a b (true, s) (innerIncl n (γ u)))⁻¹ =
      a ^ innerExponent n (L t) (γ t).1 * (gaugeFun n a b (true, s) (innerIncl n (γ t)))⁻¹
    simp only [gaugeFun, innerExponent, innerIncl, ContinuousMap.coe_mk, ← zpow_neg, ← zpow_add]
    congr 1
    linear_combination hu
  have h := (gauges n a b hab).eq_mul_holonomy hφ
  simp only [φ, γ.source, γ.target] at h
  rw [← inv_mul_eq_iff_eq_mul.2 h, ← zpow_neg, ← zpow_add]
  congr 1
  ring

/-- Along a path in the second torus the holonomy is a power of `b`. -/
theorem holonomy_outer {x y : outerSet n} (γ : Path x y) (L : C(I, ℝ))
    (hL : ∀ t, Circle.exp (L t) = outerAngle n (γ t)) :
    (gauges n a b hab).holonomy (.mk (γ.map (outerIncl n).continuous)) =
      b ^ (outerExponent n (L 1) y.1 - outerExponent n (L 0) x.1) := by
  let φ : I → H := fun t => b ^ outerExponent n (L t) (γ t).1
  have hφ : (gauges n a b hab).IsParallel (γ.map (outerIncl n).continuous) φ := by
    intro t
    obtain ⟨s, hs⟩ := exists_mem_branchSet (secondCoord_ne_zero (γ t).2)
    refine ⟨(false, s), ⟨(γ t).2, hs⟩, ?_⟩
    have hev := eventually_eq_of_continuousAt (x := t)
      (f := fun u => round ((L u - (secondCoord (γ u).1).arg) / (2 * π)) -
        branchShift s (secondCoord (γ u).1))
      (g := fun u => L u - branchAngle s (secondCoord (γ u).1))
      (L.continuous.continuousAt.sub ((continuousAt_branchAngle hs).comp
        (f := fun u => secondCoord (γ u).1)
        (continuous_secondCoord.comp (continuous_subtype_val.comp γ.continuous)).continuousAt))
      (Eventually.of_forall fun u => by
        push_cast
        rw [mul_sub, two_pi_mul_round (hL u), branchAngle]
        ring)
    filter_upwards [hev] with u hu
    show b ^ outerExponent n (L u) (γ u).1 * (gaugeFun n a b (false, s) (outerIncl n (γ u)))⁻¹ =
      b ^ outerExponent n (L t) (γ t).1 * (gaugeFun n a b (false, s) (outerIncl n (γ t)))⁻¹
    simp only [gaugeFun, outerExponent, outerIncl, ContinuousMap.coe_mk, ← zpow_neg, ← zpow_add]
    congr 1
    linear_combination hu
  have h := (gauges n a b hab).eq_mul_holonomy hφ
  simp only [φ, γ.source, γ.target] at h
  rw [← inv_mul_eq_iff_eq_mul.2 h, ← zpow_neg, ← zpow_add]
  congr 1
  ring

/-- An angle followed along a loop gains a whole number of turns. -/
lemma exists_turns {f : I → Circle} (L : C(I, ℝ)) (hL : ∀ t, Circle.exp (L t) = f t)
    (h : f 1 = f 0) : ∃ k : ℤ, L 1 - L 0 = 2 * π * k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (((hL 1).trans h).trans (hL 0).symm)
  exact ⟨k, by rw [hk]; ring⟩

/-- Rounding commutes with adding whole turns. -/
lemma round_turns (c d e : ℝ) (k : ℤ) (hd : d = c + 2 * π * k) :
    round ((d - e) / (2 * π)) - round ((c - e) / (2 * π)) = k := by
  rw [show (d - e) / (2 * π) = (c - e) / (2 * π) + k by rw [hd]; field_simp; ring,
    round_add_intCast]
  ring

/-- On a loop in the first torus the monodromy is `a` to the number of turns. -/
theorem monodromy_inner {x : innerSet n} (g : FundamentalGroup (innerSet n) x) :
    (gauges n a b hab).monodromyHom (innerIncl n x)
        (.op (FundamentalGroup.map (innerIncl n) x g)) =
      a ^ (innerDegree x g).toAdd := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
  let c : C(I, Circle) := (innerAngle n).comp γ.toContinuousMap
  obtain ⟨L, hL, -⟩ := (⟨Circle.isCoveringMap_exp.liftPath c (firstCoord x.1).arg
      (by simp [c, innerAngle, circlePart]),
    Circle.isCoveringMap_exp.liftPath_lifts _ _ _, Circle.isCoveringMap_exp.liftPath_zero _ _ _⟩ :
    ∃ L : C(I, ℝ), Circle.exp ∘ L = c ∧ L 0 = (firstCoord x.1).arg)
  have hL' : ∀ t, Circle.exp (L t) = innerAngle n (γ t) := congrFun hL
  obtain ⟨k, hk⟩ := exists_turns L hL' (by simp)
  show (gauges n a b hab).holonomy (.mk (γ.map (innerIncl n).continuous)) = _
  rw [holonomy_inner hab γ L hL',
    show innerDegree x (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd k from
      circleDegreeHom_of_lift _ L hL' hk, toAdd_ofAdd, innerExponent, innerExponent]
  congr 1
  linear_combination round_turns (L 0) (L 1) (firstCoord x.1).arg k (by linear_combination hk)

/-- On a loop in the second torus the monodromy is `b` to the number of turns. -/
theorem monodromy_outer {x : outerSet n} (g : FundamentalGroup (outerSet n) x) :
    (gauges n a b hab).monodromyHom (outerIncl n x)
        (.op (FundamentalGroup.map (outerIncl n) x g)) =
      b ^ (outerDegree x g).toAdd := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
  let c : C(I, Circle) := (outerAngle n).comp γ.toContinuousMap
  obtain ⟨L, hL, -⟩ := (⟨Circle.isCoveringMap_exp.liftPath c (secondCoord x.1).arg
      (by simp [c, outerAngle, circlePart]),
    Circle.isCoveringMap_exp.liftPath_lifts _ _ _, Circle.isCoveringMap_exp.liftPath_zero _ _ _⟩ :
    ∃ L : C(I, ℝ), Circle.exp ∘ L = c ∧ L 0 = (secondCoord x.1).arg)
  have hL' : ∀ t, Circle.exp (L t) = outerAngle n (γ t) := congrFun hL
  obtain ⟨k, hk⟩ := exists_turns L hL' (by simp)
  show (gauges n a b hab).holonomy (.mk (γ.map (outerIncl n).continuous)) = _
  rw [holonomy_outer hab γ L hL',
    show outerDegree x (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd k from
      circleDegreeHom_of_lift _ L hL' hk, toAdd_ofAdd, outerExponent, outerExponent]
  congr 1
  linear_combination round_turns (L 0) (L 1) (secondCoord x.1).arg k (by linear_combination hk)

end Canon.TwoStrandTorusKnot
