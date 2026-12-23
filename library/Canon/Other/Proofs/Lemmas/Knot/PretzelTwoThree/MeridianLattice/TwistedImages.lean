import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelImages
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.TwistLattice

/-!
# The evenly twisted loops on the level

The loop around the left and the middle point, straightened, is isotopic to a circle about
`(0, -8/5)` that holds the origin. In polar coordinates this is a graph over the angle along the
inner circle that passes once round it between the sides. A full twist of the band shears it along
the inner circle.

## Main definitions

* `Canon.PretzelTwoThree.pairGraph`: the graph.

## Main results

* `Canon.PretzelTwoThree.levelHom_twistedLoop_two_mul`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (planeManifoldOrientation)
open Skein.FourPuncturedSphere (markedPlane ellipsePoint contDiff_ellipsePoint periodic_ellipsePoint
  ellipsePoint_injective deriv_ellipsePoint_ne ellipsePoint_round pairLoop twistedLoop twistMap)
open Canon.PlatModel (IsPlaneLoop skein_eq_of_planeFamily twistFun twistCutoff planeTwist)

lemma injective_fderiv_twistFun (c : ℝ × ℝ) (k : ℤ) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (twistFun c k) p) := by
  have h := Canon.PlatModel.det_fderiv_planeTwist_pos c k p
  exact (LinearMap.equivOfDetNeZero _ h.ne').injective

/-- A full twist about the origin fixes the three points. -/
lemma twistFun_mem (m : ℤ) {p : ℝ × ℝ} (hp : p ∈ polarPlane) :
    twistFun (0, 0) (2 * m) p ∈ polarPlane := by
  have hi := (planeTwist ((0 : ℝ), (0 : ℝ)) (2 * m)).injective
  obtain ⟨h₀, h₁, h₂⟩ := mem_polarPlane.1 hp
  have e₀ : twistFun (0, 0) (2 * m) (0, 0) = (0, 0) := by simp [twistFun]
  have e₁ : twistFun (0, 0) (2 * m) (0, 1) = (0, 1) := by
    have : twistCutoff (((0 : ℝ) - 0) ^ 2 + ((1 : ℝ) - 0) ^ 2) = 1 :=
      smoothTransition.one_of_one_le (by norm_num)
    have e : ((2 * m : ℤ) : ℝ) * π = m * (2 * π) := by push_cast; ring
    simp only [twistFun, this, mul_one, e]
    rw [cos_int_mul_two_pi, show sin ((m : ℝ) * (2 * π)) = 0 by
      rw [show (m : ℝ) * (2 * π) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, sin_int_mul_pi]]
    simp
  have e₂ : twistFun (0, 0) (2 * m) (0, -3) = (0, -3) :=
    Canon.PlatModel.planeTwist_of_two_le (c := ((0 : ℝ), (0 : ℝ))) (2 * m) (by norm_num)
  exact mem_polarPlane.2 ⟨fun e => h₀ (hi (e.trans e₀.symm)), fun e => h₁ (hi (e.trans e₁.symm)),
    fun e => h₂ (hi (e.trans e₂.symm))⟩

/-- From the loop around the two points to an ellipse that holds the bands. -/
def pairEllipse (s : ℝ) : ℝ → ℝ × ℝ :=
  ellipsePoint (-1 + s, -1 - 2 * s) (8 / 5 + 12 / 5 * s, 0) (0, 8 / 5 + 9 / 4 * s)

lemma isPlaneLoop_pairEllipse {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop centredPlane (pairEllipse s) := by
  obtain ⟨h0, h1⟩ := hs
  refine isPlaneLoop_ellipse (by nlinarith) fun t => ?_
  have e := ellipsePoint_axes (-1 + s) (-1 - 2 * s) (8 / 5 + 12 / 5 * s) (8 / 5 + 9 / 4 * s) t
  generalize hq : ellipsePoint (-1 + s, -1 - 2 * s) (8 / 5 + 12 / 5 * s, 0)
    (0, 8 / 5 + 9 / 4 * s) t = q at e
  refine mem_centredPlane.2 ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
    simp only at e
  · have hx : (-2 - (-1 + s)) ^ 2 ≤ (25 / 64) * (8 / 5 + 12 / 5 * s) ^ 2 := by nlinarith
    have hy : (-1 - (-1 - 2 * s)) ^ 2 ≤ (3 / 10) * (8 / 5 + 9 / 4 * s) ^ 2 := by nlinarith
    have ha : (0 : ℝ) < (8 / 5 + 12 / 5 * s) ^ 2 := by positivity
    have hb : (0 : ℝ) < (8 / 5 + 9 / 4 * s) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hx hb.le, mul_le_mul_of_nonneg_left hy ha.le,
      mul_pos ha hb]
  · have hx : (0 - (-1 + s)) ^ 2 ≤ (25 / 64) * (8 / 5 + 12 / 5 * s) ^ 2 := by nlinarith
    have hy : (-1 - (-1 - 2 * s)) ^ 2 ≤ (3 / 10) * (8 / 5 + 9 / 4 * s) ^ 2 := by nlinarith
    have ha : (0 : ℝ) < (8 / 5 + 12 / 5 * s) ^ 2 := by positivity
    have hb : (0 : ℝ) < (8 / 5 + 9 / 4 * s) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hx hb.le, mul_le_mul_of_nonneg_left hy ha.le,
      mul_pos ha hb]
  · have hy : (8 / 5 + 9 / 4 * s) ^ 2 < (1 - (-1 - 2 * s)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have ha : (0 : ℝ) < (8 / 5 + 12 / 5 * s) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hy ha, mul_nonneg (sq_nonneg (8 / 5 + 9 / 4 * s))
      (sq_nonneg (0 - (-1 + s)))]

lemma straighten_pairEllipse_one (t : ℝ) :
    straighten (1, 1) (pairEllipse 1 t) = pairEllipse 1 t := by
  have e := ellipsePoint_axes 0 (-3) 4 (77 / 20) t
  have hw : pairEllipse 1 = ellipsePoint (0, -3) (4, 0) (0, 77 / 20) := by norm_num [pairEllipse]
  rw [hw]
  generalize ellipsePoint ((0 : ℝ), (-3 : ℝ)) (4, 0) (0, 77 / 20) t = q at e ⊢
  simp only [sub_zero] at e
  refine straighten_of_far _ ?_ ?_ ?_ <;> by_contra! h <;> obtain ⟨h₁, h₂, h₃⟩ := h
  · nlinarith
  · have ha : -(1 / 20) < q.1 + 2 := by nlinarith
    have hx : q.1 ^ 2 ≤ (41 / 20) ^ 2 := by nlinarith
    nlinarith
  · nlinarith

/-- From the fixed ellipse to the circle. -/
def roundingPair (s : ℝ) : ℝ → ℝ × ℝ :=
  ellipsePoint (0, -3 + 7 / 5 * s) (4 - 21 / 10 * s, 0) (0, 77 / 20 - 39 / 20 * s)

lemma isPlaneLoop_roundingPair {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPlaneLoop polarPlane (roundingPair s) := by
  obtain ⟨h0, h1⟩ := hs
  refine isPlaneLoop_ellipse (by nlinarith) fun t => ?_
  have e := ellipsePoint_axes 0 (-3 + 7 / 5 * s) (4 - 21 / 10 * s) (77 / 20 - 39 / 20 * s) t
  generalize hq : ellipsePoint (0, -3 + 7 / 5 * s) (4 - 21 / 10 * s, 0)
    (0, 77 / 20 - 39 / 20 * s) t = q at e
  have ha : (4 - 21 / 10 * s) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have key : ∀ y : ℝ, (y - (-3 + 7 / 5 * s)) ^ 2 ≠ (77 / 20 - 39 / 20 * s) ^ 2 →
      q ≠ (0, y) := fun y hy h => by
    subst h
    exact hy (mul_left_cancel₀ ha (by linear_combination e))
  exact mem_polarPlane.2 ⟨key 0 (by nlinarith), key 1 (by nlinarith), key (-3) (by nlinarith)⟩

/-- The radius of the circle about `(0, -8/5)` at the polar angle `-u`, seen from the origin. -/
def pairRadius (u : ℝ) : ℝ :=
  8 / 5 * sin (2 * π * u) + √(361 / 100 - 64 / 25 * cos (2 * π * u) ^ 2)

lemma pairRadius_pos (u : ℝ) : 0 < pairRadius u := by
  have h1 := sin_sq_add_cos_sq (2 * π * u)
  have : |8 / 5 * sin (2 * π * u)| < √(361 / 100 - 64 / 25 * cos (2 * π * u) ^ 2) := by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  rw [pairRadius]
  linarith [neg_abs_le (8 / 5 * sin (2 * π * u))]

lemma contDiff_pairRadius : ContDiff ℝ ∞ pairRadius := by
  unfold pairRadius
  refine (contDiff_const.mul (by fun_prop)).add (ContDiff.sqrt (by fun_prop) fun u => ?_)
  nlinarith [cos_sq_le_one (2 * π * u)]

lemma pairRadius_add_one (u : ℝ) : pairRadius (u + 1) = pairRadius u := by
  simp [pairRadius, mul_add]

/-- The circle as a graph over the angle along the inner circle. -/
def pairGraph (u : ℝ) : ℝ := radialAngle (pairRadius u ^ 2)

lemma pairGraph_mem (u : ℝ) : pairGraph u ∈ Ioo (0 : ℝ) 1 :=
  radialAngle_mem (pow_pos (pairRadius_pos u) 2)

lemma contDiff_pairGraph : ContDiff ℝ ∞ pairGraph :=
  contDiff_iff_contDiffAt.2 fun u => ContDiffAt.comp (g := radialAngle)
    (f := fun u => pairRadius u ^ 2) u (contDiffAt_radialAngle (sq_nonneg _))
    (contDiff_pairRadius.pow 2).contDiffAt

lemma pairRadius_quarter : pairRadius (1 / 4) = 7 / 2 := by
  rw [pairRadius, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two, cos_pi_div_two]
  rw [show (361 / 100 - 64 / 25 * 0 ^ 2 : ℝ) = (19 / 10) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

lemma pairRadius_three_quarters : pairRadius (3 / 4) = 3 / 10 := by
  rw [pairRadius, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, cos_add_pi, sin_pi_div_two,
    cos_pi_div_two]
  rw [show (361 / 100 - 64 / 25 * (-0) ^ 2 : ℝ) = (19 / 10) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  norm_num

theorem isCrossGraph_pairGraph : IsCrossGraph (-1) 0 pairGraph where
  smooth := contDiff_pairGraph
  periodic u := by simp only [pairGraph, pairRadius_add_one]
  threeQuarters := by
    rw [pairGraph, pairRadius_three_quarters]; norm_num [radialAngle]
  quarter := by
    rw [pairGraph, pairRadius_quarter]; norm_num [radialAngle]

/-- The point of the circle at the polar angle `-u`. -/
def pairPolar (u : ℝ) : ℝ × ℝ :=
  (pairRadius u * cos (2 * π * -u), pairRadius u * sin (2 * π * -u))

lemma range_roundingPair_one : range (roundingPair 1) = range pairPolar := by
  have hcirc : roundingPair 1 = ellipsePoint (0, -(8 / 5)) (19 / 10, 0) (0, 19 / 10) := by
    norm_num [roundingPair]
  rw [hcirc]
  have hsq : ∀ u, (pairRadius u - 8 / 5 * sin (2 * π * u)) ^ 2 =
      361 / 100 - 64 / 25 * cos (2 * π * u) ^ 2 := fun u => by
    rw [pairRadius, add_sub_cancel_left, sq_sqrt (by nlinarith [cos_sq_le_one (2 * π * u)])]
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    have e := ellipsePoint_round (0, -(8 / 5 : ℝ)) (19 / 10) t
    generalize ellipsePoint ((0 : ℝ), -(8 / 5 : ℝ)) (19 / 10, 0) (0, 19 / 10) t = q at e ⊢
    simp only at e
    set r := √(q.1 ^ 2 + q.2 ^ 2)
    have hr : r ^ 2 = q.1 ^ 2 + q.2 ^ 2 := sq_sqrt (by positivity)
    have hr0 : 0 < r := sqrt_pos.2 (by nlinarith)
    obtain ⟨φ, hsn, hcn⟩ := Skein.Closure.exists_sn_cn (S := -q.2 / r) (C := q.1 / r)
      (by field_simp; linarith)
    rw [Skein.Closure.sn] at hsn
    rw [Skein.Closure.cn] at hcn
    refine ⟨φ, ?_⟩
    have h := hsq φ
    have hc2 := sin_sq_add_cos_sq (2 * π * φ)
    rw [hsn, hcn] at h hc2
    have hq : (r - 8 / 5 * (-q.2 / r)) ^ 2 = (pairRadius φ - 8 / 5 * (-q.2 / r)) ^ 2 := by
      rw [h]; field_simp; nlinarith
    have hroot : r = pairRadius φ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hq with h' | h'
      · linarith
      · have hp := pairRadius_pos φ
        have : r + pairRadius φ = 16 / 5 * (-q.2 / r) := by linarith
        field_simp at this
        nlinarith [mul_pos hp hr0]
    simp only [pairPolar, mul_neg, cos_neg, sin_neg, hsn, hcn, ← hroot]
    exact Prod.ext (by simp only; field_simp) (by simp only; field_simp)
  · rintro ⟨u, rfl⟩
    obtain ⟨t, hsn, hcn⟩ := Skein.Closure.exists_sn_cn
      (S := ((pairPolar u).2 + 8 / 5) / (19 / 10)) (C := (pairPolar u).1 / (19 / 10)) (by
        have h := hsq u
        simp only [pairPolar, mul_neg, cos_neg, sin_neg]
        have hc2 := sin_sq_add_cos_sq (2 * π * u)
        linear_combination (100 / 361 : ℝ) * h + (pairRadius u ^ 2 - 64 / 25) * (100 / 361) * hc2)
    rw [Skein.Closure.sn] at hsn
    rw [Skein.Closure.cn] at hcn
    exact ⟨t, by simp [ellipsePoint, hsn, hcn]⟩

/-- On the way from the sheared graph to the twisted circle the turn changes by this much. -/
def twistShift (m : ℤ) (s u : ℝ) : ℝ :=
  m * (s * twistCutoff (pairRadius u ^ 2) + (1 - s) * shortBump (pairGraph u))

lemma radialAngle_eq_quarter {r : ℝ} (hr : 0 ≤ r) (h : radialAngle r = 1 / 4) : r = 1 :=
  radialAngle_injective hr zero_le_one (h.trans (by norm_num [radialAngle]))

lemma radialAngle_eq_three_quarters {r : ℝ} (hr : 0 ≤ r) (h : radialAngle r = 3 / 4) : r = 9 :=
  radialAngle_injective hr (by norm_num) (h.trans (by norm_num [radialAngle]))

lemma contDiff_twistShift (m : ℤ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => twistShift m x.1 x.2 := by
  have hc : ContDiff ℝ ∞ twistCutoff :=
    smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  exact contDiff_const.mul ((contDiff_fst.mul ((hc.comp (contDiff_pairRadius.pow 2)).comp
    contDiff_snd)).add ((contDiff_const.sub contDiff_fst).mul
      ((contDiff_shortBump.comp contDiff_pairGraph).comp contDiff_snd)))

lemma isLevelLoop_twistShift (m : ℤ) (s : ℝ) :
    IsLevelLoop fun u => (u - twistShift m s u, pairGraph u) := by
  have hper := isCrossGraph_pairGraph.periodic
  have hsm : ContDiff ℝ ∞ fun u => twistShift m s u :=
    (contDiff_twistShift m).comp (contDiff_const.prodMk contDiff_id)
  have hP : ∀ u, twistShift m s (u + 1) = twistShift m s u := fun u => by
    simp only [twistShift, pairRadius_add_one, hper u]
  refine ⟨(contDiff_id.sub hsm).prodMk contDiff_pairGraph,
    ⟨1, 0, fun u => Prod.ext (by simp [hP]; ring) (by simp [hper u])⟩,
    fun a b ⟨k, l, e⟩ => ⟨-k, ?_⟩, fun u e => ?_, fun u k l => ?_⟩
  · simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    have hl : l = 0 := by
      have p : (-1 : ℤ) < l := by
        exact_mod_cast (show (-1 : ℝ) < l by linarith [(pairGraph_mem a).1, (pairGraph_mem b).2])
      have q : l < 1 := by
        exact_mod_cast (show (l : ℝ) < 1 by linarith [(pairGraph_mem a).2, (pairGraph_mem b).1])
      omega
    rw [hl, Int.cast_zero, add_zero] at e₂
    have hσ : twistShift m s a = twistShift m s b := by
      simp only [twistShift, radialAngle_injective (sq_nonneg _) (sq_nonneg _) e₂,
        show pairGraph a = pairGraph b from e₂]
    push_cast
    linarith
  · have hR : HasDerivAt (fun u => pairRadius u ^ 2) (deriv (fun u => pairRadius u ^ 2) u) u :=
      ((contDiff_pairRadius.pow 2).differentiable (by simp) u).hasDerivAt
    have hG : HasDerivAt pairGraph _ u :=
      (hasDerivAt_radialAngle (sq_nonneg (pairRadius u))).comp u hR
    have hc : ContDiff ℝ ∞ twistCutoff :=
      smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
    have hC := (hc.differentiable (by simp) (pairRadius u ^ 2)).hasDerivAt
    have hS : HasDerivAt (fun u => twistShift m s u) _ u :=
      (((show HasDerivAt (fun u => twistCutoff (pairRadius u ^ 2)) _ u from
        HasDerivAt.comp (h₂ := twistCutoff) (h := fun u => pairRadius u ^ 2)
          u hC hR).const_mul s).add
        (((contDiff_shortBump.differentiable (by simp) _).hasDerivAt.comp u hG).const_mul
          (1 - s))).const_mul (m : ℝ)
    have hd : HasDerivAt (fun u => (u - twistShift m s u, pairGraph u)) _ u :=
      ((hasDerivAt_id' u).sub hS).prodMk hG
    rw [hd.deriv, Prod.mk_eq_zero] at e
    have h0 : deriv (fun u => pairRadius u ^ 2) u = 0 :=
      (mul_eq_zero.1 e.2).resolve_left (by positivity)
    simp [h0] at e
  · have hu : ∀ {x w : ℝ}, x - twistShift m s u = w + k → twistShift m s u = 0 ∨
        twistShift m s u = m → ∃ j : ℤ, x = w + j := fun {x w} e h => h.elim
      (fun h => ⟨k, by linarith⟩) fun h => ⟨k + m, by push_cast; linarith⟩
    constructor <;> intro e <;> simp only [Prod.mk.injEq] at e
    · obtain rfl : l = 0 := by
        have p : (-1 : ℤ) < l := by
          exact_mod_cast (show (-1 : ℝ) < l by linarith [(pairGraph_mem u).1])
        have q : l < 1 := by
          exact_mod_cast (show (l : ℝ) < 1 by linarith [(pairGraph_mem u).2])
        omega
      rw [Int.cast_zero, add_zero] at e
      have hσ : twistShift m s u = m := by
        rw [twistShift, radialAngle_eq_quarter (sq_nonneg _) e.2, e.2, shortBump_quarter,
          show twistCutoff 1 = 1 from smoothTransition.one_of_one_le (by norm_num)]
        ring
      obtain ⟨j, hj⟩ := hu e.1 (.inr hσ)
      have h2 := e.2
      rw [hj, isCrossGraph_pairGraph.apply_add_int, pairGraph, pairRadius_three_quarters] at h2
      norm_num [radialAngle] at h2
    · obtain rfl : l = 0 := by
        have p : (-1 : ℤ) < l := by
          exact_mod_cast (show (-1 : ℝ) < l by linarith [(pairGraph_mem u).1])
        have q : l < 1 := by
          exact_mod_cast (show (l : ℝ) < 1 by linarith [(pairGraph_mem u).2])
        omega
      rw [Int.cast_zero, add_zero] at e
      have hσ : twistShift m s u = 0 := by
        rw [twistShift, radialAngle_eq_three_quarters (sq_nonneg _) e.2, e.2,
          shortBump_three_quarters,
          show twistCutoff 9 = 0 from smoothTransition.zero_of_nonpos (by norm_num)]
        ring
      obtain ⟨j, hj⟩ := hu e.1 (.inl hσ)
      have h2 := e.2
      rw [hj, isCrossGraph_pairGraph.apply_add_int, pairGraph, pairRadius_quarter] at h2
      norm_num [radialAngle] at h2

lemma levelMove_twistShift (m : ℤ) :
    LevelMove ∅ (fun u => alongShear ((-m : ℤ) : ℝ) (u, pairGraph u))
      fun u => (u - twistShift m 1 u, pairGraph u) :=
  ⟨fun x => (x.2 - twistShift m x.1 x.2, pairGraph x.2),
    (contDiff_snd.sub (contDiff_twistShift m)).prodMk (contDiff_pairGraph.comp contDiff_snd),
    fun s _ => isLevelLoop_twistShift m s, fun _ _ _ h => h.elim,
    fun u => by simp [twistShift, alongShear, sub_eq_add_neg], fun _ => rfl⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- An evenly twisted loop is a graph over the angle along the inner circle, sheared along it. -/
theorem levelHom_twistedLoop_two_mul (m : ℤ) :
    levelHom R A (twistedLoop R A (2 * m)) =
      (isCrossGraph_pairGraph.isLevelLoop.map
        (isSideShear_alongShear (-m))).curve.skein levelOrientation R A := by
  set T := twistFun ((0 : ℝ), (0 : ℝ)) (2 * m) with hT
  have hTs : ContDiff ℝ ∞ T := Canon.PlatModel.contDiff_twistFun _ _
  have hTl : ∀ {f}, IsPlaneLoop polarPlane f → IsPlaneLoop polarPlane fun t => T (f t) :=
    fun h => isPlaneLoop_comp hTs (planeTwist ((0 : ℝ), (0 : ℝ)) (2 * m)).injective
      (injective_fderiv_twistFun _ _) (fun _ => twistFun_mem m) h
  -- the twisted loop as a curve
  let γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane :=
    (isPlaneLoop_comp (U := markedPlane) (W := markedPlane)
      (g := planeTwist (Skein.FourPuncturedSphere.centre 1) (2 * m))
      (planeTwist _ _).contMDiff.contDiff (planeTwist _ _).injective
      (injective_fderiv_twistFun _ _)
      (fun _ => Skein.FourPuncturedSphere.planeTwist_mem 1 _)
      (Canon.PlatModel.isPlaneLoop_coe (pairLoop 0))).curve
  have hγ : twistedLoop R A (2 * m) = γ.skein Skein.FourPuncturedSphere.orientation R A :=
    Canon.PlatModel.map_skein_eq R A _ _ _ (pairLoop 0) γ rfl
  have h0 := hTl (isPlaneLoop_straighten (isPlaneLoop_pairEllipse ⟨le_rfl, zero_le_one⟩))
  have h1 := hTl (isPlaneLoop_straighten (isPlaneLoop_pairEllipse ⟨zero_le_one, le_rfl⟩))
  have h2 := hTl (isPlaneLoop_roundingPair ⟨zero_le_one, le_rfl⟩)
  rw [hγ, levelHom, AlgHom.comp_apply, straightenHom_skein _ h0
    (congrArg range (funext fun t => ?_)),
    show h0.curve.skein (planeManifoldOrientation.restrict polarPlane) R A =
        h1.curve.skein (planeManifoldOrientation.restrict polarPlane) R A from
      skein_eq_of_planeFamily _ R A (fun s t => T (straighten (1, 1) (pairEllipse s t)))
        (hTs.comp ((contDiff_straighten_apply _).comp
          (by unfold pairEllipse ellipsePoint; fun_prop)))
        (fun s hs => hTl (isPlaneLoop_straighten (isPlaneLoop_pairEllipse hs))) rfl rfl,
    skein_eq_of_planeFamily (γ := h1.curve) (δ := h2.curve) _ R A (fun s t => T (roundingPair s t))
      (hTs.comp (by unfold roundingPair ellipsePoint; fun_prop))
      (fun s hs => hTl (isPlaneLoop_roundingPair hs)) (congrArg range (funext fun t => ?_)) rfl]
  · rw [polarHom_skein h2 (isLevelLoop_twistShift m 1) ?_]
    · exact (skein_curve_eq_of_levelMove (levelMove_twistShift m) _ _).symm
    · have hp : ∀ u, polarTorus (T (pairPolar u)) =
          levelPoint (u - twistShift m 1 u, pairGraph u) := fun u => by
        have hsq : (pairPolar u).1 ^ 2 + (pairPolar u).2 ^ 2 = pairRadius u ^ 2 := by
          simp only [pairPolar]
          linear_combination pairRadius u ^ 2 * sin_sq_add_cos_sq (2 * π * -u)
        have hne : pairPolar u ≠ (0, 0) := fun h => by
          rw [h] at hsq
          exact (pow_pos (pairRadius_pos u) 2).ne (by simpa using hsq)
        rw [hT, polarTorus_twistFun m hne, hsq]
        obtain ⟨k, l, e⟩ := levelPoint_eq_iff.1
          ((polarTorus_circlePoint (pairRadius_pos u) (-u)).trans (by rw [neg_neg]; rfl) :
            levelPoint (polarAngles (pairPolar u)) = levelPoint (u, pairGraph u))
        refine levelPoint_eq_iff.2 ⟨k, l, ?_⟩
        simp only [pairPolar] at e ⊢
        rw [e]
        simp [twistShift, Prod.ext_iff]
        ring
      have hr : (range fun t => polarTorus (T (roundingPair 1 t))) =
          range fun u => polarTorus (T (pairPolar u)) := by
        have h := congrArg (fun S => (fun q => polarTorus (T q)) '' S) range_roundingPair_one
        simp only [← range_comp] at h
        exact h
      rw [hr]
      simp only [hp]
  · show T (straighten (1, 1) (pairEllipse 1 t)) = T (roundingPair 0 t)
    rw [straighten_pairEllipse_one]
    norm_num [pairEllipse, roundingPair]
  · show straighten (1, 1) (planeTwist _ (2 * m) (pairLoop 0 t : ℝ × ℝ) - (1, 0)) =
      T (straighten (1, 1) (pairEllipse 0 t))
    rw [hT, ← straighten_twistFun ⟨zero_le_one, le_rfl⟩]
    congr 1
    have e : pairEllipse 0 t = (pairLoop 0 t : ℝ × ℝ) - (1, 0) := by
      show _ = ellipsePoint (Skein.FourPuncturedSphere.centre 0) _ _ t - (1, 0)
      simp [pairEllipse, ellipsePoint, Skein.FourPuncturedSphere.centre, Prod.ext_iff]
      ring
    rw [e]
    simp [Canon.PlatModel.planeTwist_apply, twistFun, Skein.FourPuncturedSphere.centre]

end Canon.PretzelTwoThree

end
