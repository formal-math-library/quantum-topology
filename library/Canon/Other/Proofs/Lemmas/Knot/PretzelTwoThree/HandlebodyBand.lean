import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.HandlebodyShear

/-!
# The points that the push carries onto the model knot

The push towards the inner circle moves along the straightened sides, so off the outer circle it
carries a point onto the model knot only if the point is on the knot already or lies outside the
bottom arc, in its band: at the angles of a point of the arc and farther from the inner circle.

## Main definitions

* `Canon.PretzelTwoThree.capAngle`, `Canon.PretzelTwoThree.capPair`
* `Canon.PretzelTwoThree.capBand`

## Main results

* `Canon.PretzelTwoThree.pushMap_notMem`
* `Canon.PretzelTwoThree.isClosed_capBand`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology
open Canon.Skein (unitLoop unitLoop_eq norm_unitLoop contDiff_unitLoop exists_int_of_unitLoop_eq
  exists_unitLoop_eq)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℤ}

lemma levelShear_levelShearInv (θ : ℝ) (x : ℝ × ℝ) :
    levelShear n θ (levelShearInv n θ x) = x := by
  simp [levelShearInv, levelShear, alongShear, aroundShear]

lemma unitLoop_add_int (a : ℝ) (k : ℤ) : unitLoop (a + k) = unitLoop a := by
  rw [unitLoop_add, unitLoop_eq (k : ℝ),
    show ((2 * π * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * π * Complex.I) by
      push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma torusPair_add_int (x : ℝ × ℝ) (k l : ℤ) (r : ℝ) :
    torusPair (x + ((k : ℝ), (l : ℝ))) r = torusPair x r := by
  simp [torusPair, unitLoop_add_int]

lemma exists_int_of_torusPair_eq {x y : ℝ × ℝ} {r s : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (h : torusPair x r = torusPair y s) :
    r = s ∧ ∃ k l : ℤ, x = y + ((k : ℝ), (l : ℝ)) := by
  have h2 := congrArg (fun z : ℂ × ℂ => ‖z.2‖) h
  simp only [torusPair, norm_mul, Complex.norm_real, norm_unitLoop, mul_one,
    Real.norm_of_nonneg hr.1.le, Real.norm_of_nonneg hs.1.le] at h2
  subst h2
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hq : (√(1 - r ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrt_pos.2 (by nlinarith [hr.1, hr.2])).ne'
  obtain ⟨k, hk⟩ := exists_int_of_unitLoop_eq (mul_left_cancel₀ hq h1).symm
  obtain ⟨l, hl⟩ := exists_int_of_unitLoop_eq
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') h2).symm
  exact ⟨rfl, k, l, Prod.ext hk hl⟩

/-- Every pair on the unit sphere is a pair of a torus. -/
lemma exists_torusPair_eq {z : ℂ × ℂ} (hS : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1) :
    ∃ x : ℝ × ℝ, torusPair x ‖z.2‖ = z := by
  have h : ∀ w : ℂ, ∃ t, (‖w‖ : ℂ) * unitLoop t = w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp⟩
    have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    obtain ⟨t, ht⟩ := exists_unitLoop_eq (w := (‖w‖ : ℂ)⁻¹ * w)
      (by simp [norm_ne_zero_iff.2 hw])
    exact ⟨t, by rw [ht, mul_inv_cancel_left₀ hn]⟩
  obtain ⟨a, ha⟩ := h z.1
  obtain ⟨b, hb⟩ := h z.2
  refine ⟨(a, b), Prod.ext ?_ hb⟩
  show (√(1 - ‖z.2‖ ^ 2) : ℂ) * unitLoop a = z.1
  rwa [show 1 - ‖z.2‖ ^ 2 = ‖z.1‖ ^ 2 by linarith, sqrt_sq (norm_nonneg _)]

lemma mem_image_modelKnot_iff {p : E} : p ∈ (modelKnot n).1.image ↔
    ∃ φ ∈ Ico (0 : ℝ) 1, spacePair p = pairCoord (modelVector n φ) := by
  have hc : ∀ t, spacePair (modelCurve n t) = pairCoord (modelVector n (Int.fract t)) := fun t => by
    rw [spacePair, modelCurve, toSphereThree_ofSphereThree (modelPoint_ne_northPole n t)]
    rfl
  rw [image_modelKnot]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hc t⟩
  · rintro ⟨φ, hφ, h⟩
    refine ⟨φ, ?_⟩
    rw [← pairPoint_spacePair (modelCurve n φ), hc, Int.fract_eq_self.2 hφ, ← h,
      pairPoint_spacePair]

lemma pairCoord_modelVector (φ : ℝ) : pairCoord (modelVector n φ) =
    torusPair (longAngle n φ, shortAngle φ) (knotRadius φ) :=
  pairCoord_torusVector _ _ _

lemma modelKnot_image_subset_spaceDomain :
    (modelKnot n).1.image ⊆ (spaceDomain : Set E) := fun p hp => by
  obtain ⟨φ, -, h⟩ := mem_image_modelKnot_iff.1 hp
  show (spacePair p).1 ≠ 0
  rw [h, pairCoord_modelVector]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (sqrt_one_sub_knotRadius_pos φ).ne')
    (by rw [← norm_ne_zero_iff, norm_unitLoop]; norm_num)

/-! ### The bottom arc -/

/-- The angle from the middle of the bottom arc at the time `θ`. -/
def capAngle (θ : ℝ) : ℝ := (1 - 2 * capShare θ) / 4

/-- The pair at the angles of the bottom arc at the time `θ` and the distance `r`. -/
def capPair (θ r : ℝ) : ℂ × ℂ := torusPair (1 / 2 + capAngle θ, 1 / 2 - capAngle θ) r

lemma knotRadius_one_sub (θ : ℝ) : knotRadius (1 - θ) = knotRadius θ := by
  rw [knotRadius, knotRadius, mul_sub, mul_one, sin_pi_sub]

lemma knotRadius_bottom_le {θ : ℝ} (h : θ ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    knotRadius (9 / 20) ≤ knotRadius θ := by
  rcases le_total θ (1 / 2) with a | a
  · exact knotRadius_le_of_le (by norm_num) h.1 a
  · rw [← knotRadius_one_sub θ]
    exact knotRadius_le_of_le (by norm_num) (by linarith [h.2]) (by linarith)

lemma continuous_capAngle : Continuous capAngle :=
  (continuous_const.sub (continuous_const.mul (contDiff_step _ _).continuous)).div_const _

lemma capAngle_mem (θ : ℝ) : capAngle θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
  have h0 : 0 ≤ capShare θ := step_nonneg _ _ _
  have h1 : capShare θ ≤ 1 := step_le_one _ _ _
  exact ⟨by rw [capAngle]; linarith, by rw [capAngle]; linarith⟩

lemma continuous_capPair : Continuous fun x : ℝ × ℝ => capPair x.1 x.2 := by
  have hu := contDiff_unitLoop.continuous
  have ha := continuous_capAngle
  simp only [capPair, torusPair]
  fun_prop

/-- On the bottom arc the angles of the knot are those of the arc, up to whole turns. -/
lemma torusPair_modelAngles_cap {φ : ℝ} (h : φ ∈ Icc (9 / 20 : ℝ) (11 / 20)) (r : ℝ) :
    torusPair (longAngle n φ, shortAngle φ) r = capPair φ r := by
  have hR : 1 / 5 ≤ knotRadius φ := by linarith [knotRadius_bottom_le h, knotRadius_bottom.1]
  rw [capPair]
  conv_rhs => rw [← torusPair_add_int _ (1 + n) 2 r]
  congr 1
  simp only [longAngle, shortAngle, capAngle, chordShift_of_ge hR, Prod.mk_add_mk,
    step_of_ge (a := 22 / 100) (b := 25 / 100) (by norm_num) (by linarith [h.1] : _ ≤ φ),
    step_of_ge (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith [h.1] : _ ≤ φ),
    step_of_ge (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith [h.1] : _ ≤ φ),
    step_of_ge (a := 34 / 100) (b := 37 / 100) (by norm_num) (by linarith [h.1] : _ ≤ φ)]
  push_cast
  ext <;> simp <;> ring

lemma pairPoint_capPair_mem {θ : ℝ} (h : θ ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    pairPoint (capPair θ (knotRadius θ)) ∈ (modelKnot n).1.image := by
  rw [← torusPair_modelAngles_cap (n := n) h, ← pairCoord_modelVector, image_modelKnot]
  refine ⟨θ, ?_⟩
  rw [← pairPoint_spacePair (modelCurve n θ), spacePair, modelCurve,
    toSphereThree_ofSphereThree (modelPoint_ne_northPole n θ)]
  show pairPoint (pairCoord (modelVector n (Int.fract θ))) = _
  rw [Int.fract_eq_self.2 ⟨by linarith [h.1], by linarith [h.2]⟩]

/-- The points outside the bottom arc at its angles. -/
def capBand : Set E := {p | ∃ θ ∈ Icc (9 / 20 : ℝ) (11 / 20),
  knotRadius θ ≤ ‖(spacePair p).2‖ ∧ spacePair p = capPair θ ‖(spacePair p).2‖}

theorem isClosed_capBand : IsClosed capBand := by
  have : CompactSpace (Icc (9 / 20 : ℝ) (11 / 20)) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hn : Continuous fun x : Icc (9 / 20 : ℝ) (11 / 20) × E => ‖(spacePair x.2).2‖ :=
    (contDiff_spacePair.continuous.comp continuous_snd).snd.norm
  have hθ : Continuous fun x : Icc (9 / 20 : ℝ) (11 / 20) × E => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous fun x : Icc (9 / 20 : ℝ) (11 / 20) × E => spacePair x.2 :=
    contDiff_spacePair.continuous.comp continuous_snd
  have hc : Continuous fun x : Icc (9 / 20 : ℝ) (11 / 20) × E =>
      capPair x.1 ‖(spacePair x.2).2‖ :=
    Continuous.comp' (g := fun y : ℝ × ℝ => capPair y.1 y.2)
      (f := fun x : Icc (9 / 20 : ℝ) (11 / 20) × E => ((x.1 : ℝ), ‖(spacePair x.2).2‖))
      continuous_capPair (hθ.prodMk hn)
  have hk : Continuous fun x : Icc (9 / 20 : ℝ) (11 / 20) × E => knotRadius x.1 :=
    Continuous.comp' (g := knotRadius) contDiff_knotRadius.continuous hθ
  have hS : IsClosed {x : Icc (9 / 20 : ℝ) (11 / 20) × E |
      knotRadius x.1 ≤ ‖(spacePair x.2).2‖ ∧ spacePair x.2 = capPair x.1 ‖(spacePair x.2).2‖} :=
    (isClosed_le hk hn).inter (isClosed_eq hl hc)
  convert isClosedMap_snd_of_compactSpace _ hS
  ext p
  constructor
  · rintro ⟨θ, hθ, h⟩
    exact ⟨(⟨θ, hθ⟩, p), h, rfl⟩
  · rintro ⟨⟨θ, q⟩, h, rfl⟩
    exact ⟨θ, θ.2, h⟩

/-- A point of the band that is off the knot is outside the arc. -/
lemma knotRadius_lt_of_mem_capBand {p : E} {θ : ℝ} (hθ : θ ∈ Icc (9 / 20 : ℝ) (11 / 20))
    (hr : knotRadius θ ≤ ‖(spacePair p).2‖) (e : spacePair p = capPair θ ‖(spacePair p).2‖)
    (hp : p ∉ (modelKnot n).1.image) : knotRadius θ < ‖(spacePair p).2‖ := by
  refine lt_of_le_of_ne hr fun h => hp ?_
  rw [← pairPoint_spacePair p, e, ← h]
  exact pairPoint_capPair_mem hθ

/-! ### The push -/

/-- At the moving side's start and its times down to the bottom the shears follow the knot. -/
lemma levelShear_moving_of_le {φ : ℝ} (h : φ ∈ Icc (0 : ℝ) (9 / 20))
    (hR : 1 / 5 ≤ knotRadius φ) :
    levelShear n φ (3 / 4, 1 / 4) = (longAngle n φ, shortAngle φ) := by
  rcases le_or_gt φ (22 / 100) with a | a
  · rw [levelShear_top a]
    simp only [longAngle, shortAngle, capShare, chordShift_of_ge hR,
      step_of_le (a := 22 / 100) (b := 25 / 100) (by norm_num) a,
      step_of_le (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith : φ ≤ _),
      step_of_le (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith : φ ≤ _),
      step_of_le (a := 34 / 100) (b := 37 / 100) (by norm_num) (by linarith : φ ≤ _),
      step_of_le (a := 9 / 20) (b := 11 / 20) (by norm_num) h.2]
    norm_num
  · exact levelShear_moving ⟨by linarith, h.2⟩

/-- Past the bottom arc the knot is at the fixed point, up to whole turns. -/
lemma torusPair_modelAngles_back {φ : ℝ} (h : 11 / 20 ≤ φ) (hR : 1 / 5 ≤ knotRadius φ) (r : ℝ) :
    torusPair (longAngle n φ, shortAngle φ) r = torusPair (1 / 4, 3 / 4) r := by
  rw [← torusPair_add_int (1 / 4, 3 / 4) (1 + n) 2 r]
  congr 1
  simp only [longAngle, shortAngle, capShare, chordShift_of_ge hR, Prod.mk_add_mk,
    step_of_ge (a := 22 / 100) (b := 25 / 100) (by norm_num) (by linarith : _ ≤ φ),
    step_of_ge (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith : _ ≤ φ),
    step_of_ge (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith : _ ≤ φ),
    step_of_ge (a := 34 / 100) (b := 37 / 100) (by norm_num) (by linarith : _ ≤ φ),
    step_of_ge (a := 9 / 20) (b := 11 / 20) (by norm_num) h]
  push_cast
  ext <;> simp <;> ring

/-- Off the outer circle, the knot and the band the push stays off the knot. -/
theorem pushMap_notMem {p : E} (hp : p ∈ spaceDomain) (hK : p ∉ (modelKnot n).1.image)
    (hb : p ∉ capBand) (t : ℝ) : pushMap n t p ∉ (modelKnot n).1.image := by
  intro hm
  have hz := spacePair_mem hp
  set r := ‖(spacePair p).2‖ with hr
  rcases le_or_gt r (1 / 5) with a | a
  · rw [pushMap, pushPair_of_eq hz (pushRadius_of_le t a), pairPoint_spacePair] at hm
    exact hK hm
  obtain ⟨x, hx⟩ := exists_torusPair_eq (norm_sq_spacePair p)
  rw [← hr] at hx
  have hr0 : 0 < r := by linarith
  have hrs := fifth_lt_pushRadius t a
  have hrle := pushRadius_le t r
  obtain ⟨φ, hφ, e⟩ := mem_image_modelKnot_iff.1 hm
  rw [spacePair_pushMap t hp, ← hx, pushPair_torusPair t hr0 hz.2 x, pairCoord_modelVector] at e
  have hφ0 : 0 ≤ knotRadius φ :=
    mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hφ.1)
      (mul_le_of_le_one_right pi_pos.le hφ.2.le))
  have e2 : pushRadius t r = knotRadius φ := by
    have h := congrArg (fun z : ℂ × ℂ => ‖z.2‖) e
    simpa [torusPair, norm_unitLoop, abs_of_nonneg hφ0,
      abs_of_nonneg (by linarith : 0 ≤ pushRadius t r)] using h
  rw [e2] at e hrle hrs
  obtain ⟨-, k, l, hxy⟩ := exists_int_of_torusPair_eq ⟨by linarith, by linarith [hz.2]⟩
    ⟨by linarith, by linarith [hz.2]⟩ e
  -- in straight coordinates the point is above one of the sides
  have hside : ∀ y : ℝ × ℝ, (∀ θ ∈ Icc (0 : ℝ) (9 / 20), 1 / 5 ≤ knotRadius θ →
      ∃ ψ ∈ Ico (0 : ℝ) 1, knotRadius ψ = knotRadius θ ∧
        ∀ s, torusPair (levelShear n θ y) s = torusPair (longAngle n ψ, shortAngle ψ) s) →
      (∃ θ ∈ Icc (9 / 20 : ℝ) (11 / 20), knotRadius θ = knotRadius (9 / 20) ∧
        ∀ s, torusPair (levelShear n (9 / 20) y) s = capPair θ s) →
      ∀ i j : ℤ, levelShearInv n (levelTime r) x ≠ y + ((i : ℝ), (j : ℝ)) := by
    intro y hy hy' i j he
    have hxe := congrArg (levelShear n (levelTime r)) he
    rw [levelShear_levelShearInv, levelShear_add_int] at hxe
    rw [hxe, torusPair_add_int] at hx
    rcases le_or_gt r (knotRadius (9 / 20)) with b | b
    · have hR : knotRadius (levelTime r) = r :=
        knotRadius_levelTime ⟨hr0.le, by linarith [knotRadius_bottom.2]⟩
      obtain ⟨ψ, hψ, hψR, hψe⟩ := hy (levelTime r)
        ⟨(levelTime_mem hr0.le).1, levelTime_le_of_le_knotRadius ⟨by norm_num, by norm_num⟩ b⟩
        (by rw [hR]; exact a.le)
      refine hK (mem_image_modelKnot_iff.2 ⟨ψ, hψ, ?_⟩)
      rw [← hx, hψe, pairCoord_modelVector, hψR, hR]
    · obtain ⟨θ, hθ, hθR, hθe⟩ := hy'
      have hl := le_levelTime_of_knotRadius_le ⟨by norm_num, by norm_num⟩ b.le
      rw [levelShear_bottom (by linarith), ← levelShear_bottom (θ := 9 / 20) (by norm_num),
        hθe] at hx
      exact hb ⟨θ, hθ, by rw [hθR]; exact b.le, hx.symm⟩
  have hinv : ∀ {θ : ℝ} {y : ℝ × ℝ} {i j : ℤ},
      levelShear n θ (levelShearInv n (levelTime r) x) = levelShear n θ y + ((i : ℝ), (j : ℝ)) →
      levelShearInv n (levelTime r) x = y + ((i : ℝ), (j : ℝ)) := fun {θ} _ _ _ h => by
    have := congrArg (levelShearInv n θ) h
    rwa [levelShearInv_levelShear, levelShearInv_add_int, levelShearInv_levelShear] at this
  rcases le_or_gt φ (9 / 20) with b | b
  · rw [levelTime_knotRadius ⟨hφ.1, by linarith⟩,
      ← levelShear_moving_of_le ⟨hφ.1, b⟩ hrs.le] at hxy
    refine hside _ (fun θ hθ h5 => ⟨θ, ⟨hθ.1, by linarith [hθ.2]⟩, rfl, fun s => by
        rw [levelShear_moving_of_le hθ h5]⟩)
      ⟨9 / 20, ⟨le_rfl, by norm_num⟩, rfl, fun s => by
        rw [levelShear_moving ⟨by norm_num, le_rfl⟩,
          torusPair_modelAngles_cap ⟨le_rfl, by norm_num⟩]⟩ k l (hinv hxy)
  rcases le_or_gt φ (11 / 20) with c | c
  · have hcap : φ ∈ Icc (9 / 20 : ℝ) (11 / 20) := ⟨b.le, c⟩
    have h1 := le_levelTime_of_knotRadius_le ⟨by norm_num, by norm_num⟩ (knotRadius_bottom_le hcap)
    have h2 := le_levelTime_of_knotRadius_le ⟨by norm_num, by norm_num⟩
      ((knotRadius_bottom_le hcap).trans hrle)
    rw [levelShear_bottom (by linarith), ← levelShear_bottom (θ := levelTime r) (by linarith),
      levelShear_levelShearInv] at hxy
    refine hb ⟨φ, hcap, hrle, ?_⟩
    rw [← hr, ← hx, hxy, torusPair_add_int, torusPair_modelAngles_cap hcap]
  · have hθ : 1 - φ ∈ Icc (0 : ℝ) (9 / 20) := ⟨by linarith [hφ.2], by linarith⟩
    rw [← knotRadius_one_sub φ, levelTime_knotRadius ⟨hθ.1, by linarith [hθ.2]⟩] at hxy
    obtain ⟨i, j, hij⟩ : ∃ i j : ℤ,
        (longAngle n φ, shortAngle φ) = ((1 / 4 : ℝ), (3 / 4 : ℝ)) + ((i : ℝ), (j : ℝ)) :=
      (exists_int_of_torusPair_eq ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (torusPair_modelAngles_back (n := n) c.le hrs.le (1 / 2))).2
    rw [hij] at hxy
    refine hside (1 / 4, 3 / 4) (fun θ hθ' h5 => ⟨1 - θ, ⟨by linarith [hθ'.2], ?_⟩,
        knotRadius_one_sub θ, fun s => ?_⟩)
      ⟨11 / 20, ⟨by norm_num, le_rfl⟩, by rw [← knotRadius_one_sub (9 / 20)]; norm_num,
        fun s => ?_⟩ (i + k) (j + l) (hinv (θ := 1 - φ) ?_)
    · rcases hθ'.1.eq_or_lt with rfl | h0
      · simp [knotRadius] at h5
        norm_num at h5
      · linarith
    · rw [levelShear_fixed, torusPair_modelAngles_back (by linarith [hθ'.2])
        (by rwa [knotRadius_one_sub])]
    · rw [levelShear_fixed, ← torusPair_modelAngles_cap (n := n) ⟨by norm_num, le_rfl⟩,
        torusPair_modelAngles_back le_rfl (by
          rw [show (11 : ℝ) / 20 = 1 - 9 / 20 by norm_num, knotRadius_one_sub]
          linarith [knotRadius_bottom.1])]
    · rw [hxy, levelShear_fixed]
      push_cast
      ext <;> simp <;> ring

end Canon.PretzelTwoThree

end
