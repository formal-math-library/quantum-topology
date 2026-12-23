import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.BandMotion
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.CircleLoop

/-!
# The two twists of a standard position as loops

The slot at `1` turns round the whole leaf by a wide twist and round the side segment by a narrow
one. Both are loops along graphs of multiples of one bump, so the wide twist is the narrow one
seen from the height of a point on the second axis, and a loop that passes the bundle below and
comes back above is the narrow twist after the wide one backwards.

## Main definitions

* `Canon.Clasper.wideTwist`, `Canon.Clasper.narrowTwist`

## Main results

* `Canon.Clasper.homotopic_wideTwist_narrowTwist`
* `Canon.Clasper.mk_moveOne_eq_narrowTwist_mul`
-/

noncomputable section

open Set
open scoped ContDiff Real
open Real (smoothTransition)

namespace Canon.Clasper

open PlaneMotion (twist IsTracks Homotopic TrackGroup moveOne moveOne_self moveOne_of_ne graphPoint
  IsClearGraph graphLoop stemBump stemDrop)

/-- The turn of the first slot round the whole leaf. -/
def wideTwist : PlaneMotion :=
  twist ((-99 : ℝ) : ℂ) ((100 - 1 / 2) ^ 2) ((100 - 1 / 8) ^ 2) ((100 + 1 / 8) ^ 2)
    ((100 + 1 / 4) ^ 2) 1

/-- The turn of the first slot round the side segment alone. -/
def narrowTwist : PlaneMotion :=
  twist ((1 / 4 : ℝ) : ℂ) (1 / 8) (1 / 2) (5 / 8) (9 / 10) 1

private lemma norm_sub_sq (v : ℂ) (m : ℝ) : ‖v - m‖ ^ 2 = (v.re - m) ^ 2 + v.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- Within the distance `199 / 2` of `-99` and beyond `401 / 4` the wide twist moves nothing. -/
theorem wideTwist_toFun_eq_self {v : ℂ}
    (h : (v.re + 99) ^ 2 + v.im ^ 2 ≤ (199 / 2) ^ 2 ∨ (401 / 4) ^ 2 ≤ (v.re + 99) ^ 2 + v.im ^ 2)
    (z : ℝ) : wideTwist.toFun z v = v := by
  refine PlaneMotion.twist_toFun_eq_self (by norm_num) (by norm_num) ?_ 1 z
  rw [norm_sub_sq, sub_neg_eq_add]
  rcases h with h | h
  · exact .inl (by norm_num at h ⊢; linarith)
  · exact .inr (by norm_num at h ⊢; linarith)

/-- Within the squared distance `1 / 8` of `1 / 4` and beyond `9 / 10` the narrow twist moves
nothing. -/
theorem narrowTwist_toFun_eq_self {v : ℂ}
    (h : (v.re - 1 / 4) ^ 2 + v.im ^ 2 ≤ 1 / 8 ∨ 9 / 10 ≤ (v.re - 1 / 4) ^ 2 + v.im ^ 2)
    (z : ℝ) : narrowTwist.toFun z v = v :=
  PlaneMotion.twist_toFun_eq_self (by norm_num) (by norm_num) (by rwa [norm_sub_sq]) 1 z

/-- The twists bring the slot back. -/
theorem twists_toFun_one_one : wideTwist.toFun 1 1 = 1 ∧ narrowTwist.toFun 1 1 = 1 :=
  ⟨PlaneMotion.twist_toFun_one (by norm_num) (by norm_num)
      (.inr (.inr (by rw [norm_sub_sq]; norm_num))) 1,
    PlaneMotion.twist_toFun_one (by norm_num) (by norm_num)
      (.inr (.inr (by rw [norm_sub_sq]; norm_num))) 1⟩

/-- Both twists act inside the window about the leaf and the slot. -/
theorem supportedIn_twists {C : Set ℂ}
    (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C) :
    wideTwist.SupportedIn C ∧ narrowTwist.SupportedIn C := by
  have key : ∀ (m d : ℝ) (v : ℂ), (v.re - m) ^ 2 + v.im ^ 2 < d →
      (m = -99 ∧ d = (100 + 1 / 4) ^ 2 ∨ m = 1 / 4 ∧ d = 9 / 10) → v ∈ C := fun m d v hv h =>
    hwin <| by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  exact ⟨PlaneMotion.supportedIn_twist (by norm_num) 1 fun v hv =>
      key _ _ v (norm_sub_sq v _ ▸ hv) (.inl ⟨rfl, rfl⟩),
    PlaneMotion.supportedIn_twist (by norm_num) 1 fun v hv =>
      key _ _ v (norm_sub_sq v _ ▸ hv) (.inr ⟨rfl, rfl⟩)⟩

variable {C P : Set ℂ} {t t' : ℝ}

private lemma stemBump_eq_one {x : ℝ} (hx : x = 0) : stemBump x = 1 :=
  PlaneMotion.stemBump_of_abs_le (by rw [hx]; norm_num)

private lemma stemBump_eq_zero {x : ℝ} (hx : x ≤ -1 / 2 ∨ 1 ≤ x) : stemBump x = 0 :=
  PlaneMotion.stemBump_of_le_abs (le_abs.2 (hx.symm.imp (fun h => by linarith) fun h => by linarith))

/-- Multiples of the bump give clear graphs where they miss the points. -/
private lemma isClearGraph_bump (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C) {r : ℝ}
    (hr : r ∈ Icc (-199 : ℝ) 1) (ht : |t| ≤ 7)
    (hP : ∀ q ∈ P, q ≠ 1 → q.re ∈ Icc r 1 → q.im ≠ t * stemBump q.re) :
    IsClearGraph C P 1 r fun x => t * stemBump x where
  contDiff := contDiff_const.mul PlaneMotion.contDiff_stemBump
  start := by simp [stemBump_eq_zero (x := 1) (.inr le_rfl)]
  clear x hx := by
    rw [Complex.one_re, uIcc_of_ge hr.2] at hx
    refine ⟨hwin ?_, fun hm => by_contra fun hne => hP _ hm hne hx rfl⟩
    obtain ⟨b0, b1⟩ := PlaneMotion.stemBump_mem x
    obtain ⟨t0, t1⟩ := abs_le.1 ht
    simp only [graphPoint]
    exact ⟨⟨by linarith [hr.1, hx.1], by linarith [hx.2]⟩, by nlinarith, by nlinarith⟩

private lemma homotopic_prolong (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C)
    (hS : P ⊆ C) {r : ℝ}
    (hr : r ∈ Icc (-199 : ℝ) (-1 / 2)) (ht : |t| ≤ 7) (ht' : |t'| ≤ 7)
    (hP : ∀ q ∈ P, q ≠ 1 → q.re ∈ Icc r 1 →
      q.im ≠ t * stemBump q.re ∧ q.im ≠ t' * stemBump q.re) :
    Homotopic C P (graphLoop 1 r (fun x => t * stemBump x) fun x => t' * stemBump x)
      (graphLoop 1 (-1 / 2) (fun x => t * stemBump x) fun x => t' * stemBump x) := by
  have hx : ∀ x ∈ uIcc r (-1 / 2), x ∈ Icc (-199 : ℝ) 1 ∧ r ≤ x ∧ x ≤ -1 / 2 := fun x hx => by
    rw [uIcc_of_le hr.2] at hx
    exact ⟨⟨by linarith [hr.1, hx.1], by linarith [hx.2]⟩, hx.1, hx.2⟩
  exact PlaneMotion.homotopic_graphLoop_prolong hS
    (fun x h => by simp [stemBump_eq_zero (.inl (hx x h).2.2)])
    (fun x h => isClearGraph_bump hwin (hx x h).1 ht fun q hq hne hq' =>
      (hP q hq hne ⟨(hx x h).2.1.trans hq'.1, hq'.2⟩).1)
    fun x h => isClearGraph_bump hwin (hx x h).1 ht' fun q hq hne hq' =>
      (hP q hq hne ⟨(hx x h).2.1.trans hq'.1, hq'.2⟩).2

/-- The wide twist is the loop above everything near the second axis and back below. -/
private lemma homotopic_wideTwist (hC : Convex ℝ C)
    (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C)
    (hS : P ⊆ C) (hP : ∀ q ∈ P, q = 1 ∨ (2 ≤ q.re ∧ q.im = 0) ∨
      (q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200) ∨ |q.re| ≤ 1 / 8 ∧ q.im ∈ Ioo (-1 : ℝ) 6) :
    Homotopic C P wideTwist.tracks
      (graphLoop 1 (-1 / 2) (fun x => 6 * stemBump x) fun x => -1 * stemBump x) := by
  have he : (((-99 : ℝ) + 100 : ℝ) : ℂ) = 1 := by norm_num
  have hm : (-99 : ℝ) - 100 = -199 := by norm_num
  have hne : ∀ q ∈ P, q ≠ 1 → q.re ∈ Icc (-199 : ℝ) 1 →
      q.im ≠ 6 * stemBump q.re ∧ q.im ≠ -1 * stemBump q.re := fun q hq h1 hre => by
    rcases hP q hq with rfl | ⟨h, -⟩ | ⟨⟨-, h⟩, h'⟩ | ⟨h, h'⟩
    · exact absurd rfl h1
    · linarith [hre.2]
    · rw [stemBump_eq_zero (.inl (by linarith))]
      constructor <;> intro e <;> linarith
    · rw [PlaneMotion.stemBump_of_abs_le h]
      constructor <;> intro e <;> linarith [h'.1, h'.2]
  have hclear : ∀ {s}, s = (6 : ℝ) ∨ s = -1 →
      IsClearGraph C P 1 (-199) fun x => s * stemBump x := fun {s} hs =>
    isClearGraph_bump hwin (by norm_num) (by rcases hs with rfl | rfl <;> norm_num)
      fun q hq h1 hre => by
        rcases hs with rfl | rfl
        exacts [(hne q hq h1 hre).1, (hne q hq h1 hre).2]
  refine .trans ?_ (homotopic_prolong hwin hS (r := -199) (by norm_num) (by norm_num)
    (by norm_num) hne)
  have := PlaneMotion.homotopic_twist_graphLoop hC hS (m := -99) (r := 100)
    (a := (100 - 1 / 2) ^ 2) (b := (100 - 1 / 8) ^ 2) (b' := (100 + 1 / 8) ^ 2)
    (d := (100 + 1 / 4) ^ 2) (f := fun x => 6 * stemBump x) (g := fun x => -1 * stemBump x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun v hv => hwin (by
      rw [norm_sub_sq] at hv
      exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩))
    (by rw [he, hm]; exact hclear (.inl rfl)) (by rw [he, hm]; exact hclear (.inr rfl))
    (by simp [stemBump_eq_zero (x := -99 - 100) (.inl (by norm_num))])
    (fun q hq hq1 => ?_) fun q hq hq1 hre => ?_
  · rw [he, hm] at this
    exact this
  · rw [he] at hq1
    rw [norm_sub_sq, sub_neg_eq_add]
    rcases hP q hq with rfl | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact absurd rfl hq1
    · exact .inr (by rw [h']; nlinarith)
    · exact .inr (by nlinarith [h.1, h.2])
    · exact .inl (by nlinarith [(abs_le.1 h).1, (abs_le.1 h).2, h'.1, h'.2])
  · rw [he] at hq1
    rw [sub_neg_eq_add]
    have hroot : ∀ v : ℝ, √(100 ^ 2 - v ^ 2) ≤ 100 := fun v =>
      (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith⟩
    rcases hP q hq with rfl | ⟨h, h'⟩ | ⟨⟨-, h⟩, h'⟩ | ⟨h, h'⟩
    · exact absurd rfl hq1
    · linarith [hre.2]
    · rw [stemBump_eq_zero (.inl (by linarith))]
      have := hroot (q.re + 99)
      have := Real.sqrt_nonneg (100 ^ 2 - (q.re + 99) ^ 2)
      constructor <;> rw [mem_uIcc] <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
    · rw [PlaneMotion.stemBump_of_abs_le h]
      have : 6 ≤ √(100 ^ 2 - (q.re + 99) ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [(abs_le.1 h).1, (abs_le.1 h).2])
      constructor <;> rw [mem_uIcc] <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith [h'.1, h'.2]

/-- The circle of the narrow twist through the slot: upper half first. -/
private lemma narrowTwist_circle (z : ℝ) :
    ((narrowTwist.toFun z 1).re - 1 / 4) ^ 2 + (narrowTwist.toFun z 1).im ^ 2 = 9 / 16 ∧
      (z ≤ 1 / 2 → 0 ≤ (narrowTwist.toFun z 1).im) ∧
      (1 / 2 ≤ z → (narrowTwist.toFun z 1).im ≤ 0) ∧
      (z = 1 / 2 → (narrowTwist.toFun z 1).re = -1 / 2) := by
  have e := PlaneMotion.twist_toFun_of_mem_band (c := ((1 / 4 : ℝ) : ℂ)) (a := 1 / 8) (b := 1 / 2)
    (b' := 5 / 8) (d := 9 / 10) (v := 1) (by norm_num) (by norm_num)
    (by rw [norm_sub_sq]; norm_num) 1 z
  have hre : (narrowTwist.toFun z 1).re = 1 / 4 + 3 / 4 * Real.cos
      (2 * π * smoothTransition z) := by
    rw [show narrowTwist.toFun z 1 = _ from e]
    simp [Complex.exp_re, Complex.exp_im]
    ring
  have him : (narrowTwist.toFun z 1).im = 3 / 4 * Real.sin (2 * π * smoothTransition z) := by
    rw [show narrowTwist.toFun z 1 = _ from e]
    simp [Complex.exp_re, Complex.exp_im]
    ring
  refine ⟨?_, fun hz => ?_, fun hz => ?_, fun hz => ?_⟩
  · rw [hre, him]
    linear_combination 9 / 16 * Real.sin_sq_add_cos_sq (2 * π * smoothTransition z)
  · rw [him]
    have hσ := smoothTransition.monotone hz
    rw [smoothTransition_half] at hσ
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (by have := smoothTransition.nonneg z; positivity) (by nlinarith [Real.pi_pos]))
  · rw [him, ← Real.sin_sub_two_pi]
    have hσ := smoothTransition.monotone hz
    rw [smoothTransition_half] at hσ
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [Real.pi_pos, smoothTransition.le_one z]) (by nlinarith [Real.pi_pos]))
  · rw [hre, hz, smoothTransition_half, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]
    norm_num

/-- With one point on the second axis, the wide twist is the narrow one seen from the height of
that point. -/
theorem homotopic_wideTwist_narrowTwist (hC : Convex ℝ C)
    (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C) (hS : P ⊆ C) {yp : ℝ}
        (hyp : yp ∈ Ioo (0 : ℝ) 6)
    (hP : ∀ q ∈ P, q = 1 ∨ (2 ≤ q.re ∧ q.im = 0) ∨ q = ⟨0, yp⟩ ∨
      (q.re ∈ Icc (-2 : ℝ) (-1) ∧ q.im ≤ -200)) :
    Homotopic C P wideTwist.tracks (narrowTwist.changeCoordinates (stemDrop yp).symm).tracks := by
  obtain ⟨y2, y6⟩ := hyp
  set H := (stemDrop yp).symm
  have htoFun : ∀ v : ℂ, H.toFun 1 v = ⟨v.re, v.im + yp * stemBump v.re⟩ := fun v => by
    rw [PlaneMotion.symm_toFun_one]
    apply Complex.ext <;> simp [stemDrop, PlaneMotion.shearIm, smoothTransition.one]
  have hinvFun : ∀ v : ℂ, H.invFun 1 v = ⟨v.re, v.im - yp * stemBump v.re⟩ := fun v =>
    H.injective 1 (by rw [H.right_inv, htoFun]; apply Complex.ext <;> simp)
  have hrest : ∀ q ∈ P, q ≠ 1 → ∀ z,
      (narrowTwist.changeCoordinates H).toFun z q = q := fun q hq h1 z => by
    rw [PlaneMotion.changeCoordinates_toFun, narrowTwist_toFun_eq_self ?_, H.right_inv]
    rw [hinvFun]
    rcases hP q hq with rfl | ⟨h, h'⟩ | rfl | ⟨⟨h0, h⟩, h'⟩
    · exact absurd rfl h1
    · refine .inr ?_
      simp only [stemBump_eq_zero (x := q.re) (.inr (by linarith)), h', mul_zero, sub_zero]
      nlinarith
    · exact .inl (by norm_num [stemBump_eq_one])
    · refine .inr ?_
      simp only [stemBump_eq_zero (x := q.re) (.inl (by linarith)), mul_zero, sub_zero]
      nlinarith
  set c := fun z => (narrowTwist.changeCoordinates H).toFun z 1 with hcdef
  have hc1 : H.invFun 1 1 = 1 := by
    rw [hinvFun]
    apply Complex.ext <;> simp [stemBump_eq_zero (x := 1) (.inr le_rfl)]
  have hcre : ∀ z, (c z).re = (narrowTwist.toFun z 1).re ∧
      (c z).im = (narrowTwist.toFun z 1).im + yp * stemBump (c z).re := fun z => by
    simp [hcdef, PlaneMotion.changeCoordinates_toFun, hc1, htoFun]
  have hrange : ∀ z, (c z).re ∈ Icc (-1 / 2 : ℝ) 1 := fun z => by
    obtain ⟨h, -⟩ := narrowTwist_circle z
    rw [(hcre z).1]
    constructor <;> nlinarith
  -- over the point on the axis the circle is off the centre line
  have haxis : ∀ z, (c z).re = 0 → (narrowTwist.toFun z 1).im ≠ 0 ∧
      (c z).im = (narrowTwist.toFun z 1).im + yp := fun z hz => by
    obtain ⟨h, -⟩ := narrowTwist_circle z
    rw [← (hcre z).1, hz] at h
    exact ⟨fun e => by rw [e] at h; norm_num at h,
      by rw [(hcre z).2, stemBump_eq_one hz, mul_one]⟩
  have hc : IsTracks C P (moveOne 1 c) := by
    refine PlaneMotion.isTracks_moveOne hS ((narrowTwist.changeCoordinates H).contDiff_tracks 1)
      (fun z hz => ?_) fun z => ⟨hwin ?_, fun hm => by_contra fun hne => ?_⟩
    · have h1 : narrowTwist.toFun z 1 = 1 := by
        rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
        · exact narrowTwist.before z h 1
        · exact (narrowTwist.after z h 1).trans twists_toFun_one_one.2
      simp only [hcdef, PlaneMotion.changeCoordinates_toFun, hc1, h1]
      rw [htoFun]
      apply Complex.ext <;> simp [stemBump_eq_zero (x := 1) (.inr le_rfl)]
    · obtain ⟨h, -⟩ := narrowTwist_circle z
      obtain ⟨b0, b1⟩ := PlaneMotion.stemBump_mem (c z).re
      obtain ⟨r0, r1⟩ := hrange z
      refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;> rw [(hcre z).2] <;>
        nlinarith [mul_nonneg (by linarith : 0 ≤ yp) b0,
          mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ yp)]
    · rcases hP _ hm with h | ⟨h, -⟩ | h | ⟨⟨-, h⟩, -⟩
      · exact hne h
      · linarith [(hrange z).2]
      · obtain ⟨h1, h2⟩ := haxis z (by rw [h])
        exact h1 (by have := congrArg Complex.im h; simp at this; linarith)
      · linarith [(hrange z).1]
  have hgraph : ∀ s : ℝ, (yp < s ∧ s ≤ 7) ∨ (s < yp ∧ -1 ≤ s) → ∀ r ∈ Icc (-1 / 2 : ℝ) (-1 / 2),
      IsClearGraph C P 1 r fun x => s * stemBump x := fun s hs r hr =>
    isClearGraph_bump hwin ⟨by linarith [hr.1], by linarith [hr.2]⟩
      (abs_le.2 ⟨by rcases hs with h | h <;> linarith, by rcases hs with h | h <;> linarith⟩)
      fun q hq h1 hre e => by
        rcases hP q hq with h | ⟨h, -⟩ | rfl | ⟨⟨-, h⟩, -⟩
        · exact h1 h
        · linarith [hre.2]
        · simp only [stemBump_eq_one, mul_one] at e
          rcases hs with h | h <;> linarith
        · linarith [hre.1, hr.1]
  have hmem : (-1 / 2 : ℝ) ∈ Icc (-1 / 2 : ℝ) (-1 / 2) := by norm_num
  have hout := stemBump_eq_zero (x := -1 / 2) (.inl le_rfl)
  have hnarrow : Homotopic C P (narrowTwist.changeCoordinates H).tracks
      (graphLoop 1 (-1 / 2) (fun x => (1 + yp) * stemBump x) fun x => (yp - 1) * stemBump x) := by
    refine (Homotopic.of_eq hc fun q hq => ?_).symm.trans
      (PlaneMotion.homotopic_moveOne_graphLoop hC hS hc
        (hgraph _ (.inl ⟨by linarith, by linarith⟩) _ hmem)
        (hgraph _ (.inr ⟨by linarith, by linarith⟩) _ hmem) (by simp [hout])
        ((hcre _).1.trans ((narrowTwist_circle _).2.2.2 rfl)) (fun z => ?_)
        (fun z hz q hq h1 hx => ?_) fun z hz q hq h1 hx => ?_)
    · funext z
      rw [PlaneMotion.tracks]
      rcases eq_or_ne q 1 with rfl | h
      · rw [moveOne_self]
      · rw [moveOne_of_ne h, hrest q hq h z]
    · rw [Complex.one_re, uIcc_of_ge (by norm_num)]
      exact hrange z
    all_goals
      rcases hP q hq with h | ⟨h, -⟩ | rfl | ⟨⟨-, h⟩, -⟩
      · exact absurd h h1
      · linarith [(hrange z).2]
      rotate_left
      · linarith [(hrange z).1]
      obtain ⟨hne, e⟩ := haxis z hx.symm
      rw [e, mem_uIcc]
      simp only [stemBump_eq_one, mul_one]
    · have hpos := lt_of_le_of_ne ((narrowTwist_circle z).2.1 hz.2) hne.symm
      rintro (⟨l, u⟩ | ⟨l, u⟩) <;> linarith
    · have hneg := lt_of_le_of_ne ((narrowTwist_circle z).2.2.1 hz.1) hne
      rintro (⟨l, u⟩ | ⟨l, u⟩) <;> linarith
  refine ((homotopic_wideTwist hC hwin hS fun q hq => ?_).trans ?_).trans hnarrow.symm
  · rcases hP q hq with h | h | rfl | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inr ⟨by norm_num, ⟨by linarith, y6⟩⟩)),
      .inr (.inr (.inl h))]
  · have := PlaneMotion.homotopic_graphLoop hS (e := (1 : ℂ)) (r := fun _ => -1 / 2)
      (f := fun s x => ((1 - s) * 6 + s * (1 + yp)) * stemBump x)
      (g := fun s x => ((1 - s) * -1 + s * (yp - 1)) * stemBump x) contDiff_const
      ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).mul (PlaneMotion.contDiff_stemBump.comp contDiff_snd))
      ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).mul (PlaneMotion.contDiff_stemBump.comp contDiff_snd))
      fun s hs => ⟨hgraph _ (.inl ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩) _ hmem,
        hgraph _ (.inr ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩) _ hmem,
        by simp [hout]⟩
    simpa using this

variable {c : ℝ → ℂ} {r₀ : ℝ}

/-- A loop of the slot that passes the bundle below and comes back above it, going round the side
segment, is the narrow twist after the wide one backwards. -/
theorem mk_moveOne_eq_narrowTwist_mul (hC : Convex ℝ C)
    (hwin : Icc (-200 : ℝ) 2 ×ℂ Icc (-200 : ℝ) 200 ⊆ C) (hS : P ⊆ C)
    (hP : ∀ q ∈ P, q = 1 ∨ (2 ≤ q.re ∧ q.im = 0) ∨ (|q.re| ≤ 1 / 8 ∧ q.im = 2) ∨
      (q.re = 0 ∧ |q.im| ≤ 1 / 16))
    (hc : IsTracks C P (moveOne 1 c)) (hr₀ : r₀ ∈ Icc (-199 : ℝ) (-3 / 2))
    (hmid : (c (1 / 2)).re = r₀) (hre : ∀ z, (c z).re ∈ Icc r₀ 1)
    (hrow : ∀ q ∈ P, |q.re| ≤ 1 / 8 → q.im = 2 → ∀ z, q.re = (c z).re →
      (z ≤ 1 / 2 → (c z).im < 2) ∧ (1 / 2 ≤ z → 2 < (c z).im))
    (hside : ∀ q ∈ P, q.re = 0 → |q.im| ≤ 1 / 16 → ∀ z, q.re = (c z).re → q.im < (c z).im) :
    ∃ (hN : IsTracks C P narrowTwist.tracks) (hW : IsTracks C P wideTwist.tracks),
      (TrackGroup.mk hc : TrackGroup hS) = TrackGroup.mk hN * (TrackGroup.mk hW)⁻¹ := by
  have hne : ∀ q ∈ P, q ≠ 1 → q.re ≤ 1 → ∀ s : ℝ, s = 1 ∨ s = 6 ∨ s = -1 →
      q.im ≠ s * stemBump q.re := fun q hq h1 hq' s hs e => by
    rcases hP q hq with h | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h1 h
    · linarith
    · rw [PlaneMotion.stemBump_of_abs_le h, h'] at e
      rcases hs with rfl | rfl | rfl <;> norm_num at e
    · rw [stemBump_eq_one h] at e
      obtain ⟨l, u⟩ := abs_le.1 h'
      rcases hs with rfl | rfl | rfl <;> linarith
  have hclear : ∀ s : ℝ, s = 1 ∨ s = 6 ∨ s = -1 → ∀ r ∈ Icc (-199 : ℝ) (-1 / 2),
      IsClearGraph C P 1 r fun x => s * stemBump x := fun s hs r hr =>
    isClearGraph_bump hwin ⟨hr.1, by linarith [hr.2]⟩
      (by rcases hs with rfl | rfl | rfl <;> norm_num) fun q hq h1 hq' => hne q hq h1 hq'.2 s hs
  have hh : (-1 / 2 : ℝ) ∈ Icc (-199 : ℝ) (-1 / 2) := by norm_num
  have hout := stemBump_eq_zero (x := -1 / 2) (.inl le_rfl)
  have hW := homotopic_wideTwist hC hwin hS fun q hq => by
    rcases hP q hq with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inr ⟨h, by rw [h']; norm_num⟩)),
      .inr (.inr (.inr ⟨by rw [h]; norm_num, by linarith [(abs_le.1 h').1],
        by linarith [(abs_le.1 h').2]⟩))]
  have hN : Homotopic C P narrowTwist.tracks
      (graphLoop 1 (-1 / 2) (fun x => 1 * stemBump x) fun x => -1 * stemBump x) := by
    have he : (((1 / 4 : ℝ) + 3 / 4 : ℝ) : ℂ) = 1 := by norm_num
    have hm : (1 / 4 : ℝ) - 3 / 4 = -1 / 2 := by norm_num
    have := PlaneMotion.homotopic_twist_graphLoop hC hS (m := 1 / 4) (r := 3 / 4) (a := 1 / 8)
      (b := 1 / 2) (b' := 5 / 8) (d := 9 / 10) (f := fun x => 1 * stemBump x)
      (g := fun x => -1 * stemBump x) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun v hv => hwin (by
        rw [norm_sub_sq] at hv
        exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩))
      (by rw [he, hm]; exact hclear 1 (.inl rfl) _ hh)
      (by rw [he, hm]; exact hclear (-1) (.inr (.inr rfl)) _ hh)
      (by simp only [hm, hout, mul_zero])
      (fun q hq hq1 => ?_) fun q hq hq1 hq' => ?_
    · rwa [he, hm] at this
    · rw [he] at hq1
      rw [norm_sub_sq]
      rcases hP q hq with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact absurd h hq1
      · exact .inr (by nlinarith)
      · exact .inr (by rw [h']; nlinarith)
      · exact .inl (by rw [h]; nlinarith [(abs_le.1 h').1, (abs_le.1 h').2])
    · rw [he] at hq1
      rcases hP q hq with h | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact absurd h hq1
      · linarith [hq'.2]
      · rw [PlaneMotion.stemBump_of_abs_le h, h']
        have := Real.sqrt_nonneg ((3 / 4) ^ 2 - (q.re - 1 / 4) ^ 2)
        have : √((3 / 4) ^ 2 - (q.re - 1 / 4) ^ 2) ≤ 3 / 4 :=
          Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
        constructor <;> rw [mem_uIcc] <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
      · rw [h, stemBump_eq_one rfl]
        have : 1 / 2 ≤ √((3 / 4) ^ 2 - ((0 : ℝ) - 1 / 4) ^ 2) :=
          Real.le_sqrt_of_sq_le (by norm_num)
        obtain ⟨l, u⟩ := abs_le.1 h'
        constructor <;> rw [mem_uIcc] <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
  have hC' : Homotopic C P (moveOne 1 c)
      (graphLoop 1 (-1 / 2) (fun x => 1 * stemBump x) fun x => 6 * stemBump x) := by
    refine .trans ?_ (homotopic_prolong hwin hS ⟨hr₀.1, by linarith [hr₀.2]⟩ (by norm_num)
      (by norm_num) fun q hq h1 hq' => ?_)
    · have hr : r₀ ∈ Icc (-199 : ℝ) (-1 / 2) := ⟨hr₀.1, by linarith [hr₀.2]⟩
      refine PlaneMotion.homotopic_moveOne_graphLoop hC hS hc (hclear 1 (.inl rfl) _ hr)
        (hclear 6 (.inr (.inl rfl)) _ hr) (by simp [stemBump_eq_zero (.inl hr.2)]) hmid
            (fun z => ?_)
        (fun z hz q hq h1 hx => ?_) fun z hz q hq h1 hx => ?_
      · rw [Complex.one_re, uIcc_of_ge (by linarith [hr.2])]
        exact hre z
      all_goals
        rw [mem_uIcc]
        rcases hP q hq with h | ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact absurd h h1
        · linarith [(hre z).2]
      · rw [PlaneMotion.stemBump_of_abs_le h]
        have := (hrow q hq h h' z hx).1 hz.2
        rintro (⟨l, u⟩ | ⟨l, u⟩) <;> linarith
      · rw [stemBump_eq_one h]
        have := hside q hq h h' z hx
        rintro (⟨l, u⟩ | ⟨l, u⟩) <;> linarith [(abs_le.1 h').2]
      · rw [PlaneMotion.stemBump_of_abs_le h]
        have := (hrow q hq h h' z hx).2 hz.1
        rintro (⟨l, u⟩ | ⟨l, u⟩) <;> linarith
      · rw [stemBump_eq_one h]
        have := hside q hq h h' z hx
        rintro (⟨l, u⟩ | ⟨l, u⟩) <;> linarith [(abs_le.1 h').2]
    · exact ⟨hne q hq h1 hq'.2 1 (.inl rfl), hne q hq h1 hq'.2 6 (.inr (.inl rfl))⟩
  refine ⟨hN.left, hW.left, ?_⟩
  have h₁ := hclear 1 (.inl rfl) _ hh
  have h₆ := hclear 6 (.inr (.inl rfl)) _ hh
  have h₀ := hclear (-1) (.inr (.inr rfl)) _ hh
  have hmul := h₁.mk_graphLoop_mul h₆ (by simp [hout]) h₀ (by simp [hout]) hS
  rw [(TrackGroup.mk_eq_mk hc _).2 hC', (TrackGroup.mk_eq_mk hN.left _).2 hN,
    (TrackGroup.mk_eq_mk hW.left _).2 hW, eq_mul_inv_iff_mul_eq]
  exact hmul

end Canon.Clasper
