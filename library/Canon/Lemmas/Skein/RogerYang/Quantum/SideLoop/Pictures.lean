/-
The pictures of the smoothings of a strand crossed by a circle around the axis.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.SideLoop.Band
import Canon.Lemmas.Skein.RogerYang.Quantum.Models
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.RibbonSurgery.TurnRibbon
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# The smoothings are winding strands

The strand of height `e` and the standing circle of height `-e` meet the box of the crossing
chart in the two ribbons of the crossing; outside the box, together with the two turns of a
smoothing in it, they are the winding strand.

## Main statements

* `Skein.RogerYang.Quantum.sidePicture_inter_crossingBox`.
* `Skein.RogerYang.Quantum.image_sideBand_zero`: the smoothed picture is the winding strand.
* `Skein.RogerYang.Quantum.crossingTurn`: the quarter turn which puts the higher ribbon over.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

open RibbonSurgery KRel

/-- The strand of height `e` and the standing circle of height `-e` and radius `1 / 2`. -/
def sidePicture (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun p : ℝ × ℝ => westPolarPoint (-p.1) 0 (e + p.2 / 4)) '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) ∪
    (fun p : ℝ × ℝ => westPolarPoint (1 / 2) p.1 (-e + p.2 / 4)) '' (univ ×ˢ Icc (-1 : ℝ) 1)

/-- The two flat ribbons of the crossing in its chart. -/
def crossingStrip (e : ℝ) (b : Bool) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if b then !₂[p.1, 0, e * hill p.1 + p.2 / 4] else !₂[0, p.1, -(e * hill p.1) + p.2 / 4]

/-- The two turns of the smoothing which turns in the sense `σ`. -/
def windTurn (σ : ℝ) (b : Bool) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if b then !₂[turnPart p.1 - p.1, σ * turnPart p.1, p.2 / 4]
  else !₂[-turnPart p.1, -(σ * (turnPart p.1 - p.1)), p.2 / 4]

/-- The turn of the chart which puts the higher ribbon over: nothing for `e = 1`, a quarter turn
for `e = -1`. -/
def crossingTurn (e : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if e = 1 then p else quarterTurn p

variable {e σ : ℝ}

theorem sideStrand_inter_standardBall (he : |e| = 1) :
    sideStrand e ∩ standardBall =
      (fun p : ℝ × ℝ => westPolarPoint (-p.1) 0 (e + p.2 / 4)) ''
        (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨he1, he2⟩ := abs_le.1 he.le
  ext q
  constructor
  · rintro ⟨⟨h1, h0, h2⟩, hb⟩
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine ⟨(q 0, 4 * (q 2 - e)), ⟨⟨(abs_le.1 (hb 0)).1, h0⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    simp only [westPolarPoint_zero]
    ext k
    fin_cases k <;> simp [h1]
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    refine ⟨⟨by simp, by simpa using hx.2, ?_⟩, westPolarPoint_mem_standardBall
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
    simp [abs_le]
    constructor <;> linarith [hs.1, hs.2]

theorem crossingStrip_mem_standardBall (he : |e| = 1) (b : Bool) {p : ℝ × ℝ}
    (hp : p ∈ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) : crossingStrip e b p ∈ standardBall := by
  have hh : |e * hill p.1| ≤ 1 := by
    rw [abs_mul, he, one_mul, abs_of_nonneg (hill_nonneg _)]
    exact hill_le_one _
  obtain ⟨h1, h2⟩ := abs_le.1 hh
  intro k
  cases b <;> fin_cases k <;> simp [crossingStrip, abs_le] <;> constructor <;>
    linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

/-- The strand and the circle meet the box of the chart in the two ribbons. -/
theorem sidePicture_inter_crossingBox (he : |e| = 1) :
    sidePicture e ∩ crossingMap e '' standardBall =
      crossingMap e '' (crossingStrip e true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        crossingStrip e false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  obtain ⟨he1, he2⟩ := abs_le.1 he.le
  ext x
  constructor
  · rintro ⟨hx | hx, q, hq, rfl⟩ <;> obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, hqe⟩ := hx
    · obtain ⟨hr, hz, k, hk⟩ := eq_of_crossingMap_eq hq (by linarith [ha.2]) hqe.symm
      obtain ⟨a1, a2⟩ := abs_le.1 (hq 1)
      have hk0 : k = 0 := by
        have h3 := Real.pi_gt_three
        have hlo : (-1 : ℝ) < k := by nlinarith
        have hhi : (k : ℝ) < 1 := by nlinarith
        have h4 : (-1 : ℤ) < k := by exact_mod_cast hlo
        have h5 : k < 1 := by exact_mod_cast hhi
        omega
      have hq1 : q 1 = 0 := by
        rw [hk0] at hk
        push_cast at hk
        linarith
      rw [hq1, hill_zero] at hz
      have hz' : q 2 - e * (hill (q 0) - 1) = e + s / 4 :=
        squashLine_strictMono.injective (hz.symm.trans (squashLine_of_abs_le
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).symm)
      refine mem_image_of_mem _ (Or.inl ⟨(q 0, s), ⟨abs_le.1 (hq 0), hs⟩, ?_⟩)
      ext i
      fin_cases i <;> simp [crossingStrip, hq1]
      linarith
    · obtain ⟨hr, hz, -⟩ := eq_of_crossingMap_eq hq (by norm_num) hqe.symm
      have hq0 : q 0 = 0 := by linarith
      rw [hq0, hill_zero] at hz
      have hz' : q 2 - e * (1 - hill (q 1)) = -e + s / 4 :=
        squashLine_strictMono.injective (hz.symm.trans (squashLine_of_abs_le
          (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)).symm)
      refine mem_image_of_mem _ (Or.inr ⟨(q 1, s), ⟨abs_le.1 (hq 1), hs⟩, ?_⟩)
      ext i
      fin_cases i <;> simp [crossingStrip, hq0]
      linarith
  · rintro ⟨q, hq | hq, rfl⟩ <;> obtain ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := hq <;>
      refine ⟨?_, mem_image_of_mem _ (crossingStrip_mem_standardBall he _ ⟨ht, hs⟩)⟩
    · refine Or.inl ⟨(-(1 / 2 + t / 20), s),
        ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩, ?_⟩
      simp only [crossingStrip, if_true, neg_neg]
      exact (crossingMap_radial he (abs_le.2 ht) (abs_le.2 hs)).symm
    · refine Or.inr ⟨(t / 20, s), ⟨trivial, hs⟩, ?_⟩
      simp only [crossingStrip, Bool.false_eq_true, if_false]
      exact (crossingMap_circle he (abs_le.2 hs)).symm

/-- A turn in the chart is the winding strand near its window. -/
theorem crossingMap_windTurn (hσ : |σ| = 1) (he : |e| = 1) {θ s : ℝ} (hθ : θ ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    crossingMap e (windTurn σ true (θ, s)) = westPolarPoint (1 / 2 + windAcross θ / 20)
        (windAlong σ θ / 20) (windHeight σ e θ + s / 4) ∧
      crossingMap e (windTurn σ false (θ, s)) =
        westPolarPoint (1 / 2 + windAcross (turnLen + θ) / 20) (windAlong σ (turnLen + θ) / 20)
          (windHeight σ e (turnLen + θ) + s / 4) := by
  have hL := turnLen_gt
  obtain ⟨he1, he2⟩ := abs_le.1 he.le
  have hg0 := turnPart_nonneg θ
  have hg1 : turnPart θ ≤ 3 := by
    rcases le_or_gt (3 / 2) θ with h | h
    · rw [turnPart_of_ge h]; exact hθ.2
    · exact (turnPart_le θ).trans (by
        have : max θ 0 ≤ 3 / 2 := max_le h.le (by norm_num)
        linarith)
  have hg2 : turnPart θ - θ ∈ Icc (0 : ℝ) 3 := by
    rw [← turnPart_neg]
    refine ⟨turnPart_nonneg _, ?_⟩
    rcases le_or_gt (3 / 2) (-θ) with h | h
    · rw [turnPart_of_ge h]; linarith [hθ.1]
    · exact (turnPart_le _).trans (by
        have : max (-θ) 0 ≤ 3 / 2 := max_le h.le (by norm_num)
        linarith)
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hfar : ∀ y, |y| ≤ 3 → hill (y - σ * turnLen) = 0 ∧ hill (σ * turnLen + y) = 0 := by
    intro y hy
    have h1 : |σ * turnLen| = turnLen := by
      rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith)]
    refine ⟨hill_of_one_le ?_, hill_of_one_le ?_⟩
    · have := abs_sub_abs_le_abs_sub (σ * turnLen) y
      rw [abs_sub_comm y, h1] at *
      linarith
    · have := abs_add_le (σ * turnLen + y) (-y)
      rw [add_neg_cancel_right, h1, abs_neg] at this
      linarith
  have hsq : ∀ h, |h| ≤ 1 → squashLine (s / 4 + h) = h + s / 4 := fun h hh => by
    rw [squashLine_of_abs_le, add_comm]
    rw [abs_le] at hh ⊢
    constructor <;> linarith [hs.1, hs.2]
  constructor
  · have hA : windAlong σ θ = σ * turnPart θ := by
      rw [windAlong, turnPart_of_le (u := θ - turnLen) (by linarith [hθ.2])]; ring
    have hX : windAcross θ = turnPart θ - θ := by
      rw [windAcross, turnPart_of_le (u := θ - turnLen) (by linarith [hθ.2])]; ring
    have hH := abs_windHeight_le hσ he θ
    simp only [windHeight, hA, hX, (hfar (σ * turnPart θ)
      (by rw [abs_mul, hσ, one_mul, abs_of_nonneg hg0]; exact hg1)).1] at hH ⊢
    simp only [crossingMap, windTurn, if_true]
    simp [compressLine_of_abs_le one_pos (abs_le.2 ⟨by linarith [hg2.1], hg2.2⟩ :
      |turnPart θ - θ| ≤ 3)]
    congr 1
    rw [show s / 4 - e * (hill (turnPart θ - θ) - hill (σ * turnPart θ)) =
      s / 4 + e * (hill (σ * turnPart θ) + 0 - hill (turnPart θ - θ)) by ring, hsq _ hH]
    ring
  · have hA : windAlong σ (turnLen + θ) = σ * turnLen - σ * (turnPart θ - θ) := by
      rw [windAlong, turnPart_of_ge (u := turnLen + θ) (by linarith [hθ.1]), add_sub_cancel_left]
      ring
    have hX : windAcross (turnLen + θ) = -turnPart θ := by
      rw [windAcross, turnPart_of_ge (u := turnLen + θ) (by linarith [hθ.1]), add_sub_cancel_left]
      ring
    have hy : |-(σ * (turnPart θ - θ))| ≤ 3 := by
      rw [abs_neg, abs_mul, hσ, one_mul, abs_of_nonneg hg2.1]; exact hg2.2
    have hH := abs_windHeight_le hσ he (turnLen + θ)
    simp only [windHeight, hA, hX, sub_eq_add_neg (σ * turnLen), (hfar _ hy).2,
      hill_neg] at hH ⊢
    simp only [crossingMap, windTurn, Bool.false_eq_true, if_false]
    simp [compressLine_of_abs_le one_pos
      (show |-turnPart θ| ≤ 3 by rw [abs_neg, abs_of_nonneg hg0]; exact hg1)]
    simp only [hill_neg]
    rw [show s / 4 - e * (hill (turnPart θ) - hill (σ * (turnPart θ - θ))) =
      s / 4 + e * (hill (σ * (turnPart θ - θ)) - hill (turnPart θ)) by ring,
      hsq _ (by simpa [hill_neg] using hH)]
    have hcast : (σ * turnLen + -(σ * (turnPart θ - θ))) / 20 =
        -(σ * (turnPart θ - θ)) / 20 + σ * (2 * Real.pi) := by
      unfold turnLen
      ring
    obtain ⟨k, hk⟩ : ∃ k : ℤ, σ = k := by
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
      exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
    rw [hcast, hk, westPolarPoint_add_int_mul, neg_div]

/-- **The smoothed picture is the winding strand.** -/
theorem image_sideBand_zero {U : ℝ → ℝ} (hU : IsWindParam U) (hσ : |σ| = 1) (he : |e| = 1) :
    sideBand σ e U 0 '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1) =
      (sidePicture e \ crossingMap e '' standardBall) ∪
        crossingMap e '' (windTurn σ true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          windTurn σ false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hL := turnLen_gt
  obtain ⟨he1, he2⟩ := abs_le.1 he.le
  have hval : ∀ x s, sideBand σ e U 0 (x, s) = westPolarPoint (1 / 2 + windAcross (U x) / 20)
      (windAlong σ (U x) / 20) (windHeight σ e (U x) + s / 4) := fun x s => by
    simp [sideBand, sideRadius]
  have hmono := hU.strictMono
  have hU1 : U (-(13 / 20)) = -3 := by rw [hU.2.1 _ le_rfl]; norm_num
  have hU2 : U (-(7 / 20)) = 3 + turnLen := by rw [hU.2.2 _ le_rfl]; norm_num
  -- a point of the picture in the box is on one of the two ribbons
  have hbox : ∀ {r β z s : ℝ}, 0 ≤ r → z = e ∨ z = -e → s ∈ Icc (-1 : ℝ) 1 →
      westPolarPoint r β (z + s / 4) ∈ sidePicture e →
      westPolarPoint r β (z + s / 4) ∈ crossingMap e '' standardBall →
      (z = e ∧ r ∈ Icc (7 / 20 : ℝ) (13 / 20)) ∨
        (z = -e ∧ r = 1 / 2 ∧ ∃ t ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, β = t / 20 + k * (2 * Real.pi)) := by
    intro r β z s hr hz hs hmem hbox
    obtain ⟨q, hq | hq, hqe⟩ := (sidePicture_inter_crossingBox he).subset ⟨hmem, hbox⟩ <;>
      obtain ⟨⟨t, s'⟩, ⟨ht, hs'⟩, rfl⟩ := hq
    · simp only [crossingStrip, if_true] at hqe
      rw [crossingMap_radial he (abs_le.2 ht) (abs_le.2 hs')] at hqe
      obtain ⟨hr', hz', -⟩ := westPolarPoint_eq (by linarith [ht.1]) hr hqe
      refine Or.inl ⟨?_, by linarith [ht.1], by linarith [ht.2]⟩
      refine hz.resolve_right fun h => ?_
      rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    · simp only [crossingStrip, Bool.false_eq_true, if_false] at hqe
      rw [crossingMap_circle he (abs_le.2 hs')] at hqe
      obtain ⟨hr', hz', hk⟩ := westPolarPoint_eq (by norm_num) hr hqe
      refine Or.inr ⟨?_, hr'.symm, t, ht, hk.resolve_left (by norm_num)⟩
      refine hz.resolve_left fun h => ?_
      rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  apply Subset.antisymm
  · rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    rw [hval]
    rcases lt_or_ge x (-(13 / 20)) with h1 | h1
    · obtain ⟨hr, hA, hH⟩ := hU.outer (e := e) h1.le hσ
      rw [hr, hA, hH, zero_div]
      have hmem : westPolarPoint (-x) 0 (e + s / 4) ∈ sidePicture e :=
        Or.inl ⟨(x, s), ⟨hx, hs⟩, rfl⟩
      refine Or.inl ⟨hmem, fun hb => ?_⟩
      rcases hbox (by linarith) (Or.inl rfl) hs hmem hb with ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> linarith
    rcases lt_or_ge (-(7 / 20)) x with h2 | h2
    · obtain ⟨hr, hA, hH⟩ := hU.inner (e := e) h2.le hσ
      obtain ⟨k, hk⟩ : ∃ k : ℤ, σ = k := by
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
        exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
      rw [hr, hA, hH, show σ * turnLen / 20 = 0 + k * (2 * Real.pi) by
        rw [hk]; unfold turnLen; ring, westPolarPoint_add_int_mul]
      have hmem : westPolarPoint (-x) 0 (e + s / 4) ∈ sidePicture e :=
        Or.inl ⟨(x, s), ⟨hx, hs⟩, rfl⟩
      refine Or.inl ⟨hmem, fun hb => ?_⟩
      rcases hbox (by linarith [hx.2]) (Or.inl rfl) hs hmem hb with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
        linarith
    have hu1 : -3 ≤ U x := hU1 ▸ hmono.monotone h1
    have hu2 : U x ≤ 3 + turnLen := hU2 ▸ hmono.monotone h2
    rcases le_or_gt (U x) 3 with h3 | h3
    · refine Or.inr ⟨_, Or.inl (mem_image_of_mem _
        (show (U x, s) ∈ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) from ⟨⟨hu1, h3⟩, hs⟩)), ?_⟩
      exact (crossingMap_windTurn hσ he ⟨hu1, h3⟩ hs).1
    rcases le_or_gt (turnLen - 3) (U x) with h4 | h4
    · have hθ : U x - turnLen ∈ Icc (-3 : ℝ) 3 := ⟨by linarith, by linarith⟩
      refine Or.inr ⟨_, Or.inr (mem_image_of_mem _
        (show (U x - turnLen, s) ∈ (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) from ⟨hθ, hs⟩)), ?_⟩
      rw [(crossingMap_windTurn hσ he hθ hs).2, add_sub_cancel]
    · set u := U x
      have hA : windAlong σ u = σ * u := by
        rw [windAlong, turnPart_of_ge (u := u) (by linarith),
          turnPart_of_le (u := u - turnLen) (by linarith)]
        ring
      have hX : windAcross u = 0 := by
        rw [windAcross, turnPart_of_ge (u := u) (by linarith),
          turnPart_of_le (u := u - turnLen) (by linarith)]
        ring
      have hH : windHeight σ e u = -e := by
        rw [windHeight, hA, hX, hill_zero, ← mul_sub, hill_of_one_le (x := σ * u),
          hill_of_one_le (x := σ * (u - turnLen))]
        · ring
        · rw [abs_mul, hσ, one_mul, abs_of_nonpos (by linarith)]; linarith
        · rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith)]; linarith
      rw [hA, hX, hH, zero_div, add_zero]
      have hmem : westPolarPoint (1 / 2) (σ * u / 20) (-e + s / 4) ∈ sidePicture e :=
        Or.inr ⟨(σ * u / 20, s), ⟨trivial, hs⟩, rfl⟩
      refine Or.inl ⟨hmem, fun hb => ?_⟩
      rcases hbox (by norm_num) (Or.inr rfl) hs hmem hb with ⟨h, -⟩ | ⟨-, -, t, ht, k, hk⟩
      · rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> linarith
      · have e1 : σ * u - t = k * turnLen := by
          unfold turnLen
          linarith
        obtain ⟨t1, t2⟩ := ht
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
        · have hlo : (0 : ℝ) < k := by nlinarith
          have hhi : (k : ℝ) < 1 := by nlinarith
          have h5 : 0 < k := by exact_mod_cast hlo
          have h6 : k < 1 := by exact_mod_cast hhi
          omega
        · have hlo : (-1 : ℝ) < k := by nlinarith
          have hhi : (k : ℝ) < 0 := by nlinarith
          have h5 : (-1 : ℤ) < k := by exact_mod_cast hlo
          have h6 : k < 0 := by exact_mod_cast hhi
          omega
  · rintro x (⟨hS | hC, hn⟩ | ⟨q, hq | hq, rfl⟩)
    · obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ := hS
      by_cases hin : a ∈ Icc (-(13 / 20) : ℝ) (-(7 / 20))
      · refine absurd ⟨crossingStrip e true (20 * (-a - 1 / 2), s),
          crossingStrip_mem_standardBall he _ ⟨⟨by linarith [hin.2], by linarith [hin.1]⟩, hs⟩,
          ?_⟩ hn
        simp only [crossingStrip, if_true]
        rw [crossingMap_radial he (abs_le.2 ⟨by linarith [hin.2], by linarith [hin.1]⟩)
          (abs_le.2 hs)]
        congr 1
        ring
      refine ⟨(a, s), ⟨ha, hs⟩, ?_⟩
      rw [hval]
      rcases lt_or_ge a (-(13 / 20)) with h1 | h1
      · obtain ⟨hr, hA, hH⟩ := hU.outer (e := e) h1.le hσ
        rw [hr, hA, hH, zero_div]
      · have h2 : -(7 / 20) ≤ a := le_of_lt (not_le.1 fun h2 => hin ⟨h1, h2⟩)
        obtain ⟨hr, hA, hH⟩ := hU.inner (e := e) h2 hσ
        obtain ⟨k, hk⟩ : ∃ k : ℤ, σ = k := by
          rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
          exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
        rw [hr, hA, hH, show σ * turnLen / 20 = 0 + k * (2 * Real.pi) by
          rw [hk]; unfold turnLen; ring, westPolarPoint_add_int_mul]
    · obtain ⟨⟨β, s⟩, ⟨-, hs⟩, rfl⟩ := hC
      set k := ⌊σ * (20 * β) / turnLen⌋
      set u := σ * (20 * β) - k * turnLen with hu
      have hu0 : 0 ≤ u ∧ u < turnLen := by
        have h1 := Int.floor_le (σ * (20 * β) / turnLen)
        have h2 := Int.lt_floor_add_one (σ * (20 * β) / turnLen)
        rw [le_div_iff₀ (by linarith)] at h1
        rw [div_lt_iff₀ (by linarith)] at h2
        constructor <;> linarith
      have hβ : ∀ t : ℝ, ∀ j : ℤ, σ * u = t + j * turnLen →
          westPolarPoint (1 / 2) β (-e + s / 4) = westPolarPoint (1 / 2) (t / 20) (-e + s / 4) := by
        intro t j ht
        obtain ⟨l, hl⟩ : ∃ l : ℤ, σ = l := by
          rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
          exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩]
        have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
        rw [show β = t / 20 + ((j + l * k : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast
          rw [← hl]
          have : σ * u = 20 * β - σ * k * turnLen := by
            rw [hu]; linear_combination 20 * β * hσ2
          unfold turnLen at this ht
          linarith, westPolarPoint_add_int_mul]
      have hin : ∀ t : ℝ, t ∈ Icc (-3 : ℝ) 3 → ∀ j : ℤ, σ * u ≠ t + j * turnLen := by
        intro t ht j h
        refine hn ⟨crossingStrip e false (t, s),
          crossingStrip_mem_standardBall he _ ⟨ht, hs⟩, ?_⟩
        simp only [crossingStrip, Bool.false_eq_true, if_false]
        rw [crossingMap_circle he (abs_le.2 hs)]
        exact (hβ t j h).symm
      have h3 : 3 < u := not_le.1 fun h => hin (σ * u)
        (by rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> constructor <;> linarith) 0
        (by simp)
      have h4 : u < turnLen - 3 := not_le.1 fun h => by
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
        · exact hin (u - turnLen) ⟨by linarith, by linarith⟩ 1 (by push_cast; ring)
        · exact hin (turnLen - u) ⟨by linarith, by linarith⟩ (-1) (by push_cast; ring)
      obtain ⟨x, hx⟩ := hU.1.2.2 u
      have hx1 : -(13 / 20) ≤ x := hmono.le_iff_le.1 (by rw [hx, hU1]; linarith)
      have hx2 : x ≤ -(7 / 20) := hmono.le_iff_le.1 (by rw [hx, hU2]; linarith)
      refine ⟨(x, s), ⟨⟨by linarith, by linarith⟩, hs⟩, ?_⟩
      rw [hval, hx]
      have hA : windAlong σ u = σ * u := by
        rw [windAlong, turnPart_of_ge (u := u) (by linarith),
          turnPart_of_le (u := u - turnLen) (by linarith)]
        ring
      have hX : windAcross u = 0 := by
        rw [windAcross, turnPart_of_ge (u := u) (by linarith),
          turnPart_of_le (u := u - turnLen) (by linarith)]
        ring
      have hH : windHeight σ e u = -e := by
        rw [windHeight, hA, hX, hill_zero, ← mul_sub, hill_of_one_le (x := σ * u),
          hill_of_one_le (x := σ * (u - turnLen))]
        · ring
        · rw [abs_mul, hσ, one_mul, abs_of_nonpos (by linarith)]; linarith
        · rw [abs_mul, hσ, one_mul, abs_of_pos (by linarith)]; linarith
      rw [hA, hX, hH, zero_div, add_zero]
      exact (hβ (σ * u) 0 (by simp)).symm
    · obtain ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := hq
      obtain ⟨x, hx⟩ := hU.1.2.2 θ
      have hx1 : -(13 / 20) ≤ x := hmono.le_iff_le.1 (by rw [hx, hU1]; linarith [hθ.1])
      have hx2 : x ≤ -(7 / 20) := hmono.le_iff_le.1 (by rw [hx, hU2]; linarith [hθ.2])
      refine ⟨(x, s), ⟨⟨by linarith, by linarith⟩, hs⟩, ?_⟩
      rw [hval, hx, (crossingMap_windTurn hσ he hθ hs).1]
    · obtain ⟨⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := hq
      obtain ⟨x, hx⟩ := hU.1.2.2 (turnLen + θ)
      have hx1 : -(13 / 20) ≤ x := hmono.le_iff_le.1 (by rw [hx, hU1]; linarith [hθ.1])
      have hx2 : x ≤ -(7 / 20) := hmono.le_iff_le.1 (by rw [hx, hU2]; linarith [hθ.2])
      refine ⟨(x, s), ⟨⟨by linarith, by linarith⟩, hs⟩, ?_⟩
      rw [hval, hx, (crossingMap_windTurn hσ he hθ hs).2]

theorem quarterTurn_turnRibbon (d d' : Fin 4) (p : ℝ × ℝ) :
    quarterTurn (turnRibbon d d' p) = turnRibbon (d + 1) (d' + 1) p := by
  rw [quarterTurn_apply]
  ext k
  fin_cases k <;> simp [turnRibbon] <;> fin_cases d <;> fin_cases d' <;>
    simp [KauffmanSphere.axis] <;> ring

theorem windTurn_eq_turnRibbon :
    windTurn 1 true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      turnRibbon 0 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∧
      windTurn 1 false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
        turnRibbon 3 2 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∧
      windTurn (-1) true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
        turnRibbon 3 0 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∧
      windTurn (-1) false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
        turnRibbon 2 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [← turnRibbon_image_comm 3 0, ← turnRibbon_image_comm 2 1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine image_congr fun p _ => ?_ <;> ext k <;> fin_cases k <;>
    simp [windTurn, turnRibbon, turnPart, KauffmanSphere.axis] <;> ring

/-- **The two smoothings, turned so that the higher ribbon is over, are the two winding turns.** -/
theorem crossingTurn_image_smoothings (he : e = 1 ∨ e = -1) :
    crossingTurn e '' (ribbonASmoothing ∩ standardBall) =
        windTurn (-e) true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          windTurn (-e) false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∧
      crossingTurn e '' (ribbonBSmoothing ∩ standardBall) =
        windTurn e true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          windTurn e false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := windTurn_eq_turnRibbon
  rw [ribbonASmoothing_inter_standardBall, ribbonBSmoothing_inter_standardBall, image_union,
    image_union]
  rcases he with rfl | rfl
  · simp only [show crossingTurn 1 = id from funext fun p => if_pos rfl, image_id,
      h1, h2, h3, h4]
    exact ⟨union_comm _ _, union_comm _ _⟩
  · simp only [show crossingTurn (-1) = quarterTurn from funext fun p => if_neg (by norm_num),
      image_image, quarterTurn_turnRibbon, Fin.reduceAdd, neg_neg, h1, h2, h3, h4]
    rw [← turnRibbon_image_comm 3 0, ← turnRibbon_image_comm 2 1]
    exact ⟨union_comm _ _, rfl⟩

/-- The turned crossing ribbons are the two flat ribbons of the chart. -/
theorem crossingTurn_image_crossing (he : e = 1 ∨ e = -1) :
    crossingTurn e '' (ribbonCrossing ∩ standardBall) =
      crossingStrip e true '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        crossingStrip e false '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [ribbonCrossing_inter_standardBall, image_union]
  rcases he with rfl | rfl
  · simp only [show crossingTurn 1 = id from funext fun p => if_pos rfl, image_id]
    refine congrArg₂ (· ∪ ·) (image_congr fun p _ => ?_) (image_congr fun p _ => ?_) <;>
      ext k <;> fin_cases k <;> simp [crossingStrip, overRibbon, underRibbon]
  · simp only [show crossingTurn (-1) = quarterTurn from funext fun p => if_neg (by norm_num),
      image_image]
    rw [union_comm]
    congr 1
    · ext q
      constructor <;> rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ <;>
        refine ⟨(-t, s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩, ?_⟩ <;>
        ext k <;> fin_cases k <;>
          simp [crossingStrip, underRibbon, quarterTurn_apply, hill_neg]
    · refine image_congr fun p _ => ?_
      ext k
      fin_cases k <;> simp [crossingStrip, overRibbon, quarterTurn_apply]

end Skein.RogerYang.Quantum
