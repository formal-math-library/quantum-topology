import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Image
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Map

/-!
# The image of the slab map of a surface with bands

The image of the slab under the embedding of a band surface follows the half plane and the bands
at their levels.

## Main results

* `Canon.BandSurface.exists_slabMap`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function

namespace Canon

open SlabModel
open SurfaceStringLink (cylinderPoint cylinderPoint_height)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

namespace BandSurface

/-- A point of the line is over at most one column and far from the other holes. -/
private lemma sixth_le_norm_sub {h : ℕ} {z : ℂ} {j i : Fin h}
    (hz : |z.re - (holeCentre n j).re| ≤ 1 / 2) (hij : i ≠ j) :
    1 / 6 ≤ ‖z - holeCentre n i‖ := by
  have := one_le_abs_holeCentre_sub n hij
  have h2 := abs_sub_le (holeCentre n i).re z.re (holeCentre n j).re
  rw [abs_sub_comm (holeCentre n i).re z.re] at h2
  have h3 := Complex.abs_re_le_norm (z - holeCentre n i)
  rw [Complex.sub_re] at h3
  linarith

private lemma abs_re_sub_le {h : ℕ} (z : ℂ) (j : Fin h) :
    |z.re - (holeCentre n j).re| ≤ ‖z - holeCentre n j‖ := by
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

/-- The squared norm of a number as a sum of squares. -/
private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

namespace Profiles

variable {B : BandSurface I x} (D : B.Profiles)

private lemma mem_plane_image {z : ℂ} (hd : ∀ j, 1 / 6 ≤ ‖z - holeCentre n (h := B.numBands) j‖)
    (hc : z.im ≤ 1 / 256 ∨
      ∃ j : Fin B.numBands, |z.re - (holeCentre n j).re| ≤ 1 / 4 ∧ z.im ≤ 1) :
    z ∈ D.plane.toFun '' holeDomain n B.numBands :=
  ⟨z, fun j hj => by have := hd j; rw [hj, sub_self, norm_zero] at this; linarith,
    D.plane.eq_self z hd hc⟩

private lemma exists_point_eq {z : ℂ} (hz : z ∈ D.plane.toFun '' holeDomain n B.numBands) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : D.level.toFun (z, t) = u) :
    ∃ p ∈ slabDomain n B.numBands, D.point p = z ∧ D.height p = u := by
  obtain ⟨a, ha, rfl⟩ := hz
  have hPp : planeUnder (!₂[a.re, a.im, t] : V) = a := by
    rw [planeUnder_apply]; exact Complex.ext (by simp) (by simp)
  refine ⟨!₂[a.re, a.im, t], ⟨by simpa using ht, fun ⟨j, hj, hj'⟩ => ha j ?_⟩, ?_, ?_⟩
  · exact Complex.ext (by simpa [holeCentre_re] using hj) (by simpa [holeCentre_im] using hj')
  · show D.plane.toFun (planeUnder _) = _
    rw [hPp]
  · show D.level.toFun (D.plane.toFun (planeUnder _), _) = u
    rw [hPp]
    simpa using hu

private lemma disc_mem {p : V} (hp : p ∈ slabDomain n B.numBands) (hy : (D.point p).im < 5 / 64) :
    cylinderPoint (B.disc (D.discPoint p)) (D.height p) ∈ D.embedding '' slabDomain n B.numBands :=
  ⟨p, hp, by rw [embedding, D.shadow_eq_disc hp hy]⟩

private lemma band_point_mem {p : V} (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hX : |(D.point p).re - (holeCentre n j).re| < 1 / 3) (hy : 3 / 64 < (D.point p).im) :
    cylinderPoint (B.band j (D.bandPoint j p)) (D.height p) ∈
      D.embedding '' slabDomain n B.numBands :=
  ⟨p, hp, by rw [embedding, D.shadow_eq_band hp j hX hy]⟩

private lemma strictMono_rise (a : ℝ) : StrictMono fun y => D.rise.toFun (a, y) :=
  strictMono_of_deriv_pos (D.rise.deriv_pos a)

/-- A point of the image over the half plane comes from a low point. -/
private lemma exists_low_point {w : ℂ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w.im ≤ 1)
    (hT : cylinderPoint (B.disc w) u ∈ D.embedding '' slabDomain n B.numBands) :
    ∃ p ∈ slabDomain n B.numBands, (D.point p).im ≤ 1 / 16 ∧ D.discPoint p = w ∧
      D.height p = u := by
  obtain ⟨p, hp, hpa⟩ := hT
  have he : D.height p = u := by
    rw [← cylinderPoint_height (D.shadow p) (Ioo_subset_Icc_self (D.height_mem hp)),
      ← cylinderPoint_height (B.disc w) (Ioo_subset_Icc_self hu)]
    exact congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hpa
  have hg : D.shadow p = B.disc w := congrArg Prod.fst hpa
  rcases le_or_gt (D.point p).im (1 / 16) with hy | hy
  · rw [D.shadow_eq_disc hp (by linarith)] at hg
    exact ⟨p, hp, hy, B.disc_injective hg, he⟩
  · obtain ⟨j, -, hgj⟩ := D.exists_shadow_eq_band hp hy
    rw [hgj] at hg
    exact absurd hg (B.band_disc j _ (D.bandPoint_mem hp j (by linarith))
      (D.bandPoint_re_mem hp j hy) w hw)

/-- A risen point lies over a column at the level of its band. -/
private lemma exists_risen_column {p : V} (hp : p ∈ slabDomain n B.numBands)
    (hm : 1 / 4 < (D.discPoint p).im) :
    ∃ j, |(D.point p).re - (holeCentre n (h := B.numBands) j).re| < 1 / 3 ∧
      D.height p ∈ bandHeights j := by
  replace hm : 1 / 4 < D.rise.toFun ((D.point p).re, (D.point p).im) := hm
  obtain ⟨j, hj⟩ :
      ∃ j : Fin B.numBands, |(D.point p).re - (holeCentre n j).re| < 1 / 3 := by
    by_contra hc
    push Not at hc
    rw [D.rise.eq_outside _ _ fun j => le_trans (by norm_num) (hc j)] at hm
    obtain ⟨j, hj⟩ := D.plane.exists_column _ (planeUnder_mem hp)
      (show 1 / 128 ≤ (D.point p).im by linarith)
    exact absurd hj (hc j).not_gt
  exact ⟨j, hj, D.level.mem_bandHeights _ j hj.le hm.le _ hp.1⟩

/-- A point risen above `2 / 3` is off the middle of its column. -/
private lemma twelfth_le_abs {p : V} (hp : p ∈ slabDomain n B.numBands) (j : Fin B.numBands)
    (hm : 2 / 3 < (D.discPoint p).im) :
    1 / 12 ≤ |(D.point p).re - (holeCentre n j).re| ∨ 1 / 16 < (D.point p).im := by
  by_contra hc
  push Not at hc
  replace hm : 2 / 3 < D.rise.toFun ((D.point p).re, (D.point p).im) := hm
  have hn : (1 / 8 : ℝ) ^ 2 < ‖D.point p - holeCentre n j‖ ^ 2 :=
    pow_lt_pow_left₀ (D.plane.lt_dist _ (planeUnder_mem hp) j) (by norm_num) two_ne_zero
  rw [norm_sq_eq, Complex.sub_re, Complex.sub_im, holeCentre_im, sub_zero] at hn
  have hneg : (D.point p).im < -(93 / 1000) := by
    nlinarith [hc.1, hc.2, sq_abs ((D.point p).re - (holeCentre n j).re),
      abs_nonneg ((D.point p).re - (holeCentre n j).re)]
  rw [D.rise.eq_lifted _ _ j (by linarith [hc.1]) (by linarith)] at hm
  linarith

/-- The foot to which a point at the level of a band is twisted. -/
private lemma exists_foot {p : V} {j : Fin B.numBands}
    (hX : |(D.point p).re - (holeCentre n j).re| < 1 / 3) (hu : D.height p ∈ bandHeights j)
    (hX' : 1 / 12 ≤ |(D.point p).re - (holeCentre n j).re|) :
    ∃ b : Bool,
      (D.point p).re = (holeCentre n j).re + cond b |(D.point p).re - (holeCentre n j).re|
        (-|(D.point p).re - (holeCentre n j).re|) ∧
      (D.discPoint p).re = B.foot j b + cond b B.width (-B.width) *
        bandCoord |(D.point p).re - (holeCentre n j).re| := by
  obtain ⟨hl, hr⟩ :=
    D.twist.eq_foot j _ hu ((D.point p).re - (holeCentre n j).re) (by linarith)
  rw [add_sub_cancel] at hl hr
  rcases le_abs'.1 hX' with hs | hs
  · refine ⟨false, ?_, ?_⟩
    · rw [abs_of_neg (by linarith)]; simp
    · show D.twist.toFun ((D.point p).re, D.height p) = _
      rw [hl hs, abs_of_neg (by linarith)]
      simp [sub_eq_add_neg]
  · refine ⟨true, ?_, ?_⟩
    · rw [abs_of_pos (by linarith)]; simp
    · show D.twist.toFun ((D.point p).re, D.height p) = _
      rw [hr hs, abs_of_pos (by linarith)]
      simp

private lemma abs_sub_foot_lt {w : ℂ} {j : Fin B.numBands} {b : Bool} {ρ : ℝ}
    (hre : w.re = B.foot j b + cond b B.width (-B.width) * bandCoord ρ) :
    |w.re - B.foot j b| < B.width := by
  obtain ⟨h1, h2⟩ := bandCoord_mem ρ
  rw [hre, add_sub_cancel_left, abs_lt]
  cases b <;> simp only [cond] <;> constructor <;> nlinarith [B.width_pos]

lemma lower_mem (w : ℂ) (hw : w.im ≤ 1 / 16) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cylinderPoint (B.disc w) u ∈ D.embedding '' slabDomain n B.numBands := by
  obtain ⟨a, ha⟩ := D.twist.surjective u w.re
  obtain ⟨y, hy, hmy, hycol⟩ := D.rise.exists_low a w.im hw
  have hd : ∀ j : Fin B.numBands, 1 / 6 ≤ ‖(⟨a, y⟩ : ℂ) - holeCentre n j‖ := fun j => by
    rcases le_or_gt |a - (holeCentre n j).re| (1 / 5) with hc | hc
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [Complex.sub_im, holeCentre_im, sub_zero]
      exact le_trans (by linarith [hycol j hc]) (neg_le_abs _)
    · exact le_trans (by linarith) (abs_re_sub_le _ j)
  obtain ⟨p, hp, hqp, hep⟩ := D.exists_point_eq (D.mem_plane_image hd (Or.inl hy)) hu
    (D.level.eq_self _ _ (show D.rise.toFun (a, y) ≤ 1 / 8 by linarith))
  have := D.disc_mem hp (by rw [hqp]; show y < 5 / 64; linarith)
  rwa [hep, show D.discPoint p = w from
    Complex.ext (by simp only [discPoint, hqp, hep]; exact ha)
      (by simp only [discPoint, hqp]; exact hmy)] at this

private lemma foot_mem (j : Fin B.numBands) (b : Bool) (w : ℂ)
    (hre : |w.re - B.foot j b| < B.width / 2) (him : w.im ∈ Ioc (1 / 16 : ℝ) 1) {u : ℝ}
    (hu : u ∈ bandHeights j) : cylinderPoint (B.disc w) u ∈
      D.embedding '' slabDomain n B.numBands := by
  have hb : |((cond b (w.re - B.foot j b) (B.foot j b - w.re))) / B.width| < 1 / 2 := by
    rw [abs_div, abs_of_pos B.width_pos, div_lt_iff₀ B.width_pos]
    cases b <;> simp only [cond] <;> [rw [abs_sub_comm]; skip] <;> linarith
  obtain ⟨ρ, hρ, hτ⟩ := exists_bandCoord_eq hb
  set X : ℝ := cond b ρ (-ρ) with hXdef
  have habs : |X| = ρ := by
    cases b <;> simp [hXdef, abs_of_pos (show (0 : ℝ) < ρ by linarith [hρ.1])]
  obtain ⟨y₀, hy₀, hm₀, -⟩ := D.rise.exists_low ((holeCentre n j).re + X) (1 / 16) le_rfl
  obtain ⟨y, hy, hmy⟩ := intermediate_value_Icc (show y₀ ≤ 1 / 16 by linarith)
    (D.rise.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show w.im ∈ Icc (D.rise.toFun ((holeCentre n j).re + X, y₀))
        (D.rise.toFun ((holeCentre n j).re + X, 1 / 16)) by
      rw [hm₀, D.rise.eq_of_le _ _ (by norm_num)]
      constructor <;> linarith [him.1, him.2])
  set z : ℂ := ⟨(holeCentre n j).re + X, y⟩ with hz
  have hXz : z.re - (holeCentre n j).re = X := by simp [hz]
  have hd : ∀ i : Fin B.numBands, 1 / 6 ≤ ‖z - holeCentre n i‖ := fun i => by
    by_cases hij : i = j
    · rw [hij]; exact le_trans (by rw [hXz, habs]; linarith [hρ.1]) (abs_re_sub_le z j)
    · exact sixth_le_norm_sub (by rw [hXz, habs]; linarith [hρ.2]) hij
  obtain ⟨t, ht, het⟩ := D.level.exists_eq z j (by rw [hXz, habs]; linarith [hρ.2]) u hu
  obtain ⟨p, hp, hqp, hep⟩ := D.exists_point_eq
    (D.mem_plane_image hd (Or.inr ⟨j, by rw [hXz, habs]; linarith [hρ.2], by
      show y ≤ 1
      linarith [hy.2]⟩)) ht het
  have := D.disc_mem hp (by rw [hqp]; show y < 5 / 64; linarith [hy.2])
  obtain ⟨hl, hr⟩ := D.twist.eq_foot j u hu X (by rw [habs]; linarith [hρ.2])
  rwa [hep, show D.discPoint p = w from ?_] at this
  refine Complex.ext ?_ ?_ <;> simp only [discPoint, hqp, hep, hz]
  · cases b <;> simp only [hXdef, cond] at hl hr hτ ⊢
    · rw [hl (by linarith [hρ.1]), neg_neg, hτ]
      field_simp [B.width_pos.ne']
      ring
    · rw [hr (by linarith [hρ.1]), hτ]
      field_simp [B.width_pos.ne']
      ring
  · exact hmy

private lemma band_mem (j : Fin B.numBands) (z : ℂ) (hs : z.re ∈ Ioo (0 : ℝ) 1)
    (hu' : |z.im| < 1 / 2) {u : ℝ} (hu : u ∈ bandHeights j) :
    cylinderPoint (B.band j z) u ∈ D.embedding '' slabDomain n B.numBands := by
  obtain ⟨ρ, hρ, hτ⟩ := exists_bandCoord_eq hu'
  obtain ⟨a, haR, hΛa, hare, hanorm, haim⟩ := D.arch.exists_point ⟨z.re, ρ⟩
    ⟨by simp only; linarith [hs.1], by simp only; linarith [hs.2]⟩
    (by simp only; linarith [hρ.1])
  simp only at hare hanorm haim
  set c := holeCentre n j with hc
  have hXa : (a + c).re - c.re = a.re := by simp
  have hd : ∀ i : Fin B.numBands, 1 / 6 ≤ ‖a + c - holeCentre n i‖ := fun i => by
    by_cases hij : i = j
    · rw [hij, hc, add_sub_cancel_right]; linarith [hρ.1]
    · exact sixth_le_norm_sub (by rw [← hc, hXa]; linarith [hρ.2]) hij
  obtain ⟨t, ht, het⟩ := D.level.exists_eq (a + c) j (by rw [← hc, hXa]; linarith [hρ.2]) u hu
  obtain ⟨p, hp, hqp, hep⟩ := D.exists_point_eq
    (D.mem_plane_image hd (Or.inr ⟨j, by rw [← hc, hXa]; linarith [hρ.2],
      by simp [hc, holeCentre_im]; linarith [hρ.2]⟩)) ht het
  have := D.band_point_mem hp j (by rw [hqp, ← hc, hXa]; linarith [hρ.2])
    (by rw [hqp]; simpa [hc, holeCentre_im] using haR.1)
  rwa [hep, show D.bandPoint j p = z from ?_] at this
  refine Complex.ext ?_ ?_ <;> simp only [bandPoint, hqp, hc, add_sub_cancel_right, hΛa]
  exact hτ

private lemma cases_embedding (p : V) (hp : p ∈ slabDomain n B.numBands) :
    (∃ w u, w.im ≤ 1 ∧ u ∈ Ioo (0 : ℝ) 1 ∧ D.embedding p = cylinderPoint (B.disc w) u ∧
      (1 / 4 < w.im → ∃ q, u ∈ bandHeights q ∧
        (2 / 3 < w.im → ∃ b, |w.re - B.foot q b| < B.width))) ∨
    ∃ q z u, z ∈ bandStrip ∧ z.re ∈ Ioo (0 : ℝ) 1 ∧ u ∈ bandHeights q ∧
      D.embedding p = cylinderPoint (B.band q z) u := by
  rcases le_or_gt (D.point p).im (1 / 16) with hy | hy
  · refine Or.inl ⟨D.discPoint p, D.height p, D.discPoint_im_le hy, D.height_mem hp, ?_,
      fun h4 => ?_⟩
    · rw [embedding, D.shadow_eq_disc hp (by linarith)]
    obtain ⟨j, hX, hu⟩ := D.exists_risen_column hp h4
    refine ⟨j, hu, fun h23 => ?_⟩
    obtain ⟨b, -, hre⟩ :=
      D.exists_foot hX hu ((D.twelfth_le_abs hp j h23).resolve_right hy.not_gt)
    exact ⟨b, abs_sub_foot_lt hre⟩
  · obtain ⟨j, hX, hgj⟩ := D.exists_shadow_eq_band hp hy
    exact Or.inr ⟨j, D.bandPoint j p, D.height p, D.bandPoint_mem hp j (by linarith),
      D.bandPoint_re_mem hp j hy, D.height_mem_bandHeights hp j hX (by linarith),
      by rw [embedding, hgj]⟩

private lemma squeeze_foot_mem (j : Fin B.numBands) (b : Bool) (w : ℂ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (him : w.im ∈ Ioc (2 / 3 : ℝ) 1)
    (hw : |w.re - B.foot j b| < B.width) (hT : cylinderPoint (B.disc w) u ∈
      D.embedding '' slabDomain n B.numBands)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    cylinderPoint (B.disc ⟨B.foot j b + c * (w.re - B.foot j b), w.im⟩) u ∈
      D.embedding '' slabDomain n B.numBands := by
  obtain ⟨p, hp, hy, rfl, rfl⟩ := D.exists_low_point hu him.2 hT
  obtain ⟨i, hX, hui⟩ := D.exists_risen_column hp (lt_trans (by norm_num) him.1)
  have hρ12 := (D.twelfth_le_abs hp i him.1).resolve_right hy.not_gt
  obtain ⟨b', hqre, hre⟩ := D.exists_foot hX hui hρ12
  obtain ⟨rfl, rfl⟩ : j = i ∧ b = b' := Prod.mk.injEq .. ▸
    (B.eq_of_abs_sub_foot_lt (a := (j, b)) (b := (i, b')) hw (abs_sub_foot_lt hre))
  set ρ := |(D.point p).re - (holeCentre n j).re| with hρdef
  have hqX : |(D.point p).re - (holeCentre n j).re| = ρ := rfl
  obtain ⟨ρ', hρ', hτ'⟩ := exists_bandCoord_mul (ρ := ρ) hc
  have hρ'1 : 1 / 12 ≤ ρ' := le_trans (le_min hρ12 (by norm_num)) hρ'.1
  have hρ'2 : ρ' < 1 / 3 := lt_of_le_of_lt hρ'.2 (max_lt hX (by norm_num))
  have hm23 : 2 / 3 < D.rise.toFun ((D.point p).re, (D.point p).im) := him.1
  -- over the moved point of the line, the point at the same rise
  set a' := (holeCentre n j).re + cond b ρ' (-ρ') with ha'
  obtain ⟨y₀, hy₀, hm₀, -⟩ := D.rise.exists_low a' (1 / 16) le_rfl
  obtain ⟨y, hy', hmy⟩ := intermediate_value_Icc (show y₀ ≤ 1 / 16 by linarith)
    (D.rise.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show D.rise.toFun ((D.point p).re, (D.point p).im) ∈
        Icc (D.rise.toFun (a', y₀)) (D.rise.toFun (a', 1 / 16)) by
      rw [hm₀, D.rise.eq_of_le a' (1 / 16) (by norm_num)]
      exact ⟨by linarith, le_trans (D.discPoint_im_le hy) (by norm_num)⟩)
  set z : ℂ := ⟨a', y⟩ with hz
  have hzX : |z.re - (holeCentre n j).re| = ρ' := by
    cases b <;> simp [hz, ha', abs_of_pos (show (0 : ℝ) < ρ' by linarith)]
  have hmz : D.rise.toFun (z.re, y) = D.rise.toFun ((D.point p).re, (D.point p).im) := hmy
  have hzmem : z ∈ D.plane.toFun '' holeDomain n B.numBands := by
    have himg : D.point p ∈ D.plane.toFun '' holeDomain n B.numBands :=
      ⟨_, planeUnder_mem hp, rfl⟩
    rcases lt_or_ge ‖z - holeCentre n j‖ (1 / 6) with hd | hd
    · have h6 : ρ' < 1 / 6 := lt_of_le_of_lt (hzX ▸ abs_re_sub_le z j) hd
      have hρle : ρ ≤ ρ' := by rcases mem_uIcc.1 hρ' with h' | h' <;> linarith [h'.1, h'.2]
      have hyq : y = (D.point p).im := (D.strictMono_rise z.re).injective
        (show D.rise.toFun (z.re, y) = D.rise.toFun (z.re, (D.point p).im) by
          rw [hmz, D.rise.eq_middle _ z.re _ j (by linarith) (by rw [hzX]; linarith)])
      refine D.plane.mem_image_of_dist_le _ himg j z ?_ hd
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sq_eq, norm_sq_eq]
      simp only [Complex.sub_re, Complex.sub_im, holeCentre_im, sub_zero]
      rw [show z.im = (D.point p).im from hyq]
      exact add_le_add_left (sq_le_sq.2 (by rw [hzX]; exact hρle)) _
    · have hall : ∀ k, 1 / 6 ≤ ‖z - holeCentre n k‖ := fun k => by
        by_cases hkj : k = j
        · rw [hkj]; exact hd
        · exact sixth_le_norm_sub (by rw [hzX]; linarith) hkj
      rcases le_or_gt ρ' (1 / 4) with hle | hlt
      · exact D.mem_plane_image hall
          (Or.inr ⟨j, by rw [hzX]; exact hle, show y ≤ 1 by linarith [hy'.2]⟩)
      · have hρle : ρ' ≤ ρ := by rcases mem_uIcc.1 hρ' with h' | h' <;> linarith [h'.1, h'.2]
        have hout : ∀ {a : ℝ}, 1 / 4 ≤ |a - (holeCentre n j).re| →
            |a - (holeCentre n j).re| ≤ 1 / 2 →
            ∀ k : Fin B.numBands, 1 / 4 ≤ |a - (holeCentre n k).re| := by
          intro a h1 h2 k
          by_cases hkj : k = j
          · rw [hkj]; exact h1
          · have := one_le_abs_holeCentre_sub n hkj
            have h3 := abs_sub_le (holeCentre n k).re a (holeCentre n j).re
            rw [abs_sub_comm (holeCentre n k).re a] at h3
            linarith
        have hyq : y = (D.point p).im := by
          have := hmz
          rw [D.rise.eq_outside _ _ (hout (by rw [hzX]; linarith) (by rw [hzX]; linarith)),
            D.rise.eq_outside _ _ (hout (by linarith) (by linarith))] at this
          linarith
        exact D.plane.mem_image_of_le _ himg z hall hyq.le
          (Or.inr ⟨j, by rw [hzX]; exact hρle, by linarith⟩)
  obtain ⟨t, ht, het⟩ := D.level.exists_eq z j (by rw [hzX]; linarith) _ hui
  obtain ⟨p', hp', hqp', hep'⟩ := D.exists_point_eq hzmem ht het
  have := D.disc_mem hp' (by rw [hqp']; show y < 5 / 64; linarith [hy'.2])
  rwa [hep', show D.discPoint p' = _ from ?_] at this
  obtain ⟨hl, hr⟩ := D.twist.eq_foot j (D.height p) hui (cond b ρ' (-ρ'))
    (by cases b <;> simp [abs_of_pos (show (0 : ℝ) < ρ' by linarith)] <;> linarith)
  refine Complex.ext ?_ ?_
  · show D.twist.toFun ((D.point p').re, D.height p') = _
    rw [hqp', hep', hre]
    cases b <;> simp only [hz, ha', cond] at hl hr ⊢
    · rw [hl (by linarith), neg_neg, hτ']; ring
    · rw [hr hρ'1, hτ']; ring
  · show D.rise.toFun ((D.point p').re, (D.point p').im) = (D.discPoint p).im
    rw [hqp']
    exact hmz

private lemma squeeze_band_mem (j : Fin B.numBands) (z : ℂ) {u : ℝ} (hu : u ∈ bandHeights j)
    (hz : z ∈ bandStrip) (hs : z.re ∈ Ioo (0 : ℝ) 1)
    (hT : cylinderPoint (B.band j z) u ∈
      D.embedding '' slabDomain n B.numBands) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    cylinderPoint (B.band j ⟨z.re, c * z.im⟩) u ∈ D.embedding '' slabDomain n B.numBands := by
  obtain ⟨p, hp, hpa⟩ := hT
  have hu1 := bandHeights_subset j hu
  have he : D.height p = u := by
    rw [← cylinderPoint_height (D.shadow p) (Ioo_subset_Icc_self (D.height_mem hp)),
      ← cylinderPoint_height (B.band j z) (show u ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [hu1.1], by linarith [hu1.2]⟩)]
    exact congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hpa
  have hg : D.shadow p = B.band j z := congrArg Prod.fst hpa
  have hy : 1 / 16 < (D.point p).im := by
    by_contra hc'
    push Not at hc'
    rw [D.shadow_eq_disc hp (by linarith)] at hg
    exact B.band_disc j z hz hs _ (D.discPoint_im_le hc') hg.symm
  obtain ⟨i, hX, hgi⟩ := D.exists_shadow_eq_band hp hy
  obtain rfl : i = j :=
    eq_of_mem_bandHeights (he ▸ D.height_mem_bandHeights hp i hX (by linarith)) hu
  rw [hgi] at hg
  have hw := B.band_injOn i (D.bandPoint_mem hp i (by linarith)) hz hg
  have hR := D.sub_mem_archRegion hp i (by linarith)
  obtain ⟨c₀, d, o', hd0, hcd, ho, hzq, hray⟩ := D.arch.exists_ray _ hR
  set ρ := (D.arch.toFun (D.point p - holeCentre n i)).im
  have hρ0 : 0 < ρ := (D.arch.mem_strip _ hR).2
  obtain ⟨ρ', hρ', hτ'⟩ := exists_bandCoord_mul (ρ := ρ) hc
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le (lt_min hρ0 (by norm_num)) hρ'.1
  set z' : ℂ := ⟨-(ρ' * c₀), o' + ρ' * d⟩ with hz'
  have hqre : (D.point p).re - (holeCentre n i).re = -(ρ * c₀) := by
    simpa using congrArg Complex.re hzq
  have hqim : (D.point p).im = o' + ρ * d := by
    simpa [holeCentre_im] using congrArg Complex.im hzq
  have ho0 : (0 : ℝ) ≤ o' := by linarith [ho.1]
  have hnz : ρ ≤ ρ' → ‖D.point p - holeCentre n i‖ ≤ ‖z'‖ := fun hle => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq, norm_sq_eq, Complex.sub_re, Complex.sub_im, holeCentre_im, sub_zero, hqre,
      hqim]
    simp only [hz']
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) hd0) ho0,
      mul_le_mul hle hle hρ0.le hρ'0.le]
  have hnρ : ρ' ≤ ‖z'‖ := by
    refine (pow_le_pow_iff_left₀ hρ'0.le (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq]
    simp only [hz']
    nlinarith [mul_nonneg (mul_nonneg hρ'0.le hd0) ho0, sq_nonneg o']
  have hz'R : z' ∈ archRegion := by
    refine ⟨show 3 / 64 < o' + ρ' * d by linarith [ho.1, mul_nonneg hρ'0.le hd0], ?_⟩
    rcases mem_uIcc.1 hρ' with h' | h'
    · exact lt_of_lt_of_le hR.2 (hnz h'.1)
    · linarith [h'.1]
  have hc1 : |c₀| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have habs : |z'.re| = ρ' * |c₀| := by
    show |(-(ρ' * c₀))| = _
    rw [abs_neg, abs_mul, abs_of_pos hρ'0]
  have hqabs : |(D.point p).re - (holeCentre n i).re| = ρ * |c₀| := by
    rw [hqre, abs_neg, abs_mul, abs_of_pos hρ0]
  have hXz : (z' + holeCentre n i).re - (holeCentre n i).re = z'.re := by simp
  have hX3 : |z'.re| < 1 / 3 := by
    rw [habs]
    rcases mem_uIcc.1 hρ' with h' | h'
    · nlinarith [h'.2, abs_nonneg c₀]
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h'.2 (abs_nonneg _)) (hqabs ▸ hX)
  have hzmem : z' + holeCentre n i ∈ D.plane.toFun '' holeDomain n B.numBands := by
    have himg : D.point p ∈ D.plane.toFun '' holeDomain n B.numBands :=
      ⟨_, planeUnder_mem hp, rfl⟩
    rcases lt_or_ge ‖z'‖ (1 / 6) with hd | hd
    · refine D.plane.mem_image_of_dist_le _ himg i _ ?_ (by rwa [add_sub_cancel_right])
      rw [add_sub_cancel_right]
      refine hnz ?_
      rcases mem_uIcc.1 hρ' with h' | h' <;> linarith [h'.1, h'.2]
    · have hall : ∀ k, 1 / 6 ≤ ‖z' + holeCentre n i - holeCentre n k‖ := fun k => by
        by_cases hki : k = i
        · rwa [hki, add_sub_cancel_right]
        · exact sixth_le_norm_sub (by rw [hXz]; linarith) hki
      rcases mem_uIcc.1 hρ' with h' | h'
      · refine D.mem_plane_image hall (Or.inr ⟨i, ?_, ?_⟩)
        · rw [hXz, habs]
          nlinarith [abs_nonneg c₀, h'.2]
        · rw [Complex.add_im, holeCentre_im, add_zero]
          show o' + ρ' * d ≤ 1
          nlinarith [ho.2, h'.2, sq_nonneg c₀]
      · refine D.plane.mem_image_of_le _ himg _ hall ?_ (Or.inr ⟨i, ?_, by linarith⟩)
        · rw [Complex.add_im, holeCentre_im, add_zero, hqim]
          exact add_le_add_right (mul_le_mul_of_nonneg_right h'.2 hd0) _
        · rw [hXz, habs, hqabs]
          exact mul_le_mul_of_nonneg_right h'.2 (abs_nonneg _)
  obtain ⟨t, ht, het⟩ :=
    D.level.exists_eq (z' + holeCentre n i) i (by rw [hXz]; linarith) u hu
  obtain ⟨p', hp', hqp', hep'⟩ := D.exists_point_eq hzmem ht het
  have := D.band_point_mem hp' i (by rw [hqp', hXz]; exact hX3)
    (by rw [hqp', Complex.add_im, holeCentre_im, add_zero]; exact hz'R.1)
  rwa [hep', show D.bandPoint i p' = _ from ?_] at this
  simp only [bandPoint, hqp', add_sub_cancel_right]
  rw [show D.arch.toFun z' = _ from hray ρ' hρ'0 hz'R]
  show (⟨_, bandCoord ρ'⟩ : ℂ) = _
  rw [hτ', ← hw]
  rfl

private lemma descend_mem (w : ℂ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w.im ≤ 1)
    (hT : cylinderPoint (B.disc w) u ∈ D.embedding '' slabDomain n B.numBands)
    (hcase : w.im ≤ 73 / 100 ∨
      ∀ q b, |w.re - B.foot q b| < B.width → |w.re - B.foot q b| < B.width / 2)
    {v : ℝ} (hv : v ≤ w.im) : cylinderPoint (B.disc ⟨w.re, v⟩) u ∈
      D.embedding '' slabDomain n B.numBands := by
  obtain ⟨p, hp, hy, rfl, rfl⟩ := D.exists_low_point hu hw hT
  rcases le_or_gt v (1 / 16) with hv' | hv'
  · exact D.lower_mem _ hv' hu
  obtain ⟨y₀, hy₀, hm₀, -⟩ := D.rise.exists_low (D.point p).re (1 / 16) le_rfl
  have hvm : v ≤ D.rise.toFun ((D.point p).re, (D.point p).im) := hv
  obtain ⟨y, hy', hmy⟩ := intermediate_value_Icc
    (show y₀ ≤ (D.point p).im from (D.strictMono_rise (D.point p).re).le_iff_le.1
      (show D.rise.toFun ((D.point p).re, y₀) ≤ D.rise.toFun ((D.point p).re, (D.point p).im) by
        linarith))
    (D.rise.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show v ∈ Icc (D.rise.toFun ((D.point p).re, y₀))
        (D.rise.toFun ((D.point p).re, (D.point p).im)) from ⟨by linarith, hvm⟩)
  set z : ℂ := ⟨(D.point p).re, y⟩ with hz
  have himg : D.point p ∈ D.plane.toFun '' holeDomain n B.numBands :=
    ⟨_, planeUnder_mem hp, rfl⟩
  have hzmem : z ∈ D.plane.toFun '' holeDomain n B.numBands := by
    by_cases hall : ∀ j : Fin B.numBands, 1 / 6 ≤ ‖z - holeCentre n j‖
    · exact D.plane.mem_image_of_le _ himg z hall hy'.2 (Or.inl rfl)
    obtain ⟨j, hd⟩ := not_forall.1 hall
    rw [not_le] at hd
    have hX : |(D.point p).re - (holeCentre n j).re| < 1 / 6 :=
      lt_of_le_of_lt (abs_re_sub_le z j) hd
    have hneg : (D.point p).im ≤ -(1 / 100) := by
      by_contra hc
      push Not at hc
      have h74 := D.strictMono_rise (D.point p).re hc
      simp only at h74
      rw [D.rise.eq_lifted _ _ j (by linarith) le_rfl] at h74
      have hm74 : 74 / 100 ≤ (D.discPoint p).im := by
        show 74 / 100 ≤ D.rise.toFun ((D.point p).re, (D.point p).im)
        linarith
      have hm : 2 / 3 < (D.discPoint p).im := by linarith
      obtain ⟨i, hXi, hui⟩ := D.exists_risen_column hp (by linarith)
      obtain rfl : i = j := eq_of_abs_sub_holeCentre_lt n hXi (by linarith)
      obtain ⟨b, -, hre⟩ :=
        D.exists_foot hXi hui ((D.twelfth_le_abs hp i hm).resolve_right hy.not_gt)
      rcases hcase with h23 | hcore
      · linarith
      · have h2 := hcore i b (abs_sub_foot_lt hre)
        have hρ18 : bandCoord |(D.point p).re - (holeCentre n i).re| < -(1 / 2) := by
          rw [← bandCoord_eighteen]
          exact strictMono_of_deriv_pos deriv_bandCoord_pos (by linarith)
        rw [hre, add_sub_cancel_left, abs_lt] at h2
        cases b <;> simp only [cond] at h2 <;> nlinarith [h2.1, h2.2, B.width_pos]
    refine D.plane.mem_image_of_dist_le _ himg j z ?_ hd
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq, norm_sq_eq]
    simp only [Complex.sub_re, Complex.sub_im, holeCentre_im, sub_zero, hz]
    nlinarith [hy'.2]
  obtain ⟨t, ht, het⟩ := D.level.exists_eq_of_le (D.point p) z rfl
    (show D.rise.toFun ((D.point p).re, y) ≤ _ from le_of_eq_of_le hmy hvm) (p 2) hp.1
  obtain ⟨p', hp', hqp', hep'⟩ := D.exists_point_eq hzmem ht (u := D.height p) het
  have := D.disc_mem hp' (by rw [hqp']; show y < 5 / 64; linarith [hy'.2])
  rwa [hep', show D.discPoint p' = ⟨(D.discPoint p).re, v⟩ from
    Complex.ext (by simp only [discPoint, hqp', hep', hz])
      (by simp only [discPoint, hqp']; exact hmy)] at this

/-- The image of the slab follows the half plane and the bands. -/
theorem isBandImage : B.IsBandImage (D.embedding '' slabDomain n B.numBands) where
  lower w hw _ hu := D.lower_mem w hw hu
  foot_mem j b w hre him _ hu := D.foot_mem j b w hre him hu
  band_mem j z hs hu' _ hu := D.band_mem j z hs hu' hu
  cases := by rintro _ ⟨p, hp, rfl⟩; exact D.cases_embedding p hp
  squeeze_foot j b w _ hu him hw hT _ hc := D.squeeze_foot_mem j b w hu him hw hT hc
  squeeze_band j z _ hu hz hs hT _ hc := D.squeeze_band_mem j z hu hz hs hT hc
  descend w _ hu hw hT hcase _ hv := D.descend_mem w hu hw hT hcase hv

end Profiles

/-- A band surface gives a slab map whose image follows the half plane and the bands at their
levels, and which takes the lines of the end points to lines over the first axis that move
monotonely and stand over the end points near the ends. -/
theorem exists_slabMap [IsManifold I ∞ S] [T2Space S] (B : BandSurface I x)
    (o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)) :
    ∃ F : SlabMap o x B.numBands, B.IsBandImage (F.toFun '' slabDomain n B.numBands) ∧
      ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ u, StrictMono fun a => ψ (a, u)) ∧
        (∀ a u, u ∉ Ioo (1 / 16 : ℝ) (15 / 16) → ψ (a, u) = a) ∧
        ∀ (i : Fin n) (t : ℝ), F.toFun !₂[(i : ℝ) + 1, 0, t] =
          cylinderPoint (B.disc (ψ ((i : ℝ) + 1, t))) t := by
  obtain ⟨D⟩ := B.nonempty_profiles
  obtain ⟨F, hF, hline⟩ := D.exists_slabMap_image o
  exact ⟨F, hF ▸ D.isBandImage, D.twist.toFun, D.twist.smooth,
    fun u => strictMono_of_deriv_pos fun a => D.twist.deriv_pos a u,
    fun a u hu => D.twist.eq_self a u fun h => hu ⟨h.1, h.2.trans (by norm_num)⟩, hline⟩

end BandSurface

end Canon
