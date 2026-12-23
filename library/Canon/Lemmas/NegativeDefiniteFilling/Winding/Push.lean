/-
The push of the lower circles of a surgery frame round an annulus parallel to the meridian.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse
import Canon.Lemmas.FloerAnalysis.SURG.TriangleWindows
import Canon.Lemmas.Manifold.CutSurgeryModel

/-!
# Pushing round an annulus parallel to the meridian

In the coordinates `(u, v)` of the torus of a surgery frame the annulus `w < u < 3 w` is parallel
to the meridian.  The push turns it `a` times round in the middle and back: it is
`(u, v) ↦ (u, v + T (u / w - 2))` for a profile `T` that climbs from `0` to `a` and descends to
`0`, continued by the identity.  It is a diffeomorphism of the surface isotopic to the identity.
On a thin annulus next to the meridian the lower circles are steep over the longitude once pushed.

## Main definitions

* `FloerAnalysis.Winding.pushTurns`, `FloerAnalysis.Winding.pushLevel`: the profile and where it
  takes the value `i`.
* `FloerAnalysis.Winding.IsPush F a w`: the width `w` serves for `a` turns.
* `FloerAnalysis.Winding.IsPush.map`: the push.

## Main results

* `FloerAnalysis.Winding.exists_isPush`: every number of turns has a width.
* `FloerAnalysis.Winding.IsPush.exists_homotopy`: the push is isotopic to the identity.
* `FloerAnalysis.Winding.IsPush.map_torus`: the push in the coordinates.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Winding

open Surgery
open Isotopy (IsBand)

/-! ### The profile -/

/-- The profile of the push: from `0` at `-1/2` up to `a` at `0` and down to `0` at `1/2`. -/
def pushTurns (a : ℕ) (t : ℝ) : ℝ :=
  a * (Real.smoothStep (-(1 / 2)) 0 t - Real.smoothStep 0 (1 / 2) t)

/-- The parameter in the climbing half at which the profile of `a` turns is `i`. -/
def pushLevel (a i : ℕ) : ℝ :=
  invFunOn (Real.smoothStep (-(1 / 2)) 0) (Icc (-(1 / 2)) 0) (i / a)

/-- The profile is smooth. -/
theorem contDiff_pushTurns (a : ℕ) : ContDiff ℝ ∞ (pushTurns a) :=
  contDiff_const.mul ((Real.contDiff_smoothStep _ _).sub (Real.contDiff_smoothStep _ _))

/-- The profile has a derivative. -/
theorem hasDerivAt_pushTurns (a : ℕ) (t : ℝ) :
    HasDerivAt (pushTurns a) (deriv (pushTurns a) t) t :=
  ((contDiff_pushTurns a).differentiable (by simp) t).hasDerivAt

/-- Outside the middle the profile vanishes. -/
theorem pushTurns_of_le (a : ℕ) {t : ℝ} (ht : 1 / 2 ≤ |t|) : pushTurns a t = 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [pushTurns, Real.smoothStep_of_ge (by norm_num) (by linarith),
      Real.smoothStep_of_ge (by norm_num) ht]
    ring
  · rw [abs_of_nonpos h] at ht
    rw [pushTurns, Real.smoothStep_of_le (by norm_num) (by linarith),
      Real.smoothStep_of_le (by norm_num) (by linarith)]
    ring

/-- On the climbing half the profile is one step. -/
theorem pushTurns_of_nonpos (a : ℕ) {t : ℝ} (ht : t ≤ 0) :
    pushTurns a t = a * Real.smoothStep (-(1 / 2)) 0 t := by
  rw [pushTurns, Real.smoothStep_of_le (lo := (0 : ℝ)) (by norm_num) ht, sub_zero]

/-- The slope of the profile vanishes only where it is a whole number. -/
theorem deriv_pushTurns_ne_zero {a : ℕ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2))
    (hint : ∀ n : ℤ, pushTurns a t ≠ n) : deriv (pushTurns a) t ≠ 0 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    refine hint a ?_
    rw [pushTurns_of_nonpos a le_rfl, Real.smoothStep_of_ge (by norm_num) le_rfl]
    simp
  have hl : t ≠ -(1 / 2) := by
    rintro rfl
    exact hint 0 (by rw [pushTurns_of_le a (by norm_num)]; simp)
  have hr : t ≠ 1 / 2 := by
    rintro rfl
    exact hint 0 (by rw [pushTurns_of_le a (by norm_num)]; simp)
  have hd : ∀ lo hi : ℝ, DifferentiableAt ℝ (Real.smoothStep lo hi) t := fun lo hi =>
    (Real.contDiff_smoothStep lo hi).differentiable (by simp) t
  have e : deriv (pushTurns a) t = a * (deriv (Real.smoothStep (-(1 / 2)) 0) t -
      deriv (Real.smoothStep 0 (1 / 2)) t) :=
    (((hd _ _).hasDerivAt.sub (hd _ _).hasDerivAt).const_mul (a : ℝ)).deriv
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [e]
  refine mul_ne_zero haR.ne' ?_
  rcases lt_or_gt_of_ne h0 with h | h
  · have hz : deriv (Real.smoothStep 0 (1 / 2)) t = 0 := by
      have hev : Real.smoothStep 0 (1 / 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds h).mono fun y hy => Real.smoothStep_of_le (by norm_num) hy.le
      exact hev.deriv_eq.trans (deriv_const _ _)
    rw [hz, sub_zero]
    exact (Real.deriv_smoothStep_pos (lt_of_le_of_ne ht.1 (Ne.symm hl)) h).ne'
  · have hz : deriv (Real.smoothStep (-(1 / 2)) 0) t = 0 := by
      have hev : Real.smoothStep (-(1 / 2)) 0 =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds h).mono fun y hy => Real.smoothStep_of_ge (by norm_num) (le_of_lt hy)
      exact hev.deriv_eq.trans (deriv_const _ _)
    rw [hz, zero_sub]
    exact neg_ne_zero.2 (Real.deriv_smoothStep_pos h (lt_of_le_of_ne ht.2 hr)).ne'

/-- Where the profile stays away from the whole numbers its slope is bounded below. -/
theorem exists_slope {a : ℕ} (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    ∃ m > 0, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      (∀ n : ℤ, r ≤ |pushTurns a t - n|) → m ≤ |deriv (pushTurns a) t| := by
  set K := Icc (-(1 / 2) : ℝ) (1 / 2) ∩ {t | ∀ n : ℤ, r ≤ |pushTurns a t - n|}
  have hK : IsCompact K := by
    refine isCompact_Icc.inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun n =>
      isClosed_le continuous_const ((contDiff_pushTurns a).continuous.sub continuous_const).abs
  obtain ⟨m, hm, hle⟩ := hK.exists_forall_le' (a := 0)
    ((contDiff_pushTurns a).continuous_deriv (by simp)).abs.continuousOn fun t ht =>
      abs_pos.2 (deriv_pushTurns_ne_zero ha ht.1 fun n hn => by
        have := ht.2 n
        rw [hn, sub_self, abs_zero] at this
        linarith)
  exact ⟨m, hm, fun t ht h => hle t ⟨ht, h⟩⟩

/-- The level of `i` turns. -/
theorem pushLevel_spec {a i : ℕ} (hi : i ≤ a) (ha : 0 < a) :
    pushLevel a i ∈ Icc (-(1 / 2) : ℝ) 0 ∧ pushTurns a (pushLevel a i) = i := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hex : ∃ t ∈ Icc (-(1 / 2) : ℝ) 0, Real.smoothStep (-(1 / 2)) 0 t = i / a :=
    intermediate_value_Icc (by norm_num) (Real.contDiff_smoothStep _ _).continuous.continuousOn
      ⟨by rw [Real.smoothStep_of_le (by norm_num) le_rfl]; positivity,
        by rw [Real.smoothStep_of_ge (by norm_num) le_rfl, div_le_one haR]; exact_mod_cast hi⟩
  refine ⟨invFunOn_mem hex, ?_⟩
  rw [pushLevel, pushTurns_of_nonpos a (invFunOn_mem hex).2, invFunOn_eq hex, mul_div_cancel₀ _
    haR.ne']

/-! ### The annulus and the push -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- In the strip of half width `δ` about the meridian the lower circles are graphs over `u` of
slope at most `L`. -/
def HasStripSlope (F : TriangleFrame S t) (δ L : ℝ) : Prop :=
  ∀ k θ (x : ℝ × ℝ), |x.1| ≤ δ → F.lower k (Circle.exp θ) = F.torus x →
    ∃ (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), q θ = x ∧ HasDerivAt q v θ ∧
      (fun φ => F.lower k (Circle.exp φ)) =ᶠ[𝓝 θ] F.torus ∘ q ∧ v.1 ≠ 0 ∧ |v.2| ≤ L * |v.1|

/-- The width `w` *serves for* `a` *turns*: the annulus `w < u < 3 w` and its margin are in the
cross, in a strip where the lower circles have bounded slope, and wherever a pushed circle can
meet the longitude the push is steeper than that. -/
structure IsPush (F : TriangleFrame S t) (a : ℕ) (w : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < w
  /-- The margin of the annulus is in the cross. -/
  le_radius : 8 * w ≤ F.radius
  /-- The push is steeper than the lower circles. -/
  steep : ∃ L, HasStripSlope F (3 * w) L ∧ ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
    (∀ n : ℤ, F.radius / 4 ≤ |pushTurns a s - n|) → L * w < |deriv (pushTurns a) s| ∧
      w < |deriv (pushTurns a) s|

/-- The band of the annulus. -/
def pushBand (F : TriangleFrame S t) (w : ℝ) (p : ℝ × ℝ) : S :=
  F.torus (w * (2 + clampParam p.2), p.1 / (2 * π))

/-- The band in the coordinates. -/
theorem pushBand_apply (F : TriangleFrame S t) (w : ℝ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    pushBand F w p = F.torus (w * (2 + p.2), p.1 / (2 * π)) := by
  rw [pushBand, clampParam_of_abs_le hp]

namespace IsPush

variable {F : TriangleFrame S t} {a : ℕ} {w : ℝ} (h : IsPush F a w)
include h

/-- The coordinates of the band are in the cross and next to the meridian. -/
theorem band_coordinate (s : ℝ) :
    w * (2 + clampParam s) ∈ Icc (0 : ℝ) (4 * w) ∧
      ∀ v, (w * (2 + clampParam s), v) ∈ cross F.radius := by
  have hw := h.pos
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_clampParam_le s)
  have hI : w * (2 + clampParam s) ∈ Icc (0 : ℝ) (4 * w) := ⟨by nlinarith, by nlinarith⟩
  refine ⟨hI, fun v => mem_cross.2 (Or.inl ⟨0, ?_⟩)⟩
  rw [Int.cast_zero, sub_zero, abs_of_nonneg hI.1]
  linarith [hI.2, h.le_radius]

/-- The annulus is a band. -/
theorem isBand : IsBand (pushBand F w) where
  contMDiff := fun p => by
    have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun p : ℝ × ℝ => (w * (2 + clampParam p.2), p.1 / (2 * π)) :=
      ((contDiff_const.mul (contDiff_const.add (contDiff_clampParam.comp contDiff_snd))).prodMk
        (contDiff_fst.div_const _)).contMDiff
    exact (F.torus_isLocalDiffeomorphAt _ ((h.band_coordinate p.2).2 _)).contMDiffAt.comp p (hg p)
  periodic := fun s u => by
    show F.torus _ = F.torus _
    rw [add_div, div_self Real.two_pi_pos.ne']
    simpa using F.torus_periodic (w * (2 + clampParam u), s / (2 * π)) 0 1
  isLocalDiffeomorphAt := fun p hp => by
    set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 w h.pos.ne')).prodCongr
        (ContinuousLinearEquiv.unitsEquivAut ℝ
          (Units.mk0 (2 * π)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))) with hL
    have hL' : ∀ q : ℝ × ℝ, L q = (q.2 * w, q.1 / (2 * π)) := fun q => by
      simp [hL, div_eq_mul_inv, mul_comm]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        ((fun q : ℝ × ℝ => q + (2 * w, 0)) ∘ L) p := by
      refine IsLocalDiffeomorphAt.comp (hf := L.toDiffeomorph.isLocalDiffeomorph p)
        (g := fun q : ℝ × ℝ => q + (2 * w, 0)) (hg := ?_)
      exact (Diffeomorph.mk (Equiv.addRight ((2 * w, 0) : ℝ × ℝ))
        (contDiff_id.add contDiff_const).contMDiff
        (contDiff_id.add contDiff_const).contMDiff).isLocalDiffeomorph _
    have hmem : ((fun q : ℝ × ℝ => q + (2 * w, 0)) ∘ L) p ∈ cross F.radius := by
      have := (h.band_coordinate p.2).2 (p.1 / (2 * π))
      rw [clampParam_of_abs_le hp.le] at this
      simpa [hL', mul_add, mul_comm, add_comm] using this
    have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
      (hg := F.torus_isLocalDiffeomorphAt _ hmem)
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq h2 ?_
    filter_upwards [(continuous_snd.abs.tendsto p).eventually (eventually_lt_nhds hp)] with q hq
    rw [pushBand_apply F w hq.le]
    simp [hL', mul_add, mul_comm, add_comm]
  injective := fun p q hp hq e => by
    obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ ((h.band_coordinate p.2).2 _) _
      ((h.band_coordinate q.2).2 _) e
    rw [clampParam_of_abs_le hp.le, clampParam_of_abs_le hq.le] at hm
    dsimp only at hm hn
    have hw := h.pos
    have hle := h.le_radius
    have hr := F.radius_lt
    have hm0 : m = 0 := by
      have h1 : |((m : ℤ) : ℝ)| < 1 := by
        rw [← hm, abs_lt]
        obtain ⟨p1, p2⟩ := abs_lt.1 hp
        obtain ⟨q1, q2⟩ := abs_lt.1 hq
        constructor <;> nlinarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |m| < 1)
    subst hm0
    refine ⟨mul_left_cancel₀ hw.ne' (by push_cast at hm; linarith), n, ?_⟩
    field_simp at hn
    linarith

omit h in
/-- The shift of the push in the band, and each multiple of it, is a shift. -/
theorem isShift (a : ℕ) (τ : ℝ) :
    IsShift (1 / 2) fun s => τ * (2 * π * pushTurns a s) :=
  ⟨by norm_num, contDiff_const.mul (contDiff_const.mul (contDiff_pushTurns a)),
    fun s hs => ⟨0, by simp [pushTurns_of_le a hs]⟩⟩

variable [T2Space S]

/-- The push round the annulus. -/
def map : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
  h.isBand.shiftDiffeomorph (isShift a 1)

/-- **The push is isotopic to the identity.** -/
theorem exists_homotopy :
    ∃ G : ℝ × S → S, Continuous G ∧ (∀ x, G (0, x) = x) ∧ ∀ x, G (1, x) = h.map x := by
  refine ⟨fun p => bandShift (pushBand F w) (fun s => p.1 * (2 * π * pushTurns a s)) p.2,
    (h.isBand.contMDiff_bandShift_prod (σ := fun τ s => τ * (2 * π * pushTurns a s))
      (contDiff_fst.mul (contDiff_const.mul ((contDiff_pushTurns a).comp contDiff_snd)))
      (isShift a)).continuous, fun x => ?_, fun x => rfl⟩
  have h0 : IsShift 0 fun s : ℝ => (0 : ℝ) * (2 * π * pushTurns a s) :=
    ⟨one_pos, (isShift a 0).contDiff, fun s _ => ⟨0, by simp⟩⟩
  exact h.isBand.bandShift_eq_self h0 fun p hp => absurd hp (abs_nonneg _).not_gt

/-- **The push in the coordinates**, next to the meridian. -/
theorem map_torus {x : ℝ × ℝ} (hx : |x.1| < F.radius) :
    h.map (F.torus x) = F.torus (x.1, x.2 + pushTurns a (x.1 / w - 2)) := by
  have hw := h.pos
  by_cases hb : |x.1 / w - 2| < 1
  · have e : ∀ v, F.torus (x.1, v) = pushBand F w (2 * π * v, x.1 / w - 2) := fun v => by
      rw [pushBand_apply F w hb.le]
      congr 1
      ext <;> field_simp
      ring
    rw [show F.torus x = _ from e x.2]
    show bandShift (pushBand F w) (fun s => 1 * (2 * π * pushTurns a s)) _ = _
    rw [h.isBand.bandShift_apply _ hb, e]
    congr 2
    ring
  · rw [pushTurns_of_le a (by linarith [not_lt.1 hb]), add_zero]
    refine h.isBand.bandShift_eq_self (isShift a 1) fun p hp e => ?_
    rw [pushBand_apply F w (hp.le.trans (by norm_num))] at e
    obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _
      (by simpa [clampParam_of_abs_le (hp.le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))] using
        (h.band_coordinate p.2).2 (p.1 / (2 * π)))
      _ (mem_cross.2 (Or.inl ⟨0, by simpa using hx⟩)) e
    dsimp only at hm
    obtain ⟨p1, p2⟩ := abs_lt.1 hp
    have hle := h.le_radius
    have hr := F.radius_lt
    obtain ⟨x1, x2⟩ := abs_lt.1 hx
    have hm0 : m = 0 := by
      have h1 : |((m : ℤ) : ℝ)| < 1 := by
        rw [← hm, abs_lt]
        constructor <;> nlinarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |m| < 1)
    subst hm0
    refine hb ?_
    have hp2 : x.1 / w - 2 = p.2 := by
      push_cast at hm
      field_simp
      linarith
    rw [hp2]
    linarith

/-- Next to a point off the middle of the band the push is the identity. -/
theorem map_eventuallyEq {y : S} (hy : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → pushBand F w p ≠ y) :
    (h.map : S → S) =ᶠ[𝓝 y] id := by
  filter_upwards [(h.isBand.isClosed_image_middle (δ := 1 / 2)).isOpen_compl.mem_nhds
    (show y ∈ (pushBand F w '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2)))ᶜ from
      fun ⟨p, ⟨_, hp⟩, e⟩ => hy p (abs_le.2 hp) e)] with z hz
  exact h.isBand.bandShift_eq_self (isShift a 1) fun p hp e =>
    hz ⟨p, ⟨mem_univ _, abs_le.1 hp.le⟩, e⟩

omit [T2Space S] in
/-- The tunnels miss the annulus. -/
theorem band_ne_pushBand (i : Fin t) {p : ℝ × ℝ} (hp : |p.2| < 1) (q : ℝ × ℝ) :
    pushBand F w q ≠ F.band i p := fun e =>
  F.band_ne_torus i p hp _ ((h.band_coordinate q.2).2 _) e.symm

omit [T2Space S] in
/-- A point `(u, v)` of the cross with `|u| ≤ w` is off the middle of the band. -/
theorem torus_ne_pushBand {x : ℝ × ℝ} (hx : |x.1| ≤ w) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2) :
    pushBand F w p ≠ F.torus x := fun e => by
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨⟨m, hm⟩, -⟩ := F.torus_injective _ ((h.band_coordinate p.2).2 _) x
    (mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero]; linarith⟩)) e
  rw [clampParam_of_abs_le (hp.trans (by norm_num))] at hm
  dsimp only at hm
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hm0 : m = 0 := by
    have h1 : |((m : ℤ) : ℝ)| < 1 := by
      rw [← hm, abs_lt]
      constructor <;> nlinarith
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |m| < 1)
  subst hm0
  push_cast at hm
  nlinarith

end IsPush

/-! ### A width for every number of turns -/

/-- A strip about the meridian in which the lower circles have bounded slope. -/
theorem exists_hasStripSlope [RiemannSurface S] (F : TriangleFrame S t) :
    ∃ δ > 0, δ ≤ F.radius / 2 ∧ ∃ L, HasStripSlope F δ L := by
  have hr := F.radius_pos
  let P : ℝ → Fin (t + 1) → ℝ × ℝ × ℝ → Prop := fun L k p => |p.2.1| < F.radius / 2 →
    F.lower k (Circle.exp p.1) = F.torus p.2 →
      ∃ (q : ℝ → ℝ × ℝ) (v : ℝ × ℝ), q p.1 = p.2 ∧ HasDerivAt q v p.1 ∧
        (fun φ => F.lower k (Circle.exp φ)) =ᶠ[𝓝 p.1] F.torus ∘ q ∧ v.1 ≠ 0 ∧ |v.2| ≤ L * |v.1|
  have hmono : ∀ {L L' k p}, L ≤ L' → P L k p → P L' k p := fun hLL hP hu e => by
    obtain ⟨q, v, h1, h2, h3, h4, h5⟩ := hP hu e
    exact ⟨q, v, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right hLL (abs_nonneg _))⟩
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * π) ×ˢ ({0} ×ˢ Icc 0 1) with hKdef
  -- near every point
  have hloc : ∀ k, ∀ p ∈ K, ∃ L, ∀ᶠ p' in 𝓝 p, P L k p' := by
    rintro k ⟨θ₀, u₀, v₀⟩ ⟨-, hu₀, -⟩
    obtain rfl : u₀ = 0 := hu₀
    have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => F.lower k (Circle.exp θ) :=
      ((F.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp).of_le (by simp)
    have hG := F.torus_isLocalDiffeomorphAt _ (F.meridian_mem_cross v₀)
    by_cases hθ₀ : F.lower k (Circle.exp θ₀) = F.torus (0, v₀)
    swap
    · refine ⟨0, ?_⟩
      have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => (F.lower k (Circle.exp p.1), F.torus p.2))
          (θ₀, 0, v₀) :=
        ((hc.continuous.continuousAt).comp continuousAt_fst).prodMk
          (ContinuousAt.comp (g := F.torus) hG.contMDiffAt.continuousAt continuousAt_snd)
      filter_upwards [h2.eventually (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (F.lower k (Circle.exp θ₀), F.torus (0, v₀)) ∈ (diagonal S)ᶜ from hθ₀))]
        with p hp hu e
      exact absurd e hp
    set e := hG.localInverse with he
    obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 hG.localInverse.open_target _
      hG.localInverse_mem_target
    have hinj : InjOn F.torus (Metric.ball (0, v₀) ρ) := fun x hx y hy hxy => by
      rw [← hG.localInverse_left_inv (hρt hx), ← hG.localInverse_left_inv (hρt hy), hxy]
    set q : ℝ → ℝ × ℝ := fun θ => e (F.lower k (Circle.exp θ)) with hq
    set V : Set ℝ := (fun θ : ℝ => F.lower k (Circle.exp θ)) ⁻¹' e.source with hV
    have hVo : IsOpen V := e.open_source.preimage hc.continuous
    have hqV : ContDiffOn ℝ 1 q V := contMDiffOn_iff_contDiffOn.1
      ((hG.localInverse_contMDiffOn.of_le (by simp)).comp hc.contMDiffOn fun θ hθ => hθ)
    have hθV : θ₀ ∈ V := by
      rw [hV, mem_preimage, hθ₀]
      exact hG.localInverse_mem_source
    have hq0 : q θ₀ = (0, v₀) := by
      rw [hq]
      dsimp only
      rw [hθ₀, he, hG.localInverse_left_inv hG.localInverse_mem_target]
    have hd : ∀ θ ∈ V, HasDerivAt q (deriv q θ) θ := fun θ hθ =>
      ((hqV.differentiableOn one_ne_zero).differentiableAt (hVo.mem_nhds hθ)).hasDerivAt
    have hGq : ∀ θ ∈ V, (fun φ => F.lower k (Circle.exp φ)) =ᶠ[𝓝 θ] F.torus ∘ q := fun θ hθ =>
      eventually_of_mem (hVo.mem_nhds hθ) fun y hy => (hG.localInverse_right_inv hy).symm
    have h0 : (deriv q θ₀).1 ≠ 0 := fun h0 => by
      refine F.lower_transverse_meridian k θ₀ v₀ hθ₀ ?_
      rw [curveVelocity_comp (hq0 ▸ hG.mdifferentiableAt (by simp)) (hd θ₀ hθV) (hGq θ₀ hθV),
        hq0]
      refine (Isotopy.signedArea_map _ _ _).trans ?_
      show ((deriv q θ₀).1 * 1 - (deriv q θ₀).2 * 0) * _ = 0
      rw [h0]
      ring
    refine ⟨|(deriv q θ₀).2| / |(deriv q θ₀).1| + 1, ?_⟩
    have hdc : ContinuousAt (deriv q) θ₀ :=
      (hqV.continuousOn_deriv_of_isOpen hVo le_rfl).continuousAt (hVo.mem_nhds hθV)
    have hqc : ContinuousAt q θ₀ := (hqV.continuousOn).continuousAt (hVo.mem_nhds hθV)
    have hrat : ∀ᶠ θ in 𝓝 θ₀, (deriv q θ).1 ≠ 0 ∧
        |(deriv q θ).2| / |(deriv q θ).1| < |(deriv q θ₀).2| / |(deriv q θ₀).1| + 1 := by
      have h1 : ContinuousAt (fun θ => (deriv q θ).1) θ₀ := continuousAt_fst.comp hdc
      have h2 : ContinuousAt (fun θ => |(deriv q θ).2| / |(deriv q θ).1|) θ₀ :=
        ((continuousAt_snd.comp hdc).abs).div h1.abs (abs_ne_zero.2 h0)
      exact (h1.eventually_ne h0).and (h2.eventually (eventually_lt_nhds (by linarith)))
    have hfst : Tendsto (fun p : ℝ × ℝ × ℝ => p.1) (𝓝 (θ₀, 0, v₀)) (𝓝 θ₀) :=
      continuous_fst.tendsto _
    filter_upwards [hfst.eventually (hVo.mem_nhds hθV), hfst.eventually hrat,
      hfst.eventually (hqc.preimage_mem_nhds
        (show Metric.ball (0, v₀) ρ ∈ 𝓝 (q θ₀) by rw [hq0]; exact Metric.ball_mem_nhds _ hρ)),
      (continuous_snd.tendsto (θ₀, 0, v₀)).eventually (Metric.ball_mem_nhds _ hρ)]
      with p hpV hpr hpq hpx hu e'
    refine ⟨q, deriv q p.1, hinj hpq hpx ?_, hd _ hpV, hGq _ hpV, hpr.1, ?_⟩
    · exact ((hGq _ hpV).self_of_nhds).symm.trans e'
    · exact ((div_lt_iff₀ (abs_pos.2 hpr.1)).1 hpr.2).le
  -- on the whole circle
  obtain ⟨U, hUo, hKU, L, hL⟩ : ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ L, ∀ p ∈ U, ∀ k, P L k p := by
    refine (isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)).induction_on
      (p := fun s => ∃ U, IsOpen U ∧ s ⊆ U ∧ ∃ L, ∀ p ∈ U, ∀ k, P L k p)
      ⟨∅, isOpen_empty, subset_rfl, 0, fun p hp => hp.elim⟩
      (fun s s' hss ⟨U, hU, hs, hP⟩ => ⟨U, hU, hss.trans hs, hP⟩) ?_ fun p hp => ?_
    · rintro s s' ⟨U, hU, hs, L, hP⟩ ⟨U', hU', hs', L', hP'⟩
      refine ⟨U ∪ U', hU.union hU', union_subset_union hs hs', max L L', ?_⟩
      rintro p (h | h) k
      exacts [hmono (le_max_left _ _) (hP p h k), hmono (le_max_right _ _) (hP' p h k)]
    · choose Lk hLk using fun k => hloc k p hp
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 (eventually_all.2 hLk)
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hpV), V, hVo, subset_rfl,
        ∑ k, |Lk k|, fun p' hp' k => hmono ((le_abs_self _).trans ?_) (hV hp' k)⟩
      exact Finset.single_le_sum (f := fun k => |Lk k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc)).exists_thickening_subset_open
      hUo hKU
  refine ⟨min (δ / 2) (F.radius / 4), lt_min (half_pos hδ) (by linarith),
    (min_le_right _ _).trans (by linarith), L, fun k θ x hx e => ?_⟩
  have hxδ : |x.1| < δ := lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hδ)
  have hxr : |x.1| < F.radius / 2 :=
    lt_of_le_of_lt (hx.trans (min_le_right _ _)) (by linarith)
  set θ' := toIcoMod Real.two_pi_pos 0 θ with hθ'
  set j := toIcoDiv Real.two_pi_pos 0 θ
  have hθeq : θ' + j * (2 * π) = θ := by
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
    rwa [zsmul_eq_mul] at this
  set n := ⌊x.2⌋
  have hmem : ((θ', x.1, x.2 - n) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ K := by
    refine Metric.mem_thickening_iff.2 ⟨(θ', 0, x.2 - n), ⟨?_, rfl, ?_⟩, ?_⟩
    · exact ⟨(toIcoMod_mem_Ico Real.two_pi_pos 0 θ).1,
        by linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 θ).2]⟩
    · exact ⟨by linarith [Int.floor_le x.2], by linarith [Int.lt_floor_add_one x.2]⟩
    · simpa [Prod.dist_eq, hδ] using hxδ
  have hper : ∀ φ : ℝ, Circle.exp (φ + -(j : ℝ) * (2 * π)) = Circle.exp φ := fun φ => by
    rw [Circle.exp_add, show -(j : ℝ) * (2 * π) = ((-j : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      Circle.exp_int_mul_two_pi, mul_one]
  obtain ⟨q, v, hq, hv, hcq, h1, h2⟩ := hL _ (hδU hmem) k hxr (by
    rw [show θ' = θ + -(j : ℝ) * (2 * π) by linarith, hper, e]
    exact F.torus_eq_of_sub ⟨0, by simp⟩ ⟨n, by simp⟩)
  have hθθ : θ + -(j : ℝ) * (2 * π) = θ' := by linarith
  refine ⟨fun φ => q (φ + -(j : ℝ) * (2 * π)) + ((0 : ℝ), (n : ℝ)), v, ?_, ?_, ?_, h1, h2⟩
  · simp only [hθθ]
    rw [hq]
    ext <;> simp
  · exact ((hθθ ▸ hv).comp_add_const θ _).add_const _
  · have ht : Tendsto (fun φ : ℝ => φ + -(j : ℝ) * (2 * π)) (𝓝 θ) (𝓝 θ') := by
      rw [← hθθ]
      exact (continuous_id.add continuous_const).tendsto θ
    filter_upwards [ht.eventually hcq] with φ hφ
    rw [hper] at hφ
    rw [hφ]
    exact F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-n, by simp⟩

/-- **A width for every number of turns.** -/
theorem exists_isPush [RiemannSurface S] (F : TriangleFrame S t) {a : ℕ}
    (ha : 0 < a) : ∃ w, IsPush F a w := by
  have hr := F.radius_pos
  obtain ⟨δ, hδ, hδr, L, hL⟩ := exists_hasStripSlope F
  obtain ⟨m, hm, hslope⟩ := exists_slope ha (show 0 < F.radius / 4 by linarith)
  set w := min (δ / 8) (m / (|L| + 2))
  have hw : 0 < w := lt_min (by linarith) (div_pos hm (by positivity))
  have hw₁ : w ≤ δ / 8 := min_le_left _ _
  have hw₂ : w * (|L| + 2) ≤ m := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨w, hw, by linarith, L, fun k θ x hx e => hL k θ x (hx.trans (by linarith)) e,
    fun s hs hint => ?_⟩
  have := hslope s hs hint
  have := le_abs_self L
  exact ⟨by nlinarith, by nlinarith [abs_nonneg L]⟩

end FloerAnalysis.Winding

end
