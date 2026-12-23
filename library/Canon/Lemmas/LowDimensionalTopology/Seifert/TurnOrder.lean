/-
A turn beside a spot and a crossing of its strip, ordered on a small circle about the spot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Interleave
import Mathlib.Analysis.Complex.Norm

/-!
# The order of a turn and a crossing at a spot

Outside a small disc about a spot let one arc of the strip beside it run from the circle of the
disc back to the side of the spot, and another from the circle across the strip. If they are
disjoint, the start of the first is on the side on which it comes back.

## Main results

* `Manifold3.SeifertIsotopy.sign_mul_im_le_of_turn`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The right half of the circle of radius `r`, by heights, in a strip of width one. -/
private def rightArc (r s : ℝ) : ℂ :=
  ⟨2 * √(r ^ 2 - s ^ 2), s⟩

/-- Coordinates at `C` in which the strip beside it on the side `σ` has width one and `ι` is up. -/
private def sideCoord (C : ℂ) (σ ι : ℝ) (z : ℂ) : ℂ :=
  ⟨2 * (σ * (z.re - C.re)), ι * (z.im - C.im)⟩

/-- **A turn is outside a crossing.** In the strip at the side `σ` of `C`, outside the disc of
radius `r`, an arc back to the side at `ι` starts above a disjoint arc across, seen towards `ι`. -/
theorem sign_mul_im_le_of_turn {C : ℂ} {σ ι r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hι : ι = 1 ∨ ι = -1)
    (hr : 0 < r) (hr' : r ≤ 1 / 2) {x y : ℝ → ℂ} {u w u' w' : ℝ} (huw : u ≤ w) (huw' : u' ≤ w')
    (hx : ContinuousOn x (Icc u w)) (hy : ContinuousOn y (Icc u' w'))
    (hxs : ∀ t ∈ Icc u w, σ * ((x t).re - C.re) ∈ Icc (0 : ℝ) (1 / 2))
    (hys : ∀ t ∈ Icc u' w', σ * ((y t).re - C.re) ∈ Icc (0 : ℝ) (1 / 2))
    (hxu : ‖x u - C‖ = r) (hyu : ‖y u' - C‖ = r)
    (hxfar : ∀ t ∈ Ioc u w, r < ‖x t - C‖) (hyfar : ∀ t ∈ Ioc u' w', r < ‖y t - C‖)
    (hxw : (x w).re = C.re) (hxup : r < ι * ((x w).im - C.im))
    (hyw : σ * ((y w').re - C.re) = 1 / 2) (hd : Disjoint (x '' Icc u w) (y '' Icc u' w')) :
    ι * ((y u').im - C.im) ≤ ι * ((x u).im - C.im) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hιι : ι * ι = 1 := by rcases hι with rfl | rfl <;> norm_num
  set N := sideCoord C σ ι with hNdef
  have hN : Continuous N :=
    (show Continuous fun z : ℂ => ((2 * (σ * (z.re - C.re)) : ℝ) : ℂ) +
      ((ι * (z.im - C.im) : ℝ) : ℂ) * I by fun_prop).congr
        fun z => Complex.ext (by simp [N, sideCoord]) (by simp [N, sideCoord])
  have hinj : Injective N := fun z z' e => by
    obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 e
    simp only [N, sideCoord] at e₁ e₂
    refine Complex.ext ?_ ?_
    · rcases hσ with rfl | rfl <;> linarith
    · rcases hι with rfl | rfl <;> linarith
  have hA : Continuous (rightArc r) :=
    (show Continuous fun s : ℝ => ((2 * √(r ^ 2 - s ^ 2) : ℝ) : ℂ) + (s : ℂ) * I by fun_prop).congr
      fun s => Complex.ext (by simp [rightArc]) (by simp [rightArc])
  have hsq : ∀ z : ℂ, ‖z - C‖ ^ 2 =
      (σ * (z.re - C.re)) ^ 2 + (ι * (z.im - C.im)) ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
    linear_combination -(z.re - C.re) ^ 2 * hσσ - (z.im - C.im) ^ 2 * hιι
  -- the points of the circle
  have hon : ∀ {z : ℂ}, ‖z - C‖ = r → 0 ≤ σ * (z.re - C.re) →
      N z = rightArc r (ι * (z.im - C.im)) ∧ ι * (z.im - C.im) ∈ Icc (-r) r := fun {z} hz h0 => by
    have e := hsq z
    rw [hz] at e
    refine ⟨Complex.ext ?_ rfl, abs_le.1 ?_⟩
    · simp only [N, sideCoord, rightArc]
      rw [show r ^ 2 - (ι * (z.im - C.im)) ^ 2 = (σ * (z.re - C.re)) ^ 2 by linarith,
        Real.sqrt_sq h0]
    · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (σ * (z.re - C.re))]) hr.le
  have hnorm : ∀ {z : ℂ} {s : ℝ}, s ∈ Icc (-r) r → N z = rightArc r s → ‖z - C‖ = r :=
    fun {z s} hs e => by
    obtain ⟨e₁, e₂⟩ := Complex.ext_iff.1 e
    simp only [N, sideCoord, rightArc] at e₁ e₂
    have hroot := Real.sq_sqrt (show 0 ≤ r ^ 2 - s ^ 2 by nlinarith [hs.1, hs.2])
    rw [← Real.sqrt_sq (norm_nonneg (z - C)), hsq, e₂,
      show σ * (z.re - C.re) = √(r ^ 2 - s ^ 2) by linarith, hroot, sub_add_cancel,
      Real.sqrt_sq hr.le]
  obtain ⟨hxa, hxI⟩ := hon hxu (hxs u ⟨le_rfl, huw⟩).1
  obtain ⟨hya, hyI⟩ := hon hyu (hys u' ⟨le_rfl, huw'⟩).1
  by_contra hlt
  rw [not_le] at hlt
  set a := ι * ((x u).im - C.im)
  set b := ι * ((y u').im - C.im)
  set A := (N ∘ x) '' Icc u w ∪ rightArc r '' Icc (-r) a
  set B := (N ∘ y) '' Icc u' w' ∪ rightArc r '' Icc b r
  have hca : ContinuousOn (N ∘ x) (Icc u w) := hN.comp_continuousOn hx
  have hcb : ContinuousOn (N ∘ y) (Icc u' w') := hN.comp_continuousOn hy
  have hAc : IsCompact A := (isCompact_Icc.image_of_continuousOn hca).union (isCompact_Icc.image hA)
  have hBc : IsCompact B := (isCompact_Icc.image_of_continuousOn hcb).union (isCompact_Icc.image hA)
  have hAp : IsPathConnected A :=
    (((convex_Icc u w).isPathConnected ⟨u, le_rfl, huw⟩).image' hca).union
      (((convex_Icc (-r) a).isPathConnected ⟨a, hxI.1, le_rfl⟩).image' hA.continuousOn)
      ⟨N (x u), ⟨u, ⟨le_rfl, huw⟩, rfl⟩, ⟨a, ⟨hxI.1, le_rfl⟩, hxa.symm⟩⟩
  have hBp : IsPreconnected B :=
    (isPreconnected_Icc.image _ hcb).union (N (y u')) ⟨u', ⟨le_rfl, huw'⟩, rfl⟩
      ⟨b, ⟨le_rfl, hyI.2⟩, hya.symm⟩ (isPreconnected_Icc.image _ hA.continuousOn)
  have harc : ∀ s, (rightArc r s).re ∈ Icc (0 : ℝ) 1 := fun s => by
    have : √(r ^ 2 - s ^ 2) ≤ r :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hr.le)
    exact ⟨by simp [rightArc], by simp only [rightArc]; linarith⟩
  have hre : ∀ {z : ℂ}, σ * (z.re - C.re) ∈ Icc (0 : ℝ) (1 / 2) → (N z).re ∈ Icc (0 : ℝ) 1 :=
    fun {z} h => ⟨by simp only [N, sideCoord]; linarith [h.1],
      by simp only [N, sideCoord]; linarith [h.2]⟩
  refine not_interleaved hAp hAc hBp hBc ?_ ?_ ?_ (p := N (x w)) (p' := rightArc r (-r))
    (q := rightArc r r) (q' := N (y w')) (.inl ⟨w, ⟨huw, le_rfl⟩, rfl⟩)
    (.inr ⟨-r, ⟨le_rfl, hxI.1⟩, rfl⟩) (.inr ⟨r, ⟨hyI.2, le_rfl⟩, rfl⟩)
    (.inl ⟨w', ⟨huw', le_rfl⟩, rfl⟩) (by simp [N, sideCoord, hxw]) (by simp [rightArc])
    (by simpa [N, sideCoord, rightArc] using hxup) (.inl (by simp [rightArc]))
    (.inr (by simp only [N, sideCoord]; linarith))
    (fun _ => by simp only [rightArc]; linarith)
    (fun h => absurd h (by simp only [N, sideCoord]; linarith))
    (fun h => absurd h (by simp [rightArc]))
  · rintro _ (⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩)
    exacts [hre (hxs t ht), harc s]
  · rintro _ (⟨t, ht, rfl⟩ | ⟨s, -, rfl⟩)
    exacts [hre (hys t ht), harc s]
  rw [disjoint_left]
  rintro _ (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩) (⟨t', ht', e⟩ | ⟨s', hs', e⟩)
  · exact disjoint_left.1 hd ⟨t, ht, rfl⟩ ⟨t', ht', hinj e⟩
  · rcases ht.1.eq_or_lt with rfl | h
    · have : s' = a := congrArg Complex.im e
      linarith [hs'.1]
    · linarith [hxfar t ⟨h, ht.2⟩, hnorm ⟨hyI.1.trans hs'.1, hs'.2⟩ e.symm]
  · rcases ht'.1.eq_or_lt with rfl | h
    · have : b = s := congrArg Complex.im e
      linarith [hs.2]
    · linarith [hyfar t' ⟨h, ht'.2⟩, hnorm ⟨hs.1, hs.2.trans hxI.2⟩ e]
  · have : s' = s := congrArg Complex.im e
    linarith [hs.2, hs'.1]

end Manifold3.SeifertIsotopy
