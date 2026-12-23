/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.CrossingCut
import Canon.Lemmas.Skein.Kauffman.StandardQuadruple
import Canon.Lemmas.Skein.PieceGluing

/-!
# Closing a cut of a crossing by the bands of a smoothing

The outside of a crossing of a family of bands consists of the bands which miss the box of the
crossing and of two strips joining the four faces of the box
(`Skein.KauffmanSphere.IsCrossingCut`).  This file closes the two strips up again by the two
bands of a smoothing: each of them is the strip `Skein.KauffmanSphere.smoothingStrip`, seen
through the chart of the crossing and run through with a change of speed which makes it continue
the strips of the cut at both ends.  The chart is any smooth map of `ℝ³` into a normed space
which is injective, with injective derivative, on the standard ball.

## Main definitions

* `Skein.KauffmanSphere.IsSpeedChange`: a change of the lengthwise parameter of a strip of a
  smoothing with prescribed speeds at the two ends.
* `Skein.KauffmanSphere.chartStrip`: a strip of a smoothing, seen through the chart of the
  crossing and run through with a change of speed.

## Main results

* `Skein.KauffmanSphere.IsCrossingCut.exists_bands`: the bands away from the crossing, the strips
  of the cut and the two strips of a smoothing which joins the ends of the strips of the cut to
  their beginnings are swept out by a family of bands; its cores, its form near each point of a
  core, and the bands away from the crossing and the strips of the cut as lengthwise pieces of
  its bands.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace KauffmanSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E3 → V}

/-! ### The chart -/

/-- The derivative of the affine chart `boxChart q₀ ε η` is injective at every point. -/
theorem injective_fderiv_boxChart {q₀ : E3} {ε η : ℝ} (hε : ε ≠ 0) (hη : η ≠ 0) (p : E3) :
    Injective (fderiv ℝ (boxChart q₀ ε η) p) := by
  intro u v huv
  have h0 := congrArg (fun w : E3 => w 0) huv
  have h1 := congrArg (fun w : E3 => w 1) huv
  have h2 := congrArg (fun w : E3 => w 2) huv
  simp only [fderiv_boxChart_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  exact ext3 (mul_left_cancel₀ hε h0) (mul_left_cancel₀ hε h1) (mul_left_cancel₀ hη h2)

/-- A map into `ℝ³` followed by a chart has an injective derivative wherever the map has one and
the derivative of the chart is injective. -/
theorem injective_fderiv_chart_comp {S : ℝ × ℝ → E3} {x : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (S x)) (hφ' : Injective (fderiv ℝ φ (S x)))
    (hS : DifferentiableAt ℝ S x) (h : Injective (fderiv ℝ S x)) :
    Injective (fderiv ℝ (fun q => φ (S q)) x) := by
  have hc : fderiv ℝ (fun q => φ (S q)) x = (fderiv ℝ φ (S x)).comp (fderiv ℝ S x) :=
    fderiv_comp x hφ hS
  rw [hc, ContinuousLinearMap.coe_comp]
  exact hφ'.comp h

/-- The flat strip along an axis lies in the standard ball as long as it is at most at the
distance `3` from the origin. -/
theorem flatEnd_mem_standardBall (d : Fin 4) {r t : ℝ} (hr : |r| ≤ 3) (ht : |t| ≤ 1) :
    flatEnd (axis d) r t ∈ standardBall := by
  have h4 : |t / 4| ≤ 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  intro k
  fin_cases d <;> fin_cases k <;> simp [flatEnd, axis, hr, h4]

/-! ### Changes of speed -/

/-- A strip followed along a change of its lengthwise parameter with nonzero speed has an
injective derivative wherever the strip has one. -/
theorem injective_fderiv_comp_speed {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : ℝ × ℝ → W} {θ : ℝ → ℝ} {q : ℝ × ℝ}
    (hθ : DifferentiableAt ℝ θ q.1) (hθ' : deriv θ q.1 ≠ 0)
    (hS : DifferentiableAt ℝ S (θ q.1, q.2)) (h : Injective (fderiv ℝ S (θ q.1, q.2))) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => S (θ p.1, p.2)) q) := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => ((θ p.1, p.2) : ℝ × ℝ))
      ((deriv θ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (hθ.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hc : HasFDerivAt (fun p : ℝ × ℝ => S (θ p.1, p.2))
      ((fderiv ℝ S (θ q.1, q.2)).comp
        ((deriv θ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    hS.hasFDerivAt.comp q hA
  rw [hc.fderiv]
  intro u v huv
  have h1 := h huv
  simp only [ContinuousLinearMap.coe_prod, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_fst, ContinuousLinearMap.coe_snd, LinearMap.prod_apply,
    LinearMap.coe_smul, LinearMap.coe_fst, LinearMap.coe_snd, Function.prod_apply, Pi.smul_apply,
    smul_eq_mul, Prod.mk.injEq] at h1
  exact Prod.ext (mul_left_cancel₀ hθ' h1.1) h1.2

/-- A change of the lengthwise parameter of a strip of a smoothing: the strip is entered with
speed `1 / l` and left with speed `1 / l'`, and is run through for the parameters between `0`
and `9 (l + l') / 4`. -/
structure IsSpeedChange (θ : ℝ → ℝ) (l l' : ℝ) : Prop where
  /-- The change of parameter is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- The change of parameter has positive speed. -/
  deriv_pos : ∀ x, 0 < deriv θ x
  /-- The change of parameter is affine with speed `1 / l` near the beginning. -/
  apply_of_le : ∀ x, x ≤ 3 * l / 4 → θ x = x / l - 9 / 4
  /-- The change of parameter is affine with speed `1 / l'` near the end. -/
  apply_of_ge : ∀ x, 9 * (l + l') / 4 - 3 * l' / 4 ≤ x →
    θ x = (x - 9 * (l + l') / 4) / l' + 9 / 4

namespace IsSpeedChange

variable {θ : ℝ → ℝ} {l l' : ℝ}

/-- A change of speed is strictly increasing. -/
theorem strictMono (h : IsSpeedChange θ l l') : StrictMono θ :=
  strictMono_of_deriv_pos h.deriv_pos

/-- A change of speed begins at the parameter `-9/4`. -/
theorem apply_zero (h : IsSpeedChange θ l l') (hl : 0 < l) : θ 0 = -(9 / 4) := by
  rw [h.apply_of_le 0 (by positivity)]
  simp

/-- A change of speed ends at the parameter `9/4`. -/
theorem apply_length (h : IsSpeedChange θ l l') (hl' : 0 < l') :
    θ (9 * (l + l') / 4) = 9 / 4 := by
  rw [h.apply_of_ge _ (by linarith)]
  simp

/-- A change of speed carries the interval of its parameters onto `[-9/4, 9/4]`. -/
theorem image_Icc (h : IsSpeedChange θ l l') (hl : 0 < l) (hl' : 0 < l') :
    θ '' Icc 0 (9 * (l + l') / 4) = Icc (-(9 / 4)) (9 / 4) := by
  have hL : (0 : ℝ) ≤ 9 * (l + l') / 4 := by positivity
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← h.apply_zero hl, ← h.apply_length hl']
    exact ⟨h.strictMono.monotone hx.1, h.strictMono.monotone hx.2⟩
  · have := intermediate_value_Icc hL h.contDiff.continuous.continuousOn
    rwa [h.apply_zero hl, h.apply_length hl'] at this

end IsSpeedChange

/-! ### The strips of a smoothing in the chart -/

/-- The strip of a smoothing which turns from the direction `d` to the direction `d'`, seen
through the chart of the crossing and run through with the change of speed `θ`. -/
def chartStrip (φ : E3 → V) (d d' : Fin 4) (θ : ℝ → ℝ) (q : ℝ × ℝ) : V :=
  φ (smoothingStrip (axis d) (axis d') (θ q.1, q.2))

section ChartStrip

variable {d d' : Fin 4} {θ : ℝ → ℝ} {l l' : ℝ}

/-- The strip in the chart is smooth. -/
theorem contDiff_chartStrip (hφ : ContDiff ℝ ∞ φ) (hθ : IsSpeedChange θ l l') :
    ContDiff ℝ ∞ (chartStrip φ d d' θ) :=
  hφ.comp ((contDiff_smoothingStrip _ _).comp
    ((hθ.contDiff.comp contDiff_fst).prodMk contDiff_snd))

/-- Between its two ends the strip of a smoothing, run through with a change of speed, lies in
the part in the box of the band around the corner. -/
theorem smoothingStrip_speed_mem (hd : d' = d + 1 ∨ d' = d + 3) (hθ : IsSpeedChange θ l l')
    (hl : 0 < l) (hl' : 0 < l') {x t : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 9 * (l + l') / 4)
    (ht : |t| ≤ 1) :
    smoothingStrip (axis d) (axis d') (θ x, t) ∈
      smoothingRegion (axis d) (axis d') ∩ crossBox := by
  rw [← image_smoothingStrip hd]
  refine ⟨(θ x, t), ⟨?_, abs_le.1 ht⟩, rfl⟩
  rw [← hθ.image_Icc hl hl']
  exact ⟨x, ⟨hx0, hx⟩, rfl⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The beginning of the strip in the chart is the flat strip along the direction `d`, run
through inwards. -/
theorem chartStrip_of_le (hd : d' = d + 1 ∨ d' = d + 3) (hθ : IsSpeedChange θ l l') (hl : 0 < l)
    {x t : ℝ} (hx : x ≤ 3 * l / 4) (ht : |t| ≤ 1) :
    chartStrip φ d d' θ (x, t) =
      φ (flatEnd (axis d) (5 / 2 - x / l) (-t)) := by
  have h1 : θ x = x / l - 9 / 4 := hθ.apply_of_le x hx
  have h2 : x / l ≤ 3 / 4 := by
    rw [div_le_iff₀ hl]
    linarith
  rw [chartStrip, smoothingStrip_of_le hd (by rw [h1]; linarith) ht, h1]
  congr 2
  ring

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The end of the strip in the chart is the flat strip along the direction `d'`, run through
outwards. -/
theorem chartStrip_of_ge (hd : d' = d + 1 ∨ d' = d + 3) (hθ : IsSpeedChange θ l l')
    (hl' : 0 < l') {x t : ℝ} (hx : -(3 * l' / 4) ≤ x) (ht : |t| ≤ 1) :
    chartStrip φ d d' θ (9 * (l + l') / 4 + x, t) =
      φ (flatEnd (axis d') (5 / 2 + x / l') t) := by
  have h1 : θ (9 * (l + l') / 4 + x) = x / l' + 9 / 4 := by
    rw [hθ.apply_of_ge _ (by linarith)]
    congr 2
    ring
  have h2 : -(3 / 4) ≤ x / l' := by
    rw [le_div_iff₀ hl']
    linarith
  rw [chartStrip, smoothingStrip_of_ge hd (by rw [h1]; linarith) ht, h1]
  congr 2
  ring

/-- The strip in the chart is immersed where it lies in the standard ball. -/
theorem injective_fderiv_chartStrip (hφ : ContDiff ℝ ∞ φ)
    (hder : ∀ p ∈ standardBall, Injective (fderiv ℝ φ p)) (hd : d' = d + 1 ∨ d' = d + 3)
    (hθ : IsSpeedChange θ l l') {x t : ℝ} (ht : |t| ≤ 1)
    (hmem : smoothingStrip (axis d) (axis d') (θ x, t) ∈ standardBall) :
    Injective (fderiv ℝ (chartStrip φ d d' θ) (x, t)) := by
  have hS : Differentiable ℝ (smoothingStrip (axis d) (axis d')) :=
    (contDiff_smoothingStrip _ _).differentiable (by simp)
  have hθd : Differentiable ℝ θ := hθ.contDiff.differentiable (by simp)
  have h1 : Injective (fderiv ℝ (fun p : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ p.1, p.2))
      (x, t)) :=
    injective_fderiv_comp_speed (hθd _) (hθ.deriv_pos x).ne' (hS _)
      (injective_fderiv_smoothingStrip hd ht)
  exact injective_fderiv_chart_comp ((hφ.differentiable (by simp)) _) (hder _ hmem)
    (hS.comp ((hθd.comp differentiable_fst).prodMk differentiable_snd) _) h1

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The strip in the chart is injective where it lies in the standard ball. -/
theorem chartStrip_inj (hinj : InjOn φ standardBall) (hd : d' = d + 1 ∨ d' = d + 3)
    (hθ : IsSpeedChange θ l l') {x t y t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hx : smoothingStrip (axis d) (axis d') (θ x, t) ∈ standardBall)
    (hy : smoothingStrip (axis d) (axis d') (θ y, t') ∈ standardBall)
    (h : chartStrip φ d d' θ (x, t) = chartStrip φ d d' θ (y, t')) :
    x = y ∧ t = t' := by
  obtain ⟨h1, h2⟩ := smoothingStrip_inj hd ht ht' (hinj hx hy h)
  exact ⟨hθ.strictMono.injective h1, h2⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The strip in the chart sweeps out the part in the box of the band around the corner. -/
theorem image_chartStrip (hd : d' = d + 1 ∨ d' = d + 3) (hθ : IsSpeedChange θ l l')
    (hl : 0 < l) (hl' : 0 < l') :
    chartStrip φ d d' θ '' (Icc 0 (9 * (l + l') / 4) ×ˢ Icc (-1) 1) =
      φ '' (smoothingRegion (axis d) (axis d') ∩ crossBox) := by
  rw [← image_smoothingStrip hd, ← hθ.image_Icc hl hl']
  ext x
  simp only [mem_image, mem_prod, Prod.exists, chartStrip]
  constructor
  · rintro ⟨a, t, ⟨ha, ht⟩, rfl⟩
    exact ⟨_, ⟨θ a, t, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, t, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩, rfl⟩
    exact ⟨a, t, ⟨ha, ht⟩, rfl⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The core of the strip in the chart is the part in the box of the corner. -/
theorem image_chartStrip_core (hd : d' = d + 1 ∨ d' = d + 3) (hθ : IsSpeedChange θ l l')
    (hl : 0 < l) (hl' : 0 < l') :
    (fun x : ℝ => chartStrip φ d d' θ (x, 0)) '' Icc 0 (9 * (l + l') / 4) =
      φ '' (smoothingCore (axis d) (axis d') ∩ crossBox) := by
  rw [← image_smoothingStrip_core hd, ← hθ.image_Icc hl hl']
  ext x
  simp only [mem_image, chartStrip]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨θ a, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- Strictly between its two ends the strip in the chart lies in the open box. -/
theorem abs_chartStrip_lt (hd : d' = d + 1 ∨ d' = d + 3) (hθ : IsSpeedChange θ l l')
    (hl : 0 < l) (hl' : 0 < l') {x t : ℝ} (hx0 : 0 < x) (hx : x < 9 * (l + l') / 4)
    (ht : |t| ≤ 1) (k : Fin 3) :
    |smoothingStrip (axis d) (axis d') (θ x, t) k| < 5 / 2 := by
  refine abs_smoothingStrip_lt hd (abs_lt.2 ⟨?_, ?_⟩) ht k
  · rw [← hθ.apply_zero hl]
    exact hθ.strictMono hx0
  · rw [← hθ.apply_length hl']
    exact hθ.strictMono hx

end ChartStrip

/-! ### Closing a cut -/

/-- The flat strip along an axis at the distance `r` from the origin has a coordinate of
absolute value `r`. -/
theorem exists_abs_flatEnd_eq (d : Fin 4) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ∃ k : Fin 3, |flatEnd (axis d) r t k| = r := by
  fin_cases d
  · exact ⟨0, by simp [flatEnd, axis, abs_of_nonneg hr]⟩
  · exact ⟨1, by simp [flatEnd, axis, abs_of_nonneg hr]⟩
  · exact ⟨0, by simp [flatEnd, axis, abs_of_nonneg hr]⟩
  · exact ⟨1, by simp [flatEnd, axis, abs_of_nonneg hr]⟩

/-- **Closing a cut.**  The two strips of a cut of a crossing are closed up by the two strips of
a smoothing, which turn from the direction of the end of a strip of the cut to the direction of
the beginning of a strip of the cut: the result is a family of bands, which consists of the bands
away from the crossing, of the strips of the cut and of the two bands of the smoothing in the
box; near each point of a core it is a band away from the crossing or a strip of the cut, run
through at a constant speed, or the point lies in the box and the family is there a strip of the
smoothing seen through the chart, run through with a change of speed.  Moreover every band away
from the crossing is a band of the new family, up to a shift of the lengthwise parameter, and
every strip of the cut is a lengthwise piece of a band of the new family, run through at
constant speed. -/
theorem IsCrossingCut.exists_bands {m : ℕ} {bZ : Fin m → ℝ × ℝ → V}
    {Λ : Fin 2 → ℝ × ℝ → V} {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}
    (hcut : IsCrossingCut φ bZ Λ len lS lE dS dE) (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) (hder : ∀ p ∈ standardBall, Injective (fderiv ℝ φ p))
    (π : Equiv.Perm (Fin 2)) (hperp : ∀ k, dS (π k) = dE k + 1 ∨ dS (π k) = dE k + 3)
    (hdisj : Disjoint (smoothingRegion (axis (dE 0)) (axis (dS (π 0))))
      (smoothingRegion (axis (dE 1)) (axis (dS (π 1))))) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → V), IsBandFamily 𝓘(ℝ, V) b' ∧
      bandSet b' = bandSet bZ ∪ (⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1)) ∪
        ⋃ k, φ '' (smoothingRegion (axis (dE k)) (axis (dS (π k))) ∩ crossBox) ∧
      (∀ x, (∃ i s, b' i (s, 0) = x) ↔ (∃ j s, bZ j (s, 0) = x) ∨
        (∃ k, ∃ y ∈ Ioo 0 (len k), Λ k (y, 0) = x) ∨
        ∃ k, x ∈ φ '' (smoothingCore (axis (dE k)) (axis (dS (π k))) ∩ crossBox)) ∧
      (∀ i s, (∃ (j : Fin m) (a w : ℝ), 0 < w ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = bZ j (a + w * q.1, q.2)) ∨
        (∃ (k : Fin 2) (a w : ℝ), 0 < w ∧ a + w * s ∈ Ioo 0 (len k) ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = Λ k (a + w * q.1, q.2)) ∨
        (b' i (s, 0) ∈ φ '' crossBox ∧ ∃ (k : Fin 2) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧
          deriv θ s ≠ 0 ∧
          smoothingStrip (axis (dE k)) (axis (dS (π k))) (θ s, 0) ∈ crossBox ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
            b' i q = φ (smoothingStrip (axis (dE k)) (axis (dS (π k))) (θ q.1, q.2)))) ∧
      (∀ j, ∃ (i : Fin n') (a : ℝ), ∀ s t, |t| ≤ 1 → b' i (a + s, t) = bZ j (s, t)) ∧
      ∀ k, ∃ (i : Fin n') (a w : ℝ), 0 < w ∧
        ∀ x t, 0 ≤ x → x ≤ len k → |t| ≤ 1 → b' i (a + w * x, t) = Λ k (x, t) := by
  classical
  obtain ⟨hZsm, hZper, hZimm, hZinj⟩ := isBandFamily_iff_fderiv.1 hcut.isBandFamily
  -- the changes of speed of the two strips of the smoothing
  have hex : ∀ k, ∃ θ : ℝ → ℝ, IsSpeedChange θ (lE k) (lS (π k)) := fun k => by
    obtain ⟨θ, h1, h2, h3, h4⟩ := exists_speedChange (hcut.lE_pos k) (hcut.lS_pos (π k))
    exact ⟨θ, ⟨h1, h2, h3, h4⟩⟩
  choose θ hθ using hex
  -- the strips of the smoothing and their lengths
  set S : Fin 2 → ℝ × ℝ → V := fun k => chartStrip φ (dE k) (dS (π k)) (θ k) with hSdef
  set L : Fin 2 → ℝ := fun k => 9 * (lE k + lS (π k)) / 4 with hLdef
  have hLpos : ∀ k, 0 < L k := fun k => by
    have h1 := hcut.lE_pos k
    have h2 := hcut.lS_pos (π k)
    simp only [hLdef]
    positivity
  -- a strip of the smoothing continues a strip of the cut
  have hAS : ∀ k x t, |x| ≤ lE k / 2 → |t| ≤ 1 → S k (x, t) = Λ k (len k + x, t) := by
    intro k x t hx ht
    have h1 := hcut.lE_pos k
    have h2 := hcut.stop k (-x) t (by rwa [abs_neg]) ht
    rw [sub_neg_eq_add] at h2
    rw [h2]
    simp only [hSdef]
    rw [chartStrip_of_le (hperp k) (hθ k) h1 (by linarith [(abs_le.1 hx).2]) ht]
    congr 2
    ring
  -- a strip of the cut continues a strip of the smoothing
  have hSA : ∀ k x t, |x| ≤ lS (π k) / 2 → |t| ≤ 1 → Λ (π k) (x, t) = S k (L k + x, t) := by
    intro k x t hx ht
    have h1 := hcut.lS_pos (π k)
    rw [hcut.start (π k) x t hx ht]
    simp only [hSdef, hLdef]
    rw [chartStrip_of_ge (hperp k) (hθ k) h1 (by linarith [(abs_le.1 hx).1]) ht]
  -- the strips of the smoothing lie in the box
  have hSreg : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 → S k (x, t) ∈
      φ '' (smoothingRegion (axis (dE k)) (axis (dS (π k))) ∩ crossBox) := by
    intro k x t hx0 hx ht
    rw [← image_chartStrip (hperp k) (hθ k) (hcut.lE_pos k) (hcut.lS_pos (π k))]
    exact ⟨(x, t), ⟨⟨hx0, hx⟩, abs_le.1 ht⟩, rfl⟩
  have hSbox : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 → S k (x, t) ∈ φ '' crossBox :=
    fun k x t hx0 hx ht => image_mono inter_subset_right (hSreg k x t hx0 hx ht)
  -- the strips of the smoothing, before the chart, lie in the standard ball
  have hSmem' : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 →
      smoothingStrip (axis (dE k)) (axis (dS (π k))) (θ k x, t) ∈ crossBox :=
    fun k x t hx0 hx ht =>
      (smoothingStrip_speed_mem (hperp k) (hθ k) (hcut.lE_pos k) (hcut.lS_pos (π k)) hx0 hx
        ht).2
  have hSmem : ∀ k x t, 0 ≤ x → x ≤ L k → |t| ≤ 1 →
      smoothingStrip (axis (dE k)) (axis (dS (π k))) (θ k x, t) ∈ standardBall :=
    fun k x t hx0 hx ht => crossBox_subset_standardBall (hSmem' k x t hx0 hx ht)
  have hflat : ∀ (d : Fin 4) (t : ℝ), |t| ≤ 1 → flatEnd (axis d) (5 / 2) t ∈ standardBall :=
    fun d t ht => flatEnd_mem_standardBall d (by rw [abs_of_pos] <;> norm_num) ht
  -- the pieces
  let R : Fin m ⊕ (Fin 2 ⊕ Fin 2) → ℝ × ℝ → V := Sum.elim bZ (Sum.elim Λ S)
  let ℓ : Fin m ⊕ (Fin 2 ⊕ Fin 2) → ℝ := Sum.elim (fun _ => 1) (Sum.elim len L)
  let ν : Equiv.Perm (Fin m ⊕ (Fin 2 ⊕ Fin 2)) := Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr π (Equiv.refl _)))
  obtain ⟨ρ, hρ, hρS, hρE⟩ : ∃ ρ : ℝ, 0 < ρ ∧ (∀ k, ρ ≤ lS k / 2) ∧ ∀ k, ρ ≤ lE k / 2 := by
    have h1 := hcut.lS_pos 0
    have h2 := hcut.lS_pos 1
    have h3 := hcut.lE_pos 0
    have h4 := hcut.lE_pos 1
    refine ⟨min (min (lS 0 / 2) (lS 1 / 2)) (min (lE 0 / 2) (lE 1 / 2)),
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)),
      ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _)⟩
    · rw [Fin.forall_fin_two]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
  have hR : ∀ p, ContDiff ℝ ∞ (R p) := by
    rintro (j | k | k)
    · exact hZsm j
    · exact hcut.contDiff k
    · exact contDiff_chartStrip hφ (hθ k)
  have hℓ : ∀ p, 0 < ℓ p := by
    rintro (j | k | k)
    · exact one_pos
    · exact hcut.len_pos k
    · exact hLpos k
  have hjoin : ∀ p x t, |x| < ρ → |t| ≤ 1 → R (ν p) (x, t) = R p (ℓ p + x, t) := by
    rintro (j | k | k) x t hx ht
    · show bZ j (x, t) = bZ j (1 + x, t)
      rw [add_comm, hZper]
    · exact hAS k x t (hx.le.trans (hρE k)) ht
    · exact hSA k x t (hx.le.trans (hρS (π k))) ht
  have himm : ∀ p x t, 0 ≤ x → x ≤ ℓ p → |t| ≤ 1 → Injective (fderiv ℝ (R p) (x, t)) := by
    rintro (j | k | k) x t hx0 hx ht
    · exact hZimm j x t ht
    · exact hcut.injective_fderiv k x t hx0 hx ht
    · exact injective_fderiv_chartStrip hφ hder (hperp k) (hθ k) ht (hSmem k x t hx0 hx ht)
  -- a strip of the cut and a strip of the smoothing share no point of their half-open pieces
  have hASne : ∀ k k' x y t t', 0 ≤ x → x < len k → 0 ≤ y → y < L k' → |t| ≤ 1 → |t'| ≤ 1 →
      Λ k (x, t) ≠ S k' (y, t') := by
    intro k k' x y t t' hx0 hx hy0 hy ht ht' h
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · have h1 := hcut.start k 0 t (by rw [abs_zero]; have := hcut.lS_pos k; positivity) ht
      rw [zero_div, add_zero] at h1
      rcases eq_or_lt_of_le hy0 with rfl | hy0'
      · have h2 : S k' (0, t') = φ (flatEnd (axis (dE k')) (5 / 2) (-t')) := by
          simp only [hSdef]
          rw [chartStrip_of_le (hperp k') (hθ k') (hcut.lE_pos k')
            (by have := hcut.lE_pos k'; positivity) ht', zero_div, sub_zero]
        rw [h1, h2] at h
        exact hcut.start_ne_stop k k' (flatEnd_inj (by norm_num) ht (by rwa [abs_neg])
          (hinj (hflat _ _ ht) (hflat _ _ (by rwa [abs_neg])) h)).1
      · rw [h1] at h
        have h3 := hinj (hflat _ _ ht) (hSmem k' y t' hy0 hy.le ht') h
        obtain ⟨j, hj⟩ := exists_abs_flatEnd_eq (dS k) (by norm_num : (0 : ℝ) ≤ 5 / 2) t
        have h4 := abs_chartStrip_lt (hperp k') (hθ k') (hcut.lE_pos k') (hcut.lS_pos (π k'))
          hy0' hy ht' j
        rw [← h3, hj] at h4
        exact lt_irrefl _ h4
    · exact hcut.notMem k x t hx0' hx ht (h ▸ hSbox k' y t' hy0 hy.le ht')
  -- the two strips of the smoothing are embedded and disjoint
  have hSS : ∀ k k' x y t t', 0 ≤ x → x ≤ L k → 0 ≤ y → y ≤ L k' → |t| ≤ 1 → |t'| ≤ 1 →
      S k (x, t) = S k' (y, t') → k = k' ∧ x = y ∧ t = t' := by
    intro k k' x y t t' hx0 hx hy0 hy ht ht' h
    by_cases hkk : k = k'
    · subst hkk
      exact ⟨rfl, chartStrip_inj hinj (hperp k) (hθ k) ht ht' (hSmem k x t hx0 hx ht)
        (hSmem k y t' hy0 hy ht') h⟩
    · exfalso
      obtain ⟨p, hp, hpe⟩ := hSreg k x t hx0 hx ht
      obtain ⟨p', hp', hpe'⟩ := hSreg k' y t' hy0 hy ht'
      have hpp : p = p' := hinj (crossBox_subset_standardBall hp.2)
        (crossBox_subset_standardBall hp'.2) (hpe.trans (h.trans hpe'.symm))
      subst hpp
      have h01 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      rcases h01 k k' hkk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.1 hdisj hp.1 hp'.1
      · exact Set.disjoint_left.1 hdisj hp'.1 hp.1
  have hinj : ∀ p q x y t t', 0 ≤ x → x < ℓ p → 0 ≤ y → y < ℓ q → |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → p = q ∧ x = y ∧ t = t' := by
    rintro (j | k | k) (j' | k' | k') x y t t' hx0 hx hy0 hy ht ht' h
    · obtain ⟨rfl, htt, z, hz⟩ := hZinj j j' x t y t' ht ht' h
      refine ⟨rfl, ?_, htt⟩
      have hx1 : x < 1 := hx
      have hy1 : y < 1 := hy
      have h1 : (z : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < z := by linarith
      have h3 : z < 1 := by exact_mod_cast h1
      have h4 : -1 < z := by exact_mod_cast h2
      have h5 : z = 0 := by omega
      rw [hz, h5]
      simp
    · exact absurd h.symm (hcut.ne_band k' y t' j x t hy0 (le_of_lt hy) ht' ht)
    · have h' : bZ j (x, t) = S k' (y, t') := h
      exact absurd (h' ▸ hSbox k' y t' hy0 (le_of_lt hy) ht') (hcut.band_notMem j x t ht)
    · exact absurd h (hcut.ne_band k x t j' y t' hx0 (le_of_lt hx) ht ht')
    · obtain ⟨rfl, hxy, htt⟩ := hcut.inj k k' x y t t' hx0 (le_of_lt hx) hy0 (le_of_lt hy) ht ht' h
      exact ⟨rfl, hxy, htt⟩
    · exact absurd h (hASne k k' x y t t' hx0 hx hy0 hy ht ht')
    · have h' : bZ j' (y, t') = S k (x, t) := h.symm
      exact absurd (h' ▸ hSbox k x t hx0 (le_of_lt hx) ht) (hcut.band_notMem j' y t' ht')
    · exact absurd h.symm (hASne k' k y x t' t hy0 hy hx0 hx ht' ht)
    · obtain ⟨rfl, hxy, htt⟩ := hSS k k' x y t t' hx0 (le_of_lt hx) hy0 (le_of_lt hy) ht ht' h
      exact ⟨rfl, hxy, htt⟩
  obtain ⟨n', b', hb', hset, hcore, hlocal, -, hwin⟩ :=
    exists_isBandFamily_of_pieces_of_windows R ℓ ν hρ hR hℓ hjoin himm hinj
  -- the ends of the strips of the cut lie on the strips of the smoothing
  have hA0 : ∀ k t, |t| ≤ 1 → Λ k (0, t) = S (π.symm k) (L (π.symm k) + 0, t) := by
    intro k t ht
    have h1 := hSA (π.symm k) 0 t
      (by rw [abs_zero]; have := hcut.lS_pos (π (π.symm k)); positivity) ht
    rwa [Equiv.apply_symm_apply] at h1
  have hA1 : ∀ k t, |t| ≤ 1 → Λ k (len k, t) = S k (0, t) := by
    intro k t ht
    have h1 := hAS k 0 t (by rw [abs_zero]; have := hcut.lE_pos k; positivity) ht
    rw [add_zero] at h1
    exact h1.symm
  refine ⟨n', b', hb', ?_, ?_, ?_, ?_, fun k => hwin (Sum.inr (Sum.inl k))⟩
  · -- the set swept out
    rw [hset]
    ext x
    simp only [mem_iUnion, mem_union, Sum.exists]
    constructor
    · rintro (⟨j, ⟨y, t⟩, ⟨-, ht⟩, rfl⟩ | ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨j, y, t, abs_le.2 ht, rfl⟩)
      · have ht' : |t| ≤ 1 := abs_le.2 ht
        rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · refine Or.inr ⟨π.symm k, ?_⟩
          show Λ k (0, t) ∈ _
          rw [hA0 k t ht', add_zero]
          exact hSreg _ _ _ (hLpos _).le le_rfl ht'
        · rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · refine Or.inr ⟨k, ?_⟩
            show Λ k (len k, t) ∈ _
            rw [hA1 k t ht']
            exact hSreg _ _ _ le_rfl (hLpos _).le ht'
          · exact Or.inl (Or.inr ⟨k, (y, t), ⟨⟨hy0, hy1⟩, ht⟩, rfl⟩)
      · exact Or.inr ⟨k, hSreg k y t hy.1 hy.2 (abs_le.2 ht)⟩
    · rintro ((⟨j, s, t, ht, rfl⟩ | ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) | ⟨k, hx⟩)
      · refine Or.inl ⟨j, (s - ⌊s⌋, t), ⟨⟨sub_nonneg.2 (Int.floor_le s), ?_⟩, abs_le.1 ht⟩, ?_⟩
        · show s - ⌊s⌋ ≤ 1
          linarith [Int.lt_floor_add_one s]
        · show bZ j (s - ⌊s⌋, t) = bZ j (s, t)
          have h1 := apply_add_int_of_periodic (hZper j) (-⌊s⌋) s t
          rw [← h1]
          congr 2
          push_cast
          ring
      · exact Or.inr (Or.inl ⟨k, (y, t), ⟨⟨hy.1.le, hy.2.le⟩, ht⟩, rfl⟩)
      · rw [← image_chartStrip (hperp k) (hθ k) (hcut.lE_pos k) (hcut.lS_pos (π k))] at hx
        exact Or.inr (Or.inr ⟨k, hx⟩)
  · -- the cores
    intro x
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    have hScore : ∀ k y, 0 ≤ y → y ≤ L k → S k (y, 0) ∈
        φ '' (smoothingCore (axis (dE k)) (axis (dS (π k))) ∩ crossBox) := by
      intro k y hy0 hy
      rw [← image_chartStrip_core (hperp k) (hθ k) (hcut.lE_pos k) (hcut.lS_pos (π k))]
      exact ⟨y, ⟨hy0, hy⟩, rfl⟩
    rw [hcore x]
    simp only [Sum.exists]
    constructor
    · rintro (⟨j, y, -, rfl⟩ | ⟨k, y, hy, rfl⟩ | ⟨k, y, hy, rfl⟩)
      · exact Or.inl ⟨j, y, rfl⟩
      · rcases eq_or_lt_of_le hy.1 with rfl | hy0
        · refine Or.inr (Or.inr ⟨π.symm k, ?_⟩)
          show Λ k (0, 0) ∈ _
          rw [hA0 k 0 h0, add_zero]
          exact hScore _ _ (hLpos _).le le_rfl
        · rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · refine Or.inr (Or.inr ⟨k, ?_⟩)
            show Λ k (len k, 0) ∈ _
            rw [hA1 k 0 h0]
            exact hScore _ _ le_rfl (hLpos _).le
          · exact Or.inr (Or.inl ⟨k, y, ⟨hy0, hy1⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨k, hScore k y hy.1 hy.2⟩)
    · rintro (⟨j, s, rfl⟩ | ⟨k, y, hy, rfl⟩ | ⟨k, hx⟩)
      · refine Or.inl ⟨j, s - ⌊s⌋, ⟨sub_nonneg.2 (Int.floor_le s), ?_⟩, ?_⟩
        · show s - ⌊s⌋ ≤ 1
          linarith [Int.lt_floor_add_one s]
        · show bZ j (s - ⌊s⌋, 0) = bZ j (s, 0)
          have h1 := apply_add_int_of_periodic (hZper j) (-⌊s⌋) s 0
          rw [← h1]
          congr 2
          push_cast
          ring
      · exact Or.inr (Or.inl ⟨k, y, ⟨hy.1.le, hy.2.le⟩, rfl⟩)
      · rw [← image_chartStrip_core (hperp k) (hθ k) (hcut.lE_pos k) (hcut.lS_pos (π k))] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact Or.inr (Or.inr ⟨k, y, hy, rfl⟩)
  · -- the local form
    intro i s
    obtain ⟨p, a, w, hw, hy, hev⟩ := hlocal i s
    have hself := hev.self_of_nhds
    have hfst : ContinuousAt (fun q : ℝ × ℝ => a + w * q.1) (s, 0) := by fun_prop
    have hsnd : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |q.2| ≤ 1 := by
      have hU : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hU] with q hq
      exact abs_le.2 hq.2
    rcases p with j | k | k
    · exact Or.inl ⟨j, a, w, hw, hev⟩
    · have hself' : b' i (s, 0) = Λ k (a + w * s, 0) := hself
      have hev' : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = Λ k (a + w * q.1, q.2) := hev
      have hy' : 0 ≤ a + w * s ∧ a + w * s ≤ len k := hy
      rcases eq_or_lt_of_le hy'.1 with hy0 | hy0
      · -- the beginning of the strip
        refine Or.inr (Or.inr ⟨?_, π.symm k, fun x => θ (π.symm k) (L (π.symm k) + (a + w * x)),
          (hθ (π.symm k)).contDiff.comp (by fun_prop), ?_, ?_, ?_⟩)
        · rw [hself', ← hy0, hA0 k 0 (by simp), add_zero]
          exact hSbox _ _ _ (hLpos _).le le_rfl (by simp)
        · have hd : HasDerivAt (fun x : ℝ => θ (π.symm k) (L (π.symm k) + (a + w * x)))
              (deriv (θ (π.symm k)) (L (π.symm k) + (a + w * s)) * w) s := by
            have h1 : HasDerivAt (fun x : ℝ => L (π.symm k) + (a + w * x)) w s := by
              simpa using (((hasDerivAt_id s).const_mul w).const_add a).const_add
                (L (π.symm k))
            exact (((hθ (π.symm k)).contDiff.differentiable (by simp)) _).hasDerivAt.comp s h1
          rw [hd.deriv]
          exact mul_ne_zero ((hθ (π.symm k)).deriv_pos _).ne' hw.ne'
        · show smoothingStrip _ _ (θ (π.symm k) (L (π.symm k) + (a + w * s)), 0) ∈ crossBox
          rw [← hy0, add_zero]
          exact hSmem' _ _ _ (hLpos _).le le_rfl (by simp)
        · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |a + w * q.1| < lS k / 2 := by
            refine hfst.eventually (p := fun y : ℝ => |y| < lS k / 2) ?_
            have h2 : |a + w * s| < lS k / 2 := by
              rw [← hy0, abs_zero]
              have := hcut.lS_pos k
              positivity
            exact (continuous_abs.tendsto _).eventually (Iio_mem_nhds h2)
          filter_upwards [hev', h1, hsnd] with q hq hq1 hq2
          have h3 := hSA (π.symm k) (a + w * q.1) q.2
            (by rw [Equiv.apply_symm_apply]; exact hq1.le) hq2
          rw [Equiv.apply_symm_apply] at h3
          rw [hq, h3]
          simp only [hSdef, chartStrip, Equiv.apply_symm_apply]
      · rcases eq_or_lt_of_le hy'.2 with hy1 | hy1
        · -- the end of the strip
          refine Or.inr (Or.inr ⟨?_, k, fun x => θ k (a + w * x - len k),
            (hθ k).contDiff.comp (by fun_prop), ?_, ?_, ?_⟩)
          · rw [hself', hy1, hA1 k 0 (by simp)]
            exact hSbox _ _ _ le_rfl (hLpos _).le (by simp)
          · have hd : HasDerivAt (fun x : ℝ => θ k (a + w * x - len k))
                (deriv (θ k) (a + w * s - len k) * w) s := by
              have h1 : HasDerivAt (fun x : ℝ => a + w * x - len k) w s := by
                simpa using (((hasDerivAt_id s).const_mul w).const_add a).sub_const (len k)
              exact (((hθ k).contDiff.differentiable (by simp)) _).hasDerivAt.comp s h1
            rw [hd.deriv]
            exact mul_ne_zero ((hθ k).deriv_pos _).ne' hw.ne'
          · show smoothingStrip _ _ (θ k (a + w * s - len k), 0) ∈ crossBox
            rw [hy1, sub_self]
            exact hSmem' _ _ _ le_rfl (hLpos _).le (by simp)
          · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (s, 0), |a + w * q.1 - len k| < lE k / 2 := by
              have hc : ContinuousAt (fun q : ℝ × ℝ => a + w * q.1 - len k) (s, 0) := by
                fun_prop
              refine hc.eventually (p := fun y : ℝ => |y| < lE k / 2) ?_
              have h2 : |a + w * s - len k| < lE k / 2 := by
                rw [hy1, sub_self, abs_zero]
                have := hcut.lE_pos k
                positivity
              exact (continuous_abs.tendsto _).eventually (Iio_mem_nhds h2)
            filter_upwards [hev', h1, hsnd] with q hq hq1 hq2
            have h3 := hAS k (a + w * q.1 - len k) q.2 hq1.le hq2
            rw [add_sub_cancel] at h3
            rw [hq, ← h3]
            simp only [hSdef, chartStrip]
        · exact Or.inr (Or.inl ⟨k, a, w, hw, ⟨hy0, hy1⟩, hev'⟩)
    · have hself' : b' i (s, 0) = S k (a + w * s, 0) := hself
      have hev' : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = S k (a + w * q.1, q.2) := hev
      have hy' : 0 ≤ a + w * s ∧ a + w * s ≤ L k := hy
      refine Or.inr (Or.inr ⟨?_, k, fun x => θ k (a + w * x),
        (hθ k).contDiff.comp (by fun_prop), ?_, ?_, ?_⟩)
      · rw [hself']
        exact hSbox _ _ _ hy'.1 hy'.2 (by simp)
      · have hd : HasDerivAt (fun x : ℝ => θ k (a + w * x)) (deriv (θ k) (a + w * s) * w) s := by
          have h1 : HasDerivAt (fun x : ℝ => a + w * x) w s := by
            simpa using ((hasDerivAt_id s).const_mul w).const_add a
          exact (((hθ k).contDiff.differentiable (by simp)) _).hasDerivAt.comp s h1
        rw [hd.deriv]
        exact mul_ne_zero ((hθ k).deriv_pos _).ne' hw.ne'
      · exact hSmem' _ _ _ hy'.1 hy'.2 (by simp)
      · filter_upwards [hev'] with q hq
        rw [hq]
        simp only [hSdef, chartStrip]
  · -- the bands away from the crossing are bands of the new family
    intro j
    obtain ⟨i, a, w, hw, h⟩ := hwin (Sum.inl j)
    have hwin' : ∀ x t, 0 ≤ x → x ≤ 1 → |t| ≤ 1 → b' i (a + w * x, t) = bZ j (x, t) := h
    have h0 : |(0 : ℝ)| ≤ 1 := by simp
    obtain ⟨-, hper', -, hinj'⟩ := isBandFamily_iff_fderiv.1 hb'
    -- the speed is an integer
    have e1 : b' i (a + w * 0, 0) = b' i (a + w * 1, 0) := by
      rw [hwin' 0 0 le_rfl zero_le_one h0, hwin' 1 0 zero_le_one le_rfl h0, ← hZper j 0 0,
        zero_add]
    obtain ⟨-, -, N, hN⟩ := hinj' i i _ _ _ _ h0 h0 e1
    have hwN : w = N := by linarith
    have hN1 : (1 : ℝ) ≤ N := by
      have h1 : (0 : ℝ) < N := hwN ▸ hw
      have h2 : (0 : ℤ) < N := by exact_mod_cast h1
      have h3 : (1 : ℤ) ≤ N := by omega
      exact_mod_cast h3
    -- the speed is one
    have hw1 : w = 1 := by
      by_contra hne
      have hN2 : (1 : ℝ) < N := lt_of_le_of_ne hN1 fun h => hne (by rw [hwN, ← h])
      have hx0 : (0 : ℝ) ≤ 1 / N := by positivity
      have hx1 : (1 : ℝ) / N ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hN1
      have e2 : bZ j (1 / N, 0) = bZ j (0, 0) := by
        rw [← hwin' (1 / N) 0 hx0 hx1 h0, ← hwin' 0 0 le_rfl zero_le_one h0, hwN,
          mul_one_div_cancel (by linarith), mul_zero, add_zero, hper']
      obtain ⟨-, -, M, hM⟩ := hZinj j j _ _ _ _ h0 h0 e2
      have hM' : (M : ℝ) = -(1 / N) := by linarith
      have hlt : (1 : ℝ) / N < 1 := by
        rw [div_lt_one (by linarith)]
        exact hN2
      have hpos : (0 : ℝ) < 1 / N := by positivity
      have hM1 : (-1 : ℝ) < M := by linarith
      have hM0 : (M : ℝ) < 0 := by linarith
      have hM1' : -1 < M := by exact_mod_cast hM1
      have hM0' : M < 0 := by exact_mod_cast hM0
      omega
    refine ⟨i, a, fun s t ht => ?_⟩
    have hfl : 0 ≤ s - ⌊s⌋ := sub_nonneg.2 (Int.floor_le s)
    have hfl1 : s - ⌊s⌋ ≤ 1 := by linarith [Int.lt_floor_add_one s]
    have h3 := hwin' (s - ⌊s⌋) t hfl hfl1 ht
    rw [hw1, one_mul] at h3
    have h4 := apply_add_int_of_periodic (hper' i) ⌊s⌋ (a + (s - ⌊s⌋)) t
    have h5 := apply_add_int_of_periodic (hZper j) ⌊s⌋ (s - ⌊s⌋) t
    have e3 : a + (s - ⌊s⌋) + ⌊s⌋ = a + s := by ring
    have e4 : s - ⌊s⌋ + ⌊s⌋ = s := by ring
    rw [e3] at h4
    rw [e4] at h5
    rw [h4, h3, h5]

end KauffmanSphere

end Skein
