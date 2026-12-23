/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.StandardCrossingBasic
import Canon.Lemmas.Skein.Kauffman.TwistDensity
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The bands of the changed crossing

Let a family of bands `b` of `ℝ³` be in standard position at a crossing
(`Skein.KauffmanSphere.IsStandardCrossing`).  The crossing is changed by changing the heights of
its two strands: the upper strand is pushed down by twice its height over the plane of the
crossing and the lower strand is pushed up by twice its depth.  In a formula, with the window
coordinates `τ₁`, `τ₂` of the two strands along their bands (`Skein.StripSurgery.coord`), the
new family is

`b' i (s, t) = b i (s, t) + 2 η (-[i = i₁] hill (τ₁ s) + [i = i₂] hill (τ₂ s)) e₃`.

The change is a smooth function of the parameter along the band alone, so the new bands are
smooth on the whole parameter plane; in the two windows they are the two bands of the crossing
with the other strand on top, seen in the chart, and elsewhere they are the old bands.

## Main results

* `Skein.KauffmanSphere.exists_bands_of_crossingChange`: the family `b'` is a family of bands
  which sweeps out the bands of `b` outside the box of the crossing and the crossing with the
  other strand on top inside; its cores have the same vertical projection as the cores of `b`,
  are the cores of `b` outside the box, and have the opposite height over the centre of the
  chart inside; and the total twist against the blackboard framing is the same.
* `Skein.KauffmanSphere.exists_bands_of_crossingChange_local`: the same with the local reason
  for the last clause: near every point of a core either the two families are equal, or both are
  swept by horizontal segments orthogonal to the core.
* `Skein.KauffmanSphere.exists_bands_of_crossingChange_of_windows`,
  `Skein.KauffmanSphere.exists_bands_of_crossingChange_local_of_windows`: the two statements with
  the further clause that `b'` and `b` take the same value at every parameter, on the core or
  not, at which the band of `b` lies outside the box.
* `Skein.KauffmanSphere.fderiv_of_window`, `Skein.KauffmanSphere.horizontal_of_window`,
  `Skein.KauffmanSphere.injective_fderiv_of_window`: the partial derivatives of a band in a
  window in which it is a strand of a standard crossing in the chart.
-/

open Set
open scoped Manifold ContDiff Topology

open Diagram

noncomputable section

namespace Skein

namespace KauffmanSphere

open StripSurgery (coord)

/-! ### The height over a short window -/

/-- Near a point of a short window, the window coordinate is an affine function. -/
theorem eventually_coord_eq {t₀ c : ℝ} (hc0 : c ≠ 0) (hc : |c| < 1 / 6) {s : ℝ}
    (hs : |coord t₀ c s| ≤ 3) :
    ∀ᶠ s' in 𝓝 s, coord t₀ c s' = (s' - t₀ - round (s - t₀)) / c := by
  have hgap : StripSurgery.gap (s - t₀) < 1 / 2 := by
    rw [StripSurgery.abs_coord, div_le_iff₀ (abs_pos.2 hc0)] at hs
    linarith
  have hev : ∀ᶠ x in 𝓝 (s - t₀), round x = round (s - t₀) :=
    StripSurgery.eventually_round_eq hgap
  have hcont : ContinuousAt (fun s' : ℝ => s' - t₀) s := by fun_prop
  filter_upwards [hcont.eventually hev] with s' hs'
  rw [coord, hs']

/-- The height of a strand of the standard crossing over a short window of a band, as a function
of the parameter of the band: the hill of the window coordinate. -/
def windowHill (t₀ c s : ℝ) : ℝ :=
  hill (coord t₀ c s)

/-- The height over a window has period `1`. -/
theorem windowHill_add_one (t₀ c s : ℝ) : windowHill t₀ c (s + 1) = windowHill t₀ c s := by
  rw [windowHill, StripSurgery.coord_add_one, windowHill]

/-- The height over a window vanishes outside the part `|τ| < 1` of the window. -/
theorem windowHill_eq_zero {t₀ c s : ℝ} (h : 1 ≤ |coord t₀ c s|) : windowHill t₀ c s = 0 :=
  hill_of_one_le h

/-- The height over a short window is a smooth function of the parameter of the band. -/
theorem contDiff_windowHill {t₀ c : ℝ} (hc0 : c ≠ 0) (hc : |c| < 1 / 6) :
    ContDiff ℝ ∞ (windowHill t₀ c) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  by_cases hs : |coord t₀ c s| ≤ 3
  · have h1 : windowHill t₀ c =ᶠ[𝓝 s] fun s' => hill ((s' - t₀ - round (s - t₀)) / c) := by
      filter_upwards [eventually_coord_eq hc0 hc hs] with s' hs'
      rw [windowHill, hs']
    have h2 : ContDiff ℝ ∞ fun s' : ℝ => hill ((s' - t₀ - round (s - t₀)) / c) :=
      contDiff_hill.comp (by fun_prop)
    exact h2.contDiffAt.congr_of_eventuallyEq h1
  · have h1 : windowHill t₀ c =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      have hev : ∀ᶠ s' in 𝓝 s, 1 < |coord t₀ c s'| :=
        (StripSurgery.continuous_abs_coord t₀).continuousAt.eventually
          (lt_mem_nhds (by linarith [not_le.1 hs]))
      filter_upwards [hev] with s' hs'
      exact windowHill_eq_zero hs'.le
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-! ### A strand of a standard crossing in the chart -/

/-- The point `(τ, σ)` of a strand of a standard crossing in the chart `boxChart q₀ ε η`: the
strand runs along the `j`-th axis, is `1/4` wide along the `l`-th axis, and has the height
`κ * hill τ`. -/
def stripPt (q₀ : E3) (ε η : ℝ) (j l : Fin 3) (κ τ σ : ℝ) : E3 :=
  q₀ + (ε * τ) • EuclideanSpace.single j (1 : ℝ) +
    (ε * (σ / 4)) • EuclideanSpace.single l (1 : ℝ) +
    (η * κ * hill τ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The partial derivatives of a band at a point of a window in which it is a strand of a
standard crossing. -/
theorem fderiv_of_window {β : ℝ × ℝ → E3} {q₀ : E3} {ε η κ t₀ c e : ℝ} {j l : Fin 3}
    (hc0 : c ≠ 0) (hc : |c| < 1 / 6)
    (hβ : ∀ s t, |coord t₀ c s| ≤ 3 → |t| ≤ 1 →
      β (s, t) = stripPt q₀ ε η j l κ (coord t₀ c s) (e * t))
    {s t : ℝ} (hs : |coord t₀ c s| ≤ 3) (ht : |t| ≤ 1) (hd : DifferentiableAt ℝ β (s, t)) :
    fderiv ℝ β (s, t) (1, 0) = (ε / c) • EuclideanSpace.single j (1 : ℝ) +
        (η * κ * deriv hill (coord t₀ c s) / c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
      fderiv ℝ β (s, t) (0, 1) = (ε * (e / 4)) • EuclideanSpace.single l (1 : ℝ) := by
  set k : ℤ := round (s - t₀) with hk
  set a : ℝ := t₀ + k with ha
  have hcpos : 0 < |c| := abs_pos.2 hc0
  set R : Set (ℝ × ℝ) := Icc (a - 3 * |c|) (a + 3 * |c|) ×ˢ Icc (-1 : ℝ) 1 with hR
  set G : ℝ × ℝ → E3 := fun q => stripPt q₀ ε η j l κ ((q.1 - a) / c) (e * q.2) with hG
  have hcoord : ∀ x : ℝ, |x - a| ≤ 3 * |c| → coord t₀ c x = (x - a) / c := by
    intro x hx
    have h1 : round (x - t₀) = k := by
      apply StripSurgery.round_eq_of_abs_sub_lt
      have : x - t₀ - (k : ℝ) = x - a := by rw [ha]; ring
      rw [this]
      linarith
    rw [coord, h1, ha, sub_sub]
  have hsa : |s - a| ≤ 3 * |c| := by
    have h1 : s - a = c * coord t₀ c s := by
      rw [coord, ha, hk]
      field_simp
      ring
    rw [h1, abs_mul]
    nlinarith
  have hmem : (s, t) ∈ R := by
    refine ⟨?_, abs_le.1 ht⟩
    have := abs_le.1 hsa
    constructor <;> linarith [this.1, this.2]
  have hRG : ∀ q ∈ R, β q = G q := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : |x - a| ≤ 3 * |c| := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have h3 : |coord t₀ c x| ≤ 3 := by
      rw [hcoord x hx', abs_div, div_le_iff₀ hcpos]
      exact hx'
    rw [hβ x y h3 (abs_le.2 hy), hcoord x hx']
  have hU : UniqueDiffWithinAt ℝ R (s, t) :=
    ((uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by norm_num))) _ hmem
  set τ : ℝ := (s - a) / c with hτ
  have hτ' : coord t₀ c s = τ := hcoord s hsa
  -- the derivative of the model
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ε * ((q.1 - a) / c))
      ((ε / c) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
    have h : HasDerivAt (fun x : ℝ => ε * ((x - a) / c)) (ε / c) s := by
      have := (((hasDerivAt_id s).sub_const a).div_const c).const_mul ε
      exact this.congr_deriv (by ring)
    have h' := HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => ε * ((x - a) / c)) (s, t) h
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, t)))
    exact h'
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ε * (e * q.2 / 4))
      ((ε * (e / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) := by
    have h : HasDerivAt (fun y : ℝ => ε * (e * y / 4)) (ε * (e / 4)) t := by
      have := (((hasDerivAt_id t).const_mul e).div_const 4).const_mul ε
      exact this.congr_deriv (by ring)
    have h' := HasDerivAt.comp_hasFDerivAt (h₂ := fun y : ℝ => ε * (e * y / 4)) (s, t) h
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, t)))
    exact h'
  have h3 : HasFDerivAt (fun q : ℝ × ℝ => η * κ * hill ((q.1 - a) / c))
      ((η * κ * deriv hill τ / c) • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
    have hh : HasDerivAt hill (deriv hill τ) τ :=
      ((contDiff_hill.differentiable (by simp)).differentiableAt).hasDerivAt
    have h : HasDerivAt (fun x : ℝ => η * κ * hill ((x - a) / c)) (η * κ * deriv hill τ / c) s := by
      have h4 : HasDerivAt (fun x : ℝ => (x - a) / c) (1 / c) s :=
        ((hasDerivAt_id s).sub_const a).div_const c
      have h5 : HasDerivAt (fun x : ℝ => hill ((x - a) / c)) (deriv hill τ * (1 / c)) s :=
        HasDerivAt.comp (h₂ := hill) (h := fun x : ℝ => (x - a) / c) s hh h4
      exact (h5.const_mul (η * κ)).congr_deriv (by ring)
    have h' := HasDerivAt.comp_hasFDerivAt (h₂ := fun x : ℝ => η * κ * hill ((x - a) / c)) (s, t) h
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, t)))
    exact h'
  have hGd := (((h1.smul_const (EuclideanSpace.single j (1 : ℝ))).add
      (h2.smul_const (EuclideanSpace.single l (1 : ℝ)))).add
      (h3.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).const_add q₀
  have hGd' : HasFDerivAt G _ (s, t) :=
    hGd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      simp only [hG, stripPt, Pi.add_apply]
      abel)
  have hfd : fderiv ℝ β (s, t) = fderiv ℝ G (s, t) := by
    rw [← hd.fderivWithin hU, fderivWithin_congr hRG (hRG _ hmem),
      hGd'.differentiableAt.fderivWithin hU]
  rw [hfd, hGd'.fderiv, hτ']
  constructor
  · simp
  · simp

/-- In a window in which a band is a strand of a standard crossing, the band is swept by
horizontal segments orthogonal to its core. -/
theorem horizontal_of_window {β : ℝ × ℝ → E3} {q₀ : E3} {ε η κ t₀ c e : ℝ} {j l : Fin 3}
    (hc0 : c ≠ 0) (hc : |c| < 1 / 6) (hjl : j ≠ l) (hl : l ≠ 2)
    (hβ : ∀ s t, |coord t₀ c s| ≤ 3 → |t| ≤ 1 →
      β (s, t) = stripPt q₀ ε η j l κ (coord t₀ c s) (e * t))
    (hd : Differentiable ℝ β) {s : ℝ} (hs : |coord t₀ c s| < 3) :
    ∀ᶠ s' in 𝓝 s, fderiv ℝ β (s', 0) (0, 1) 2 = 0 ∧
      inner ℝ (fderiv ℝ β (s', 0) (0, 1)) (fderiv ℝ β (s', 0) (1, 0)) = 0 := by
  have hev : ∀ᶠ s' in 𝓝 s, |coord t₀ c s'| < 3 :=
    (StripSurgery.continuous_abs_coord t₀).continuousAt.eventually (gt_mem_nhds hs)
  filter_upwards [hev] with s' hs'
  obtain ⟨h1, h2⟩ := fderiv_of_window hc0 hc hβ hs'.le (show |(0 : ℝ)| ≤ 1 by norm_num) (hd _)
  rw [h1, h2]
  constructor
  · simp [hl.symm]
  · simp [inner_add_right, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
      hjl.symm, hl]

/-- In a window in which a band is a strand of a standard crossing, the band is immersed. -/
theorem injective_fderiv_of_window {β : ℝ × ℝ → E3} {q₀ : E3} {ε η κ t₀ c e : ℝ} {j l : Fin 3}
    (hc0 : c ≠ 0) (hc : |c| < 1 / 6) (hε : ε ≠ 0) (he : e ≠ 0) (hjl : j ≠ l) (hj : j ≠ 2)
    (hβ : ∀ s t, |coord t₀ c s| ≤ 3 → |t| ≤ 1 →
      β (s, t) = stripPt q₀ ε η j l κ (coord t₀ c s) (e * t))
    {s t : ℝ} (hs : |coord t₀ c s| ≤ 3) (ht : |t| ≤ 1) (hd : DifferentiableAt ℝ β (s, t)) :
    Function.Injective (fderiv ℝ β (s, t)) := by
  obtain ⟨h1, h2⟩ := fderiv_of_window hc0 hc hβ hs ht hd
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have hdec : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by simp
  rw [hdec, map_add, map_smul, map_smul, h1, h2] at hxy
  have hj' := congrArg (fun v : E3 => v j) hxy
  have hl' := congrArg (fun v : E3 => v l) hxy
  simp [hjl, hj, hjl.symm] at hj' hl'
  have hx : x = 0 := by
    rcases hj' with h | h | h
    exacts [h, absurd h hε, absurd h hc0]
  have hy : y = 0 := by
    have h4 : ε * (e / 4) ≠ 0 := mul_ne_zero hε (div_ne_zero he (by norm_num))
    have h5 : y * (ε * (e / 4)) = 0 := by simpa [hx] using hl'
    exact (mul_eq_zero.1 h5).resolve_right h4
  rw [hx, hy]
  rfl

/-- The coordinates of a point of a strand. -/
theorem stripPt_apply (q₀ : E3) (ε η : ℝ) (j l : Fin 3) (κ τ σ : ℝ) (k : Fin 3) :
    stripPt q₀ ε η j l κ τ σ k = q₀ k + (if k = j then ε * τ else 0) +
      (if k = l then ε * (σ / 4) else 0) + (if k = 2 then η * κ * hill τ else 0) := by
  simp [stripPt]

/-- Pushing a strand down by twice its height gives the strand of the opposite height. -/
theorem stripPt_add (q₀ : E3) (ε η : ℝ) (j l : Fin 3) (κ τ σ : ℝ) :
    stripPt q₀ ε η j l κ τ σ + (-(2 * η * κ * hill τ)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      stripPt q₀ ε η j l (-κ) τ σ := by
  simp only [stripPt]
  module

/-- A strand is embedded. -/
theorem stripPt_inj {q₀ : E3} {ε η : ℝ} (hε : ε ≠ 0) {j l : Fin 3} (hjl : j ≠ l) (hj : j ≠ 2)
    (hl : l ≠ 2) {κ τ σ τ' σ' : ℝ}
    (h : stripPt q₀ ε η j l κ τ σ = stripPt q₀ ε η j l κ τ' σ') : τ = τ' ∧ σ = σ' := by
  have kj := congrArg (fun v : E3 => v j) h
  have kl := congrArg (fun v : E3 => v l) h
  simp only [stripPt_apply] at kj kl
  simp [hjl, hj, hl, hjl.symm] at kj kl
  refine ⟨kj.resolve_right hε, ?_⟩
  rcases kl with k | k
  · linarith
  · exact absurd k hε

/-- The two strands of the crossing with the other strand on top are disjoint. -/
theorem stripPt_ne_stripPt {q₀ : E3} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {τ σ τ' σ' : ℝ}
    (hσ' : |σ'| ≤ 1) : stripPt q₀ ε η 0 1 (-1) τ σ ≠ stripPt q₀ ε η 1 0 1 τ' σ' := by
  intro h
  have k0 := congrArg (fun v : E3 => v 0) h
  have k2 := congrArg (fun v : E3 => v 2) h
  simp only [stripPt_apply] at k0 k2
  simp at k0 k2
  have h1 := hill_nonneg τ
  have h2 := hill_nonneg τ'
  have h3 : hill τ = 0 := by nlinarith
  have h4 : 1 ≤ |τ| := hill_eq_zero_iff.1 h3
  have h5 : τ = σ' / 4 := by
    rcases k0 with k | k
    · linarith
    · exact absurd k hε.ne'
  rw [h5, abs_div] at h4
  norm_num at h4
  linarith

/-! ### The four bands of the two crossings in the chart -/

/-- The upper band of the standard crossing in the chart. -/
theorem boxChart_overStrip (q₀ : E3) (ε η τ σ : ℝ) :
    boxChart q₀ ε η (overStrip (τ, σ)) = stripPt q₀ ε η 0 1 1 τ σ := by
  ext k
  fin_cases k <;> simp [stripPt_apply, overStrip]

/-- The lower band of the standard crossing in the chart. -/
theorem boxChart_underStrip (q₀ : E3) (ε η τ σ : ℝ) :
    boxChart q₀ ε η (underStrip (τ, σ)) = stripPt q₀ ε η 1 0 (-1) τ σ := by
  ext k
  fin_cases k <;> simp [stripPt_apply, underStrip]

/-- The lower band of the crossing with the other strand on top, in the chart. -/
theorem boxChart_oppositeUnderStrip (q₀ : E3) (ε η τ σ : ℝ) :
    boxChart q₀ ε η (oppositeUnderStrip (τ, σ)) = stripPt q₀ ε η 0 1 (-1) τ σ := by
  ext k
  fin_cases k <;> simp [stripPt_apply, oppositeUnderStrip]

/-- The upper band of the crossing with the other strand on top, in the chart. -/
theorem boxChart_oppositeOverStrip (q₀ : E3) (ε η τ σ : ℝ) :
    boxChart q₀ ε η (oppositeOverStrip (τ, σ)) = stripPt q₀ ε η 1 0 1 τ σ := by
  ext k
  fin_cases k <;> simp [stripPt_apply, oppositeOverStrip]

/-- The part `|τ| ≤ 5/2` of the upper band of the standard crossing lies in the box. -/
theorem overStrip_mem_crossBox {τ σ : ℝ} (hτ : |τ| ≤ 5 / 2) (hσ : |σ| ≤ 1) :
    overStrip (τ, σ) ∈ crossBox := by
  have h1 := hill_nonneg τ
  have h2 := hill_le_one τ
  intro k
  fin_cases k
  · simpa [overStrip] using hτ
  · simp only [overStrip]
    have : |σ / 4| ≤ 5 / 2 := by rw [abs_div]; norm_num; linarith
    simpa using this
  · simp only [overStrip]
    have : |hill τ| ≤ 5 / 2 := by rw [abs_of_nonneg h1]; linarith
    simpa using this

/-- The part `|τ| ≤ 5/2` of the lower band of the standard crossing lies in the box. -/
theorem underStrip_mem_crossBox {τ σ : ℝ} (hτ : |τ| ≤ 5 / 2) (hσ : |σ| ≤ 1) :
    underStrip (τ, σ) ∈ crossBox := by
  have h1 := hill_nonneg τ
  have h2 := hill_le_one τ
  intro k
  fin_cases k
  · simp only [underStrip]
    have : |σ / 4| ≤ 5 / 2 := by rw [abs_div]; norm_num; linarith
    simpa using this
  · simpa [underStrip] using hτ
  · simp only [underStrip]
    have : |-hill τ| ≤ 5 / 2 := by rw [abs_neg, abs_of_nonneg h1]; linarith
    simpa using this

/-- The part `|τ| ≤ 5/2` of the lower band of the crossing with the other strand on top is a
part of that crossing in the box. -/
theorem oppositeUnderStrip_mem {τ σ : ℝ} (hτ : |τ| ≤ 5 / 2) (hσ : |σ| ≤ 1) :
    oppositeUnderStrip (τ, σ) ∈ oppositeCrossingTangle ∩ crossBox := by
  have h1 := hill_nonneg τ
  have h2 := hill_le_one τ
  have h3 : |σ / 4| ≤ 1 / 4 := by rw [abs_div]; norm_num; linarith
  refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
  · simpa [oppositeUnderStrip] using h3
  · simp [oppositeUnderStrip]
  · intro k
    fin_cases k
    · simpa [oppositeUnderStrip] using hτ
    · simp only [oppositeUnderStrip]
      have : |σ / 4| ≤ 5 / 2 := by linarith
      simpa using this
    · simp only [oppositeUnderStrip]
      have : |-hill τ| ≤ 5 / 2 := by rw [abs_neg, abs_of_nonneg h1]; linarith
      simpa using this

/-- The part `|τ| ≤ 5/2` of the upper band of the crossing with the other strand on top is a
part of that crossing in the box. -/
theorem oppositeOverStrip_mem {τ σ : ℝ} (hτ : |τ| ≤ 5 / 2) (hσ : |σ| ≤ 1) :
    oppositeOverStrip (τ, σ) ∈ oppositeCrossingTangle ∩ crossBox := by
  have h1 := hill_nonneg τ
  have h2 := hill_le_one τ
  have h3 : |σ / 4| ≤ 1 / 4 := by rw [abs_div]; norm_num; linarith
  refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
  · simpa [oppositeOverStrip] using h3
  · simp [oppositeOverStrip]
  · intro k
    fin_cases k
    · simp only [oppositeOverStrip]
      have : |σ / 4| ≤ 5 / 2 := by linarith
      simpa using this
    · simpa [oppositeOverStrip] using hτ
    · simp only [oppositeOverStrip]
      have : |hill τ| ≤ 5 / 2 := by rw [abs_of_nonneg h1]; linarith
      simpa using this

/-! ### Windows of a family of bands -/

/-- A window of a band in which it is a given strip, in terms of the window coordinate. -/
theorem apply_eq_of_window {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {i : Fin n} {t₀ c e : ℝ} (hc0 : c ≠ 0)
    (he : |e| = 1) {g : ℝ × ℝ → E3}
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * t, e * s) = g (t, s))
    {s t : ℝ} (hs : |coord t₀ c s| ≤ 3) (ht : |t| ≤ 1) :
    b i (s, t) = g (coord t₀ c s, e * t) := by
  have hee : e * e = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 he with rfl | rfl <;> norm_num
  have e1 := h (coord t₀ c s) (abs_le.1 hs) (e * t)
    (abs_le.1 (by rw [abs_mul, he, one_mul]; exact ht))
  rw [← mul_assoc, hee, one_mul] at e1
  have e2 := apply_add_int_of_periodic (hper i) (round (s - t₀)) (t₀ + c * coord t₀ c s) t
  rw [StripSurgery.mul_coord hc0] at e2
  rw [e2, e1]

/-- A window of a band which is embedded is short: `6 |c| < 1`. -/
theorem abs_lt_of_window {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) {i : Fin n} {t₀ c : ℝ} (hc0 : c ≠ 0)
    {g : ℝ → E3} (hg : Function.Injective g)
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, b i (t₀ + c * t, 0) = g t) : |c| < 1 / 6 := by
  by_contra hlt
  have hlt : 1 / 6 ≤ |c| := not_lt.1 hlt
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have ht : |1 / (2 * c)| ≤ 3 := by
    rw [abs_div, abs_one, abs_mul, abs_two, div_le_iff₀ (by positivity)]
    linarith
  have hm : (1 / (2 * c) : ℝ) ∈ Icc (-3 : ℝ) 3 := abs_le.1 ht
  have hm' : (-(1 / (2 * c)) : ℝ) ∈ Icc (-3 : ℝ) 3 := by
    constructor <;> linarith [hm.1, hm.2]
  have e1 := h _ hm
  have e2 := h _ hm'
  have e3 : t₀ + c * (1 / (2 * c)) = t₀ + c * -(1 / (2 * c)) + 1 := by
    field_simp
    ring
  rw [e3, hper, e2] at e1
  have e4 : (1 / (2 * c) : ℝ) = -(1 / (2 * c)) := (hg e1).symm
  have h6 : (1 / (2 * c) : ℝ) ≠ 0 := by positivity
  exact h6 (by linarith)

/-! ### The changed crossing -/

/-- (P1b) **The bands of the changed crossing**, local form with the points outside the box.  Let
the family of bands `b` be in standard position at a crossing.  Then there is a family of bands
`b'`, with as many bands, which sweeps out the bands of `b` outside the box of the crossing and
the crossing with the other strand on top inside, the two bands of that crossing being lengthwise
pieces of bands of `b'`.  The cores of `b'` have the same vertical projection as the cores of
`b`, are equal to them outside the box, and have the opposite height over the centre of the chart
inside the box.  Near every point of a core either the two families are equal, or both are swept
by horizontal segments orthogonal to the core.  Moreover the two families take the same value at
every parameter at which the band of `b` lies outside the box. -/
theorem exists_bands_of_crossingChange_local_of_windows {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (b' : Fin n → ℝ × ℝ → E3) (_ : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeOverStrip ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeUnderStrip ∧
      (∀ i s, vertProj (b' i (s, 0)) = vertProj (b i (s, 0))) ∧
      (∀ i s, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox → b' i (s, 0) = b i (s, 0)) ∧
      (∀ i s, b i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
        b' i (s, 0) 2 - q₀ 2 = -(b i (s, 0) 2 - q₀ 2)) ∧
      (∀ i s, (∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), b' i p = b i p) ∨
        ((∀ᶠ s' in 𝓝 s, fderiv ℝ (b i) (s', 0) (0, 1) 2 = 0 ∧
            inner ℝ (fderiv ℝ (b i) (s', 0) (0, 1)) (fderiv ℝ (b i) (s', 0) (1, 0)) = 0) ∧
          ∀ᶠ s' in 𝓝 s, fderiv ℝ (b' i) (s', 0) (0, 1) 2 = 0 ∧
            inner ℝ (fderiv ℝ (b' i) (s', 0) (0, 1)) (fderiv ℝ (b' i) (s', 0) (1, 0)) = 0)) ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ boxChart q₀ ε η '' crossBox → b' i (s, t) = b i (s, t) := by
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, h₁⟩ := hs.cross_over
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, h₂⟩ := hs.cross_under
  have hε := hs.pos_fst
  have hη := hs.pos_snd
  have hinter := hs.inter
  have hAinj : Function.Injective (boxChart q₀ ε η) := boxChart_injective hε.ne' hη.ne'
  obtain ⟨hsm, hper, himm, hinj, -⟩ := hb
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    simp at he₂
  have hee₁ : e₁ * e₁ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 he₁ with rfl | rfl <;> norm_num
  have hee₂ : e₂ * e₂ = 1 := by
    rcases (abs_eq (zero_le_one' ℝ)).1 he₂ with rfl | rfl <;> norm_num
  -- the windows are short
  have hc₁' : |c₁| < 1 / 6 := by
    refine abs_lt_of_window hper (i := i₁) (t₀ := t₁) hc₁
      (g := fun t => boxChart q₀ ε η (overStrip (t, 0))) ?_ ?_
    · intro t t' h
      have := congrArg (fun v : E3 => v 0) (hAinj h)
      simpa [overStrip] using this
    · intro t ht
      have := h₁ t ht 0 (by constructor <;> norm_num)
      rwa [mul_zero] at this
  have hc₂' : |c₂| < 1 / 6 := by
    refine abs_lt_of_window hper (i := i₂) (t₀ := t₂) hc₂
      (g := fun t => boxChart q₀ ε η (underStrip (t, 0))) ?_ ?_
    · intro t t' h
      have := congrArg (fun v : E3 => v 1) (hAinj h)
      simpa [underStrip] using this
    · intro t ht
      have := h₂ t ht 0 (by constructor <;> norm_num)
      rwa [mul_zero] at this
  -- the two strands of the crossing in the window coordinates
  have hB₁ : ∀ s t, |coord t₁ c₁ s| ≤ 3 → |t| ≤ 1 →
      b i₁ (s, t) = stripPt q₀ ε η 0 1 1 (coord t₁ c₁ s) (e₁ * t) := by
    intro s t hs' ht
    rw [apply_eq_of_window (g := fun p => boxChart q₀ ε η (overStrip p)) hper hc₁ he₁ h₁ hs' ht]
    exact boxChart_overStrip _ _ _ _ _
  have hB₂ : ∀ s t, |coord t₂ c₂ s| ≤ 3 → |t| ≤ 1 →
      b i₂ (s, t) = stripPt q₀ ε η 1 0 (-1) (coord t₂ c₂ s) (e₂ * t) := by
    intro s t hs' ht
    rw [apply_eq_of_window (g := fun p => boxChart q₀ ε η (underStrip p)) hper hc₂ he₂ h₂ hs' ht]
    exact boxChart_underStrip _ _ _ _ _
  -- the two windows are disjoint
  have hdisj : i₁ = i₂ → ∀ s, |coord t₁ c₁ s| ≤ 3 → |coord t₂ c₂ s| ≤ 3 → False := by
    intro hi s hs1 hs2
    have e1 := hB₁ s 0 hs1 (by norm_num)
    have e2 := hB₂ s 0 hs2 (by norm_num)
    rw [hi, e2] at e1
    have k0 := congrArg (fun v : E3 => v 0) e1
    have k1 := congrArg (fun v : E3 => v 1) e1
    have k2 := congrArg (fun v : E3 => v 2) e1
    simp only [stripPt_apply] at k0 k1 k2
    simp at k0 k1 k2
    rw [k0.resolve_left hε.ne', k1.resolve_left hε.ne', hill_zero] at k2
    linarith
  -- the change of the heights
  obtain ⟨H, hH⟩ : ∃ H : Fin n → ℝ → ℝ, ∀ i s, H i s =
      (if i = i₁ then -(2 * η * windowHill t₁ c₁ s) else 0) +
        (if i = i₂ then 2 * η * windowHill t₂ c₂ s else 0) := ⟨_, fun _ _ => rfl⟩
  have hHsm : ∀ i, ContDiff ℝ ∞ (H i) := by
    intro i
    have s1 : ContDiff ℝ ∞ fun s => if i = i₁ then -(2 * η * windowHill t₁ c₁ s) else 0 := by
      split_ifs
      · exact (contDiff_const.mul (contDiff_windowHill hc₁ hc₁')).neg
      · exact contDiff_const
    have s2 : ContDiff ℝ ∞ fun s => if i = i₂ then 2 * η * windowHill t₂ c₂ s else 0 := by
      split_ifs
      · exact contDiff_const.mul (contDiff_windowHill hc₂ hc₂')
      · exact contDiff_const
    have : H i = fun s => (if i = i₁ then -(2 * η * windowHill t₁ c₁ s) else 0) +
        (if i = i₂ then 2 * η * windowHill t₂ c₂ s else 0) := funext (hH i)
    rw [this]
    exact s1.add s2
  have hHper : ∀ i s, H i (s + 1) = H i s := by
    intro i s
    rw [hH, hH, windowHill_add_one, windowHill_add_one]
  have hH0 : ∀ i s, (i = i₁ → 1 ≤ |coord t₁ c₁ s|) → (i = i₂ → 1 ≤ |coord t₂ c₂ s|) →
      H i s = 0 := by
    intro i s a1 a2
    have z1 : (if i = i₁ then -(2 * η * windowHill t₁ c₁ s) else 0) = 0 := by
      split_ifs with k
      · rw [windowHill_eq_zero (a1 k)]
        ring
      · rfl
    have z2 : (if i = i₂ then 2 * η * windowHill t₂ c₂ s else 0) = 0 := by
      split_ifs with k
      · rw [windowHill_eq_zero (a2 k)]
        ring
      · rfl
    rw [hH, z1, z2, add_zero]
  have hH₁ : ∀ s, |coord t₁ c₁ s| ≤ 3 → H i₁ s = -(2 * η * 1 * hill (coord t₁ c₁ s)) := by
    intro s hs'
    rw [hH, if_pos rfl]
    by_cases k : i₁ = i₂
    · have : 1 ≤ |coord t₂ c₂ s| := by
        by_contra hlt
        exact hdisj k s hs' (by linarith [not_le.1 hlt])
      rw [if_pos k, windowHill_eq_zero this, windowHill]
      ring
    · rw [if_neg k, windowHill]
      ring
  have hH₂ : ∀ s, |coord t₂ c₂ s| ≤ 3 → H i₂ s = -(2 * η * (-1) * hill (coord t₂ c₂ s)) := by
    intro s hs'
    rw [hH, if_pos rfl]
    by_cases k : i₂ = i₁
    · have : 1 ≤ |coord t₁ c₁ s| := by
        by_contra hlt
        exact hdisj k.symm s (by linarith [not_le.1 hlt]) hs'
      rw [if_pos k, windowHill_eq_zero this, windowHill]
      ring
    · rw [if_neg k, windowHill]
      ring
  -- the new family of bands
  obtain ⟨b', hb'⟩ : ∃ b' : Fin n → ℝ × ℝ → E3, ∀ i p, b' i p =
      b i p + H i p.1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := ⟨_, fun _ _ => rfl⟩
  have hb'0 : ∀ i s t, H i s = 0 → b' i (s, t) = b i (s, t) := by
    intro i s t h0
    rw [hb', h0, zero_smul, add_zero]
  have hW₁ : ∀ s t, |coord t₁ c₁ s| ≤ 3 → |t| ≤ 1 →
      b' i₁ (s, t) = stripPt q₀ ε η 0 1 (-1) (coord t₁ c₁ s) (e₁ * t) := by
    intro s t hs' ht
    rw [hb', hB₁ s t hs' ht, hH₁ s hs', stripPt_add]
  have hW₂ : ∀ s t, |coord t₂ c₂ s| ≤ 3 → |t| ≤ 1 →
      b' i₂ (s, t) = stripPt q₀ ε η 1 0 1 (coord t₂ c₂ s) (e₂ * t) := by
    intro s t hs' ht
    rw [hb', hB₂ s t hs' ht, hH₂ s hs', stripPt_add, neg_neg]
  -- the points of the old bands in the box lie in the two windows
  have hT : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ boxChart q₀ ε η '' crossBox →
      (i = i₁ ∧ |coord t₁ c₁ s| ≤ 5 / 2) ∨ (i = i₂ ∧ |coord t₂ c₂ s| ≤ 5 / 2) := by
    intro i s t ht hx
    have hx' : b i (s, t) ∈ bandSet b ∩ boxChart q₀ ε η '' crossBox := ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    rw [hinter] at hx'
    obtain ⟨q, ⟨hq | hq, hqB⟩, hqe⟩ := hx'
    · left
      have hq0 : |q 0| ≤ 5 / 2 := hqB 0
      have hq1 : |4 * q 1| ≤ 1 := by
        rw [abs_mul]
        norm_num
        linarith [hq.1]
      have e1 := h₁ (q 0) (abs_le.1 (by linarith)) (4 * q 1) (abs_le.1 hq1)
      have e2 : overStrip (q 0, 4 * q 1) = q := by
        ext k
        fin_cases k <;> simp [overStrip, hq.2]
      rw [e2, hqe] at e1
      obtain ⟨hi, -, k, hk⟩ := hinj _ _ _ _ _ _
        (by rw [abs_mul, he₁, one_mul]; exact hq1) ht e1
      refine ⟨hi.symm, ?_⟩
      rw [hk, StripSurgery.coord_apply hc₁ t₁ (by rw [abs_mul]; nlinarith [abs_nonneg c₁])]
      exact hq0
    · right
      have hq1 : |q 1| ≤ 5 / 2 := hqB 1
      have hq0 : |4 * q 0| ≤ 1 := by
        rw [abs_mul]
        norm_num
        linarith [hq.1]
      have e1 := h₂ (q 1) (abs_le.1 (by linarith)) (4 * q 0) (abs_le.1 hq0)
      have e2 : underStrip (q 1, 4 * q 0) = q := by
        ext k
        fin_cases k <;> simp [underStrip, hq.2]
      rw [e2, hqe] at e1
      obtain ⟨hi, -, k, hk⟩ := hinj _ _ _ _ _ _
        (by rw [abs_mul, he₂, one_mul]; exact hq0) ht e1
      refine ⟨hi.symm, ?_⟩
      rw [hk, StripSurgery.coord_apply hc₂ t₂ (by rw [abs_mul]; nlinarith [abs_nonneg c₂])]
      exact hq1
  -- the points of the windows lie in the box
  have hI₁ : ∀ s t, |coord t₁ c₁ s| ≤ 5 / 2 → |t| ≤ 1 →
      b i₁ (s, t) ∈ boxChart q₀ ε η '' crossBox ∧
        b' i₁ (s, t) ∈ boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) := by
    intro s t hs' ht
    have ht' : |e₁ * t| ≤ 1 := by rwa [abs_mul, he₁, one_mul]
    rw [hB₁ s t (by linarith) ht, hW₁ s t (by linarith) ht, ← boxChart_overStrip,
      ← boxChart_oppositeUnderStrip]
    exact ⟨mem_image_of_mem _ (overStrip_mem_crossBox hs' ht'),
      mem_image_of_mem _ (oppositeUnderStrip_mem hs' ht')⟩
  have hI₂ : ∀ s t, |coord t₂ c₂ s| ≤ 5 / 2 → |t| ≤ 1 →
      b i₂ (s, t) ∈ boxChart q₀ ε η '' crossBox ∧
        b' i₂ (s, t) ∈ boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) := by
    intro s t hs' ht
    have ht' : |e₂ * t| ≤ 1 := by rwa [abs_mul, he₂, one_mul]
    rw [hB₂ s t (by linarith) ht, hW₂ s t (by linarith) ht, ← boxChart_underStrip,
      ← boxChart_oppositeOverStrip]
    exact ⟨mem_image_of_mem _ (underStrip_mem_crossBox hs' ht'),
      mem_image_of_mem _ (oppositeOverStrip_mem hs' ht')⟩
  -- away from the windows nothing changes
  have hIII : ∀ i s, ¬ (i = i₁ ∧ |coord t₁ c₁ s| ≤ 5 / 2) → ¬ (i = i₂ ∧ |coord t₂ c₂ s| ≤ 5 / 2) →
      H i s = 0 := by
    intro i s n1 n2
    refine hH0 i s (fun k => ?_) (fun k => ?_)
    · have := not_le.1 fun hle => n1 ⟨k, hle⟩
      linarith
    · have := not_le.1 fun hle => n2 ⟨k, hle⟩
      linarith
  have hsub : boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) ⊆
      boxChart q₀ ε η '' crossBox := image_mono inter_subset_right
  have hmemb' : ∀ i s t, |t| ≤ 1 → b' i (s, t) ∈ boxChart q₀ ε η '' crossBox →
      (i = i₁ ∧ |coord t₁ c₁ s| ≤ 5 / 2) ∨ (i = i₂ ∧ |coord t₂ c₂ s| ≤ 5 / 2) := by
    intro i s t ht hx
    by_contra hcon
    rw [not_or] at hcon
    rw [hb'0 i s t (hIII i s hcon.1 hcon.2)] at hx
    exact (not_or.2 hcon) (hT i s t ht hx)
  -- the new bands sweep out `L'`
  have hset_in : bandSet b' ∩ boxChart q₀ ε η '' crossBox =
      boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) := by
    apply Subset.antisymm
    · rintro x ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      rcases hmemb' i s t ht hx with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · exact (hI₁ s t hc ht).2
      · exact (hI₂ s t hc ht).2
    · rintro x hx
      refine ⟨?_, hsub hx⟩
      obtain ⟨q, ⟨hq | hq, hqB⟩, rfl⟩ := hx
      · have hq0 : |q 0| ≤ 5 / 2 := hqB 0
        have hq1 : |4 * q 1| ≤ 1 := by
          rw [abs_mul]
          norm_num
          linarith [hq.1]
        have hco : coord t₁ c₁ (t₁ + c₁ * q 0) = q 0 := by
          have := StripSurgery.coord_apply hc₁ t₁ (t := q 0)
            (by rw [abs_mul]; nlinarith [abs_nonneg c₁]) 0
          simpa using this
        have e2 : oppositeUnderStrip (q 0, 4 * q 1) = q := by
          ext k
          fin_cases k <;> simp [oppositeUnderStrip, hq.2]
        refine ⟨i₁, t₁ + c₁ * q 0, e₁ * (4 * q 1), by rwa [abs_mul, he₁, one_mul], ?_⟩
        rw [hW₁ _ _ (by rw [hco]; linarith) (by rwa [abs_mul, he₁, one_mul]), hco, ← mul_assoc,
          hee₁, one_mul, ← boxChart_oppositeUnderStrip, e2]
      · have hq1 : |q 1| ≤ 5 / 2 := hqB 1
        have hq0 : |4 * q 0| ≤ 1 := by
          rw [abs_mul]
          norm_num
          linarith [hq.1]
        have hco : coord t₂ c₂ (t₂ + c₂ * q 1) = q 1 := by
          have := StripSurgery.coord_apply hc₂ t₂ (t := q 1)
            (by rw [abs_mul]; nlinarith [abs_nonneg c₂]) 0
          simpa using this
        have e2 : oppositeOverStrip (q 1, 4 * q 0) = q := by
          ext k
          fin_cases k <;> simp [oppositeOverStrip, hq.2]
        refine ⟨i₂, t₂ + c₂ * q 1, e₂ * (4 * q 0), by rwa [abs_mul, he₂, one_mul], ?_⟩
        rw [hW₂ _ _ (by rw [hco]; linarith) (by rwa [abs_mul, he₂, one_mul]), hco, ← mul_assoc,
          hee₂, one_mul, ← boxChart_oppositeOverStrip, e2]
  have hset_out : bandSet b' \ boxChart q₀ ε η '' crossBox =
      bandSet b \ boxChart q₀ ε η '' crossBox := by
    apply Subset.antisymm
    · rintro x ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      have h0 : H i s = 0 := hIII i s (fun k => hx (hsub (k.1 ▸ (hI₁ s t k.2 ht).2)))
        (fun k => hx (hsub (k.1 ▸ (hI₂ s t k.2 ht).2)))
      rw [hb'0 i s t h0] at hx ⊢
      exact ⟨⟨i, s, t, ht, rfl⟩, hx⟩
    · rintro x ⟨⟨i, s, t, ht, rfl⟩, hx⟩
      have h0 : H i s = 0 := hIII i s (fun k => hx (k.1 ▸ (hI₁ s t k.2 ht).1))
        (fun k => hx (k.1 ▸ (hI₂ s t k.2 ht).1))
      rw [← hb'0 i s t h0] at hx ⊢
      exact ⟨⟨i, s, t, ht, rfl⟩, hx⟩
  have hset : bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
      boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) := by
    rw [← hset_out, ← hset_in, sdiff_union_inter]
  -- the two bands of the changed crossing are pieces of the new bands
  have hstrip₂ : IsCrossStrip b' (boxChart q₀ ε η) oppositeOverStrip := by
    refine ⟨i₂, t₂, c₂, e₂, hc₂, he₂, fun t ht s hs' => ?_⟩
    have hco : coord t₂ c₂ (t₂ + c₂ * t) = t := by
      have := StripSurgery.coord_apply hc₂ t₂ (t := t)
        (by rw [abs_mul]; nlinarith [abs_nonneg c₂, abs_le.2 ht, abs_nonneg t]) 0
      simpa using this
    have hs'' : |e₂ * s| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs'
    rw [hW₂ _ _ (by rw [hco]; exact abs_le.2 ht) hs'', hco, ← mul_assoc, hee₂, one_mul,
      boxChart_oppositeOverStrip]
  have hstrip₁ : IsCrossStrip b' (boxChart q₀ ε η) oppositeUnderStrip := by
    refine ⟨i₁, t₁, c₁, e₁, hc₁, he₁, fun t ht s hs' => ?_⟩
    have hco : coord t₁ c₁ (t₁ + c₁ * t) = t := by
      have := StripSurgery.coord_apply hc₁ t₁ (t := t)
        (by rw [abs_mul]; nlinarith [abs_nonneg c₁, abs_le.2 ht, abs_nonneg t]) 0
      simpa using this
    have hs'' : |e₁ * s| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs'
    rw [hW₁ _ _ (by rw [hco]; exact abs_le.2 ht) hs'', hco, ← mul_assoc, hee₁, one_mul,
      boxChart_oppositeUnderStrip]
  -- smoothness
  have hbsm : ∀ i, ContDiff ℝ ∞ (b i) := fun i => contMDiff_iff_contDiff.1 (hsm i)
  have hb'sm : ∀ i, ContDiff ℝ ∞ (b' i) := by
    intro i
    have : b' i = fun p => b i p + H i p.1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
      funext (hb' i)
    rw [this]
    exact (hbsm i).add (((hHsm i).comp contDiff_fst).smul contDiff_const)
  -- away from the windows the new bands are the old ones, locally
  have hev : ∀ i s t, ¬ (i = i₁ ∧ |coord t₁ c₁ s| ≤ 5 / 2) → ¬ (i = i₂ ∧ |coord t₂ c₂ s| ≤ 5 / 2) →
      ∀ᶠ p in 𝓝 ((s, t) : ℝ × ℝ), b' i p = b i p := by
    intro i s t n1 n2
    have ev1 : ∀ᶠ s' in 𝓝 s, i = i₁ → 1 ≤ |coord t₁ c₁ s'| := by
      by_cases k : i = i₁
      · have hlt : 1 < |coord t₁ c₁ s| := by
          have := not_le.1 fun hle => n1 ⟨k, hle⟩
          linarith
        filter_upwards [(StripSurgery.continuous_abs_coord t₁).continuousAt.eventually
          (lt_mem_nhds hlt)] with s' hs' _
        exact hs'.le
      · exact Filter.Eventually.of_forall fun s' k' => absurd k' k
    have ev2 : ∀ᶠ s' in 𝓝 s, i = i₂ → 1 ≤ |coord t₂ c₂ s'| := by
      by_cases k : i = i₂
      · have hlt : 1 < |coord t₂ c₂ s| := by
          have := not_le.1 fun hle => n2 ⟨k, hle⟩
          linarith
        filter_upwards [(StripSurgery.continuous_abs_coord t₂).continuousAt.eventually
          (lt_mem_nhds hlt)] with s' hs' _
        exact hs'.le
      · exact Filter.Eventually.of_forall fun s' k' => absurd k' k
    have ev : ∀ᶠ s' in 𝓝 s, H i s' = 0 := by
      filter_upwards [ev1, ev2] with s' a1 a2
      exact hH0 i s' a1 a2
    have hfst : ContinuousAt (fun p : ℝ × ℝ => p.1) (s, t) := continuous_fst.continuousAt
    filter_upwards [hfst.eventually ev] with p hp
    rw [hb', hp, zero_smul, add_zero]
  -- the new family is a family of bands
  have hband : IsBandFamily 𝓘(ℝ, E3) b' := by
    refine ⟨fun i => (hb'sm i).contMDiff, ?_, ?_, ?_,
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
    · intro i s t
      rw [hb', hb', hper, hHper]
    · intro i s t ht
      rw [mfderiv_eq_fderiv]
      by_cases k1 : i = i₁ ∧ |coord t₁ c₁ s| ≤ 5 / 2
      · rw [k1.1]
        exact injective_fderiv_of_window hc₁ hc₁' hε.ne' he₁0 (by decide) (by decide) hW₁
          (by linarith [k1.2]) ht ((hb'sm i₁).differentiable (by simp) _)
      · by_cases k2 : i = i₂ ∧ |coord t₂ c₂ s| ≤ 5 / 2
        · rw [k2.1]
          exact injective_fderiv_of_window hc₂ hc₂' hε.ne' he₂0 (by decide) (by decide) hW₂
            (by linarith [k2.2]) ht ((hb'sm i₂).differentiable (by simp) _)
        · rw [Filter.EventuallyEq.fderiv_eq (hev i s t k1 k2), ← mfderiv_eq_fderiv]
          exact himm i s t ht
    · intro i j s t s' t' ht ht' heq
      by_cases hx : b' i (s, t) ∈ boxChart q₀ ε η '' crossBox
      · have hx' : b' j (s', t') ∈ boxChart q₀ ε η '' crossBox := heq ▸ hx
        rcases hmemb' i s t ht hx with ⟨hi, hc⟩ | ⟨hi, hc⟩ <;>
          rcases hmemb' j s' t' ht' hx' with ⟨hj, hc'⟩ | ⟨hj, hc'⟩
        · rw [hi, hj, hW₁ s t (by linarith) ht, hW₁ s' t' (by linarith) ht'] at heq
          obtain ⟨k0, k1⟩ := stripPt_inj hε.ne' (by decide) (by decide) (by decide) heq
          exact ⟨hi.trans hj.symm, mul_left_cancel₀ he₁0 k1,
            StripSurgery.exists_int_of_coord_eq hc₁ k0⟩
        · rw [hi, hj, hW₁ s t (by linarith) ht, hW₂ s' t' (by linarith) ht'] at heq
          exact absurd heq (stripPt_ne_stripPt hε hη (by rwa [abs_mul, he₂, one_mul]))
        · rw [hi, hj, hW₂ s t (by linarith) ht, hW₁ s' t' (by linarith) ht'] at heq
          exact absurd heq.symm (stripPt_ne_stripPt hε hη (by rwa [abs_mul, he₂, one_mul]))
        · rw [hi, hj, hW₂ s t (by linarith) ht, hW₂ s' t' (by linarith) ht'] at heq
          obtain ⟨k0, k1⟩ := stripPt_inj hε.ne' (by decide) (by decide) (by decide) heq
          exact ⟨hi.trans hj.symm, mul_left_cancel₀ he₂0 k1,
            StripSurgery.exists_int_of_coord_eq hc₂ k0⟩
      · have hx' : b' j (s', t') ∉ boxChart q₀ ε η '' crossBox := heq ▸ hx
        have h0 : H i s = 0 := hIII i s (fun k => hx (hsub (k.1 ▸ (hI₁ s t k.2 ht).2)))
          (fun k => hx (hsub (k.1 ▸ (hI₂ s t k.2 ht).2)))
        have h0' : H j s' = 0 := hIII j s' (fun k => hx' (hsub (k.1 ▸ (hI₁ s' t' k.2 ht').2)))
          (fun k => hx' (hsub (k.1 ▸ (hI₂ s' t' k.2 ht').2)))
        rw [hb'0 i s t h0, hb'0 j s' t' h0'] at heq
        exact hinj i j s t s' t' ht ht' heq
  refine ⟨b', hband, hset, hstrip₂, hstrip₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro i s
    rw [hb']
    ext k
    fin_cases k <;> simp [vertProj]
  · intro i s hx
    exact hb'0 i s 0 (hIII i s (fun k => hx (k.1 ▸ (hI₁ s 0 k.2 (by norm_num)).1))
      (fun k => hx (k.1 ▸ (hI₂ s 0 k.2 (by norm_num)).1)))
  · intro i s hx
    rcases hT i s 0 (by norm_num) hx with ⟨hi, hc⟩ | ⟨hi, hc⟩
    · rw [hi, hB₁ s 0 (by linarith) (by norm_num), hW₁ s 0 (by linarith) (by norm_num)]
      simp only [stripPt_apply]
      simp
    · rw [hi, hB₂ s 0 (by linarith) (by norm_num), hW₂ s 0 (by linarith) (by norm_num)]
      simp only [stripPt_apply]
      simp
  · intro i s
    by_cases k1 : i = i₁ ∧ |coord t₁ c₁ s| ≤ 5 / 2
    · right
      rw [k1.1]
      exact ⟨horizontal_of_window hc₁ hc₁' (by decide) (by decide) hB₁
          ((hbsm i₁).differentiable (by simp)) (by linarith [k1.2]),
        horizontal_of_window hc₁ hc₁' (by decide) (by decide) hW₁
          ((hb'sm i₁).differentiable (by simp)) (by linarith [k1.2])⟩
    · by_cases k2 : i = i₂ ∧ |coord t₂ c₂ s| ≤ 5 / 2
      · right
        rw [k2.1]
        exact ⟨horizontal_of_window hc₂ hc₂' (by decide) (by decide) hB₂
            ((hbsm i₂).differentiable (by simp)) (by linarith [k2.2]),
          horizontal_of_window hc₂ hc₂' (by decide) (by decide) hW₂
            ((hb'sm i₂).differentiable (by simp)) (by linarith [k2.2])⟩
      · left
        exact hev i s 0 k1 k2
  · intro i s t ht hx
    exact hb'0 i s t (hIII i s (fun k => hx (k.1 ▸ (hI₁ s t k.2 ht).1))
      (fun k => hx (k.1 ▸ (hI₂ s t k.2 ht).1)))

/-- (P1b) **The bands of the changed crossing**, local form.  Let the family of bands `b` be in
standard position at a crossing.  Then there is a family of bands `b'`, with as many bands, which
sweeps out the bands of `b` outside the box of the crossing and the crossing with the other
strand on top inside, the two bands of that crossing being lengthwise pieces of bands of `b'`.
The cores of `b'` have the same vertical projection as the cores of `b`, are equal to them
outside the box, and have the opposite height over the centre of the chart inside the box.
Moreover, near every point of a core either the two families are equal, or both are swept by
horizontal segments orthogonal to the core. -/
theorem exists_bands_of_crossingChange_local {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (b' : Fin n → ℝ × ℝ → E3) (_ : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeOverStrip ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeUnderStrip ∧
      (∀ i s, vertProj (b' i (s, 0)) = vertProj (b i (s, 0))) ∧
      (∀ i s, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox → b' i (s, 0) = b i (s, 0)) ∧
      (∀ i s, b i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
        b' i (s, 0) 2 - q₀ 2 = -(b i (s, 0) 2 - q₀ 2)) ∧
      ∀ i s, (∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), b' i p = b i p) ∨
        ((∀ᶠ s' in 𝓝 s, fderiv ℝ (b i) (s', 0) (0, 1) 2 = 0 ∧
            inner ℝ (fderiv ℝ (b i) (s', 0) (0, 1)) (fderiv ℝ (b i) (s', 0) (1, 0)) = 0) ∧
          ∀ᶠ s' in 𝓝 s, fderiv ℝ (b' i) (s', 0) (0, 1) 2 = 0 ∧
            inner ℝ (fderiv ℝ (b' i) (s', 0) (0, 1)) (fderiv ℝ (b' i) (s', 0) (1, 0)) = 0) := by
  obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    exists_bands_of_crossingChange_local_of_windows hs
  exact ⟨b', hb', h1, h2, h3, h4, h5, h6, h7⟩

/-- (P1b) **The bands of the changed crossing**, with the points outside the box.  Let the family
of bands `b` be in standard position at a crossing.  Then there is a family of bands `b'`, with as
many bands, which sweeps out the bands of `b` outside the box of the crossing and the crossing
with the other strand on top inside, the two bands of that crossing being lengthwise pieces of
bands of `b'`.  The cores of `b'` have the same vertical projection as the cores of `b`, are
equal to them outside the box, and have the opposite height over the centre of the chart inside
the box; the total twist of `b'` against the blackboard framing is that of `b`; and the two
families take the same value at every parameter at which the band of `b` lies outside the box. -/
theorem exists_bands_of_crossingChange_of_windows {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (b' : Fin n → ℝ × ℝ → E3) (_ : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeOverStrip ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeUnderStrip ∧
      (∀ i s, vertProj (b' i (s, 0)) = vertProj (b i (s, 0))) ∧
      (∀ i s, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox → b' i (s, 0) = b i (s, 0)) ∧
      (∀ i s, b i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
        b' i (s, 0) 2 - q₀ 2 = -(b i (s, 0) 2 - q₀ 2)) ∧
      bbTwist b' = bbTwist b ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ boxChart q₀ ε η '' crossBox → b' i (s, t) = b i (s, t) := by
  obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_bands_of_crossingChange_local_of_windows hs
  refine ⟨b', hb', h1, h2, h3, h4, h5, h6, ?_, h8⟩
  have hd : ∀ i s, twistDensity (b' i) s = twistDensity (b i) s := by
    intro i s
    rcases h7 i s with h | ⟨h, h'⟩
    · have := twistDensity_comp (β := b i) (β' := b' i) (g := id) (e := 1) (s := s)
        (contMDiff_iff_contDiff.1 (hb.1 i)) (by simp) contDiffAt_id (by simp) (by simpa using h)
      simpa using this
    · rw [twistDensity_eq_zero_of_horizontal h, twistDensity_eq_zero_of_horizontal h']
  simp only [bbTwist, hd]

/-- (P1b) **The bands of the changed crossing.**  Let the family of bands `b` be in standard
position at a crossing.  Then there is a family of bands `b'`, with as many bands, which sweeps
out the bands of `b` outside the box of the crossing and the crossing with the other strand on
top inside, the two bands of that crossing being lengthwise pieces of bands of `b'`.  The cores
of `b'` have the same vertical projection as the cores of `b`, are equal to them outside the
box, and have the opposite height over the centre of the chart inside the box; and the total
twist of `b'` against the blackboard framing is that of `b`. -/
theorem exists_bands_of_crossingChange {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    {hb : IsBandFamily 𝓘(ℝ, E3) b} {D : PlaneDiagram n} {q₀ : E3} {ε η : ℝ}
    (hs : IsStandardCrossing b hb D q₀ ε η) :
    ∃ (b' : Fin n → ℝ × ℝ → E3) (_ : IsBandFamily 𝓘(ℝ, E3) b'),
      bandSet b' = (bandSet b \ boxChart q₀ ε η '' crossBox) ∪
        boxChart q₀ ε η '' (oppositeCrossingTangle ∩ crossBox) ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeOverStrip ∧
      IsCrossStrip b' (boxChart q₀ ε η) oppositeUnderStrip ∧
      (∀ i s, vertProj (b' i (s, 0)) = vertProj (b i (s, 0))) ∧
      (∀ i s, b i (s, 0) ∉ boxChart q₀ ε η '' crossBox → b' i (s, 0) = b i (s, 0)) ∧
      (∀ i s, b i (s, 0) ∈ boxChart q₀ ε η '' crossBox →
        b' i (s, 0) 2 - q₀ 2 = -(b i (s, 0) 2 - q₀ 2)) ∧
      bbTwist b' = bbTwist b := by
  obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_bands_of_crossingChange_of_windows hs
  exact ⟨b', hb', h1, h2, h3, h4, h5, h6, h7⟩

end KauffmanSphere

end Skein
