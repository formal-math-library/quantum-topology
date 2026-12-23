/-
The scalar profiles that push a cobordism with corners off a collar of its source.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Profiles for pushing off the source

A cobordism with corners, with its outgoing side collapsed, is mapped onto the part of itself
above a surface that runs parallel to the source at height `δ` and rises to the end of the side
over the target.  In the coordinates `t` (distance from the side) and `u` (height) the map is
`u ↦ bendProfile a δ t u`, which is `pushProfile δ u` for `a ≤ t` and constantly `1` for
`t = 0`; the surface is `u = bendDepth a δ t`.

## Main definitions

* `pushProfile δ`: an increasing map of the line with `0 ↦ δ`, the identity from `3 δ` on.
* `bendDepth a δ`, `bendProfile a δ`: the surface and the map near the side.

## Main results

* `pushProfile_strictMono`, `bendProfile_strictMono`: they increase.
* `exists_bendProfile_eq`: the map fills the interval above the surface.
-/

open scoped ContDiff
open Real Set

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The increasing map of heights that moves `0` to `δ` and is the identity from `3 δ` on. -/
def pushProfile (δ u : ℝ) : ℝ :=
  (1 - smoothTransition ((u - 2 * δ) / δ)) * (δ + u / 2) + smoothTransition ((u - 2 * δ) / δ) * u

/-- The height of the pushed source at distance `t` from the side. -/
def bendDepth (a δ t : ℝ) : ℝ :=
  1 - smoothTransition (t / a) * (1 - δ)

/-- The map of heights at distance `t` from the side. -/
def bendProfile (a δ t u : ℝ) : ℝ :=
  (1 - smoothTransition (t / a)) + smoothTransition (t / a) * pushProfile δ u

variable {a δ t u : ℝ}

theorem contDiff_pushProfile (δ : ℝ) : ContDiff ℝ ∞ (pushProfile δ) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => smoothTransition ((u - 2 * δ) / δ) :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub h).mul (contDiff_const.add (contDiff_id.div_const _))).add
    (h.mul contDiff_id)

theorem contDiff_bendDepth (a δ : ℝ) : ContDiff ℝ ∞ (bendDepth a δ) :=
  contDiff_const.sub ((smoothTransition.contDiff.comp (contDiff_id.div_const _)).mul
    contDiff_const)

theorem contDiff_bendProfile (a δ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bendProfile a δ p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition (p.1 / a) :=
    smoothTransition.contDiff.comp (contDiff_fst.div_const _)
  exact (contDiff_const.sub h).add (h.mul ((contDiff_pushProfile δ).comp contDiff_snd))

/-- From `3 δ` on the push does nothing. -/
theorem pushProfile_of_le (hδ : 0 < δ) (hu : 3 * δ ≤ u) : pushProfile δ u = u := by
  rw [pushProfile, smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)]
  ring

/-- The push moves `0` to `δ`. -/
theorem pushProfile_zero (hδ : 0 < δ) : pushProfile δ 0 = δ := by
  rw [pushProfile, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  ring

/-- The push has positive derivative. -/
theorem deriv_pushProfile_pos (hδ : 0 < δ) (u : ℝ) : 0 < deriv (pushProfile δ) u := by
  set τ : ℝ → ℝ := fun u => smoothTransition ((u - 2 * δ) / δ) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hd : HasDerivAt τ (deriv τ u) u :=
    (hτs.differentiable (by simp) u).hasDerivAt
  have hmono : Monotone τ := fun x y hxy => by
    refine smoothTransition.monotone ?_
    gcongr
  have hnn : 0 ≤ deriv τ u := hmono.deriv_nonneg
  have h : HasDerivAt (pushProfile δ)
      ((0 - deriv τ u) * (δ + u / 2) + (1 - τ u) * (0 + 1 / 2) +
        (deriv τ u * u + τ u * 1)) u :=
    (((hasDerivAt_const u (1 : ℝ)).sub hd).mul
      ((hasDerivAt_const u δ).add ((hasDerivAt_id u).div_const 2))).add
        (hd.mul (hasDerivAt_id u))
  rw [h.deriv]
  have h0 : 0 ≤ τ u := smoothTransition.nonneg _
  have h1 : τ u ≤ 1 := smoothTransition.le_one _
  have key : 0 ≤ deriv τ u * (u / 2 - δ) := by
    rcases le_or_gt (2 * δ) u with hu | hu
    · exact mul_nonneg hnn (by linarith)
    · have hz : τ =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hu] with v hv
        exact smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith [show v < 2 * δ from hv]) hδ.le)
      rw [hz.deriv_eq, deriv_const, zero_mul]
  nlinarith

/-- The push increases. -/
theorem pushProfile_strictMono (hδ : 0 < δ) : StrictMono (pushProfile δ) :=
  strictMono_of_deriv_pos (deriv_pushProfile_pos hδ)

theorem bendDepth_of_nonpos (ha : 0 < a) (ht : t ≤ 0) : bendDepth a δ t = 1 := by
  rw [bendDepth, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha.le)]
  ring

theorem bendDepth_of_le (ha : 0 < a) (ht : a ≤ t) : bendDepth a δ t = δ := by
  rw [bendDepth, smoothTransition.one_of_one_le ((one_le_div₀ ha).2 ht)]
  ring

theorem bendProfile_of_nonpos (ha : 0 < a) (ht : t ≤ 0) : bendProfile a δ t u = 1 := by
  rw [bendProfile, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht ha.le)]
  ring

theorem bendProfile_of_le (ha : 0 < a) (ht : a ≤ t) :
    bendProfile a δ t u = pushProfile δ u := by
  rw [bendProfile, smoothTransition.one_of_one_le ((one_le_div₀ ha).2 ht)]
  ring

/-- The bend starts on the pushed source. -/
theorem bendProfile_zero_right (hδ : 0 < δ) : bendProfile a δ t 0 = bendDepth a δ t := by
  rw [bendProfile, bendDepth, pushProfile_zero hδ]
  ring

/-- The bend ends at the target. -/
theorem bendProfile_one (hδ : 0 < δ) (hδ' : 3 * δ ≤ 1) : bendProfile a δ t 1 = 1 := by
  rw [bendProfile, pushProfile_of_le hδ hδ']
  ring

theorem bendDepth_le_one (hδ : δ ≤ 1) : bendDepth a δ t ≤ 1 := by
  unfold bendDepth
  nlinarith [smoothTransition.nonneg (t / a)]

theorem le_bendDepth (hδ : δ ≤ 1) : δ ≤ bendDepth a δ t := by
  unfold bendDepth
  nlinarith [smoothTransition.le_one (t / a)]

/-- Off the side the bend increases. -/
theorem bendProfile_strictMono (ha : 0 < a) (hδ : 0 < δ) (ht : 0 < t) :
    StrictMono (bendProfile a δ t) := fun u v huv => by
  have h := mul_lt_mul_of_pos_left (pushProfile_strictMono hδ huv)
    (smoothTransition.pos_of_pos (div_pos ht ha))
  unfold bendProfile
  linarith

theorem bendProfile_monotone (hδ : 0 < δ) : Monotone (bendProfile a δ t) := fun u v huv => by
  have h := mul_le_mul_of_nonneg_left ((pushProfile_strictMono hδ).monotone huv)
    (smoothTransition.nonneg (t / a))
  unfold bendProfile
  linarith

/-- The bend maps the segment into the part above the pushed source. -/
theorem bendProfile_mem (hδ : 0 < δ) (hδ' : 3 * δ ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    bendProfile a δ t u ∈ Icc (bendDepth a δ t) 1 :=
  ⟨bendProfile_zero_right (a := a) (t := t) hδ ▸ bendProfile_monotone hδ hu.1,
    bendProfile_one (a := a) (t := t) hδ hδ' ▸ bendProfile_monotone hδ hu.2⟩

/-- The bend fills the part above the pushed source. -/
theorem exists_bendProfile_eq (hδ : 0 < δ) (hδ' : 3 * δ ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (bendDepth a δ t) 1) : ∃ u ∈ Icc (0 : ℝ) 1, bendProfile a δ t u = x :=
  intermediate_value_Icc zero_le_one
    ((contDiff_bendProfile a δ).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    (by simpa [Function.comp_def, bendProfile_zero_right hδ, bendProfile_one hδ hδ'] using hx)

/-- The push fills the part above its value at `0`. -/
theorem exists_pushProfile_eq (hδ : 0 < δ) {b x : ℝ} (hb : 3 * δ ≤ b) (hx : x ∈ Icc δ b) :
    ∃ u ∈ Icc (0 : ℝ) b, pushProfile δ u = x :=
  intermediate_value_Icc (by linarith) (contDiff_pushProfile δ).continuous.continuousOn
    (by rwa [pushProfile_zero hδ, pushProfile_of_le hδ hb])

end ShortProofs.TuraevViroExtended
