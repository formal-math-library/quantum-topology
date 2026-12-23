/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.BallOff
import Canon.Lemmas.Skein.Wall.OrientedImplant
import Canon.Lemmas.Skein.Fibred.CompactLinear
import Canon.Lemmas.Skein.BigonSlabChart

/-!
# A free column over an affine cube of the thickened strip

An affine cube of the thickened strip `[0, 1] × ℝ × ℝ` has the square `|x - x₀|, |y - y₀| ≤ 3 ρ`
of the strip in its shadow and the heights `|h - h₀| ≤ 3 ρ`.  Let `K` be a compact set which
does not meet the part of the planes `|h - h₀| = 3 ρ` over this square and which leaves points of
the strip arbitrarily close to `(x₀, y₀)` free.  Here an interior diffeotopy is built which
preserves the orientation, is the identity at the heights of the cube, and after which the
column over the square is free of `K` above and below the cube: above and below, a thin free
column is expanded to the column over the square, first in the direction across the strip and
then in the direction of the walls.

## Main definitions and results

* `Skein.Bigon.lineShear`: the family of shears `z ↦ z + (u Λ z (g (ℓ z) - ℓ z)) • e` of a vector
  space along the direction `e`, for a function `g` of the line with positive derivative.
* `Skein.Bigon.exists_expandLine`: the inverse of a squeeze of the line, at any scale.
* `Skein.Bigon.exists_diffeotopy_clear`: the free column.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Bigon

open BallStandard GaussLinking Fibred

open Knot (coords3 coords3_apply)

/-! ### Shears along a direction -/

section LineShear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The family of shears of the vector space `F` along the direction `e`: at the time `v` the
point `z` is moved by `smoothTransition v * Λ z * (g (ℓ z) - ℓ z)` in the direction `e`.  When
`ℓ e = 1` and `Λ` is constant along `e`, the coordinate `ℓ` is replaced by a mean of itself and
of `g` of it, with the weight `smoothTransition v * Λ z` on `g`. -/
def lineShear (ℓ : F →L[ℝ] ℝ) (e : F) (g : ℝ → ℝ) (Λ : F → ℝ) (p : ℝ × F) : F :=
  p.2 + (Real.smoothTransition p.1 * Λ p.2 * (g (ℓ p.2) - ℓ p.2)) • e

variable {ℓ : F →L[ℝ] ℝ} {e : F} {g : ℝ → ℝ} {Λ : F → ℝ}

/-- The family of shears is smooth in the time and the point. -/
theorem contDiff_lineShear (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ) :
    ContDiff ℝ ∞ (lineShear ℓ e g Λ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × F => ℓ p.2 := ℓ.contDiff.comp contDiff_snd
  exact contDiff_snd.add ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (hΛ.comp contDiff_snd)).mul ((hg.comp h1).sub h1)).smul contDiff_const)

/-- The family of shears starts at the identity. -/
@[simp]
theorem lineShear_zero (z : F) : lineShear ℓ e g Λ (0, z) = z := by
  simp [lineShear]

/-- The coordinate `ℓ` of the sheared point. -/
theorem apply_lineShear (he : ℓ e = 1) (v : ℝ) (z : F) :
    ℓ (lineShear ℓ e g Λ (v, z)) =
      ℓ z + Real.smoothTransition v * Λ z * (g (ℓ z) - ℓ z) := by
  simp [lineShear, he]

/-- A function which is constant along `e` is not changed. -/
theorem comp_lineShear {α : Type*} {f : F → α} (hf : ∀ z (a : ℝ), f (z + a • e) = f z) (v : ℝ)
    (z : F) : f (lineShear ℓ e g Λ (v, z)) = f z :=
  hf z _

/-- A mean of the identity and of a strictly increasing function is injective. -/
theorem eq_of_mean_eq (hg : StrictMono g) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {s t : ℝ}
    (hst : s + l * (g s - s) = t + l * (g t - t)) : s = t := by
  have key : ∀ {s t : ℝ}, s < t → s + l * (g s - s) ≠ t + l * (g t - t) := by
    intro s t h hst
    have hG' := hg h
    have h1 : 0 ≤ (1 - l) * (t - s) := mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h.le)
    have h2 : 0 ≤ l * (g t - g s) := mul_nonneg hl0 (sub_nonneg.2 hG'.le)
    have h3 : (1 - l) * (t - s) = 0 := by linarith
    have h4 : l * (g t - g s) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h5 | h5
    · rcases mul_eq_zero.1 h4 with h6 | h6
      · linarith
      · linarith
    · linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h hst
  · exact key h hst.symm

/-- The shears are injective. -/
theorem injective_lineShear (he : ℓ e = 1) (hg : StrictMono g) (hΛ0 : ∀ z, 0 ≤ Λ z)
    (hΛ1 : ∀ z, Λ z ≤ 1) (hΛe : ∀ z (a : ℝ), Λ (z + a • e) = Λ z) (v : ℝ) :
    Injective fun z => lineShear ℓ e g Λ (v, z) := by
  intro z z' hzz'
  have hzz : lineShear ℓ e g Λ (v, z) = lineShear ℓ e g Λ (v, z') := hzz'
  have hΛeq : Λ z = Λ z' := by
    rw [← comp_lineShear (ℓ := ℓ) (g := g) (Λ := Λ) hΛe v z, hzz, comp_lineShear hΛe]
  have hk := congrArg ℓ hzz
  rw [apply_lineShear he, apply_lineShear he, ← hΛeq] at hk
  have hkk : ℓ z = ℓ z' :=
    eq_of_mean_eq hg (mul_nonneg (Real.smoothTransition.nonneg v) (hΛ0 z))
      (mul_le_one₀ (Real.smoothTransition.le_one v) (hΛ0 z) (hΛ1 z)) hk
  have h1 : z + (Real.smoothTransition v * Λ z * (g (ℓ z) - ℓ z)) • e =
      z' + (Real.smoothTransition v * Λ z' * (g (ℓ z') - ℓ z')) • e := hzz
  rw [← hΛeq, ← hkk] at h1
  exact add_right_cancel h1

/-- The differentials of the shears are injective: they are rank one perturbations of the
identity. -/
theorem injective_fderiv_lineShear (he : ℓ e = 1) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ t, 0 < deriv g t) (hΛ : ContDiff ℝ ∞ Λ) (hΛ0 : ∀ z, 0 ≤ Λ z)
    (hΛ1 : ∀ z, Λ z ≤ 1) (hΛe : ∀ z (a : ℝ), Λ (z + a • e) = Λ z) (v : ℝ) (z : F) :
    Injective (fderiv ℝ (fun z => lineShear ℓ e g Λ (v, z)) z) := by
  set c : F → ℝ := fun y => Real.smoothTransition v * Λ y * (g (ℓ y) - ℓ y) with hc
  have hcs : ContDiff ℝ ∞ c :=
    (contDiff_const.mul hΛ).mul ((hg.comp ℓ.contDiff).sub ℓ.contDiff)
  have hcd : HasFDerivAt c (fderiv ℝ c z) z := (hcs.differentiable (by simp) z).hasFDerivAt
  have hFd : HasFDerivAt (fun y : F => lineShear ℓ e g Λ (v, y))
      (ContinuousLinearMap.id ℝ F + (fderiv ℝ c z).smulRight e) z :=
    (hasFDerivAt_id z).add (hcd.smul_const _)
  have hlam0 : 0 ≤ Real.smoothTransition v * Λ z :=
    mul_nonneg (Real.smoothTransition.nonneg v) (hΛ0 z)
  have hlam1 : Real.smoothTransition v * Λ z ≤ 1 :=
    mul_le_one₀ (Real.smoothTransition.le_one v) (hΛ0 z) (hΛ1 z)
  -- the derivative of `c` in the direction `e`
  have hdir : fderiv ℝ c z e = Real.smoothTransition v * Λ z * (deriv g (ℓ z) - 1) := by
    have hℓ : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
    have hcd' : HasFDerivAt c (fderiv ℝ c z) (z + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact hcd
    have hcomp : HasDerivAt (fun s : ℝ => c (z + s • e)) (fderiv ℝ c z e) 0 := by
      have h := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hcd' hℓ
      exact h
    have hfun : (fun s : ℝ => c (z + s • e)) =
        fun s : ℝ => Real.smoothTransition v * Λ z * (g (ℓ z + s) - (ℓ z + s)) := by
      funext s
      simp only [hc]
      rw [hΛe, map_add, map_smul, he, smul_eq_mul, mul_one]
    have hGd' : HasDerivAt (fun s : ℝ => g (ℓ z + s)) (deriv g (ℓ z)) 0 := by
      have h1 : HasDerivAt g (deriv g (ℓ z)) (ℓ z + 0) := by
        rw [add_zero]
        exact (hg.differentiable (by simp) _).hasDerivAt
      exact h1.comp_const_add (ℓ z) 0
    have hid' : HasDerivAt (fun s : ℝ => ℓ z + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (ℓ z)
    rw [hfun] at hcomp
    exact hcomp.unique ((hGd'.sub hid').const_mul _)
  have hpos : 0 < 1 + fderiv ℝ c z e := by
    rw [hdir]
    have h1 : Real.smoothTransition v * Λ z * (deriv g (ℓ z) - 1) =
        Real.smoothTransition v * Λ z * deriv g (ℓ z) - Real.smoothTransition v * Λ z := by ring
    have h2 : 0 ≤ Real.smoothTransition v * Λ z * deriv g (ℓ z) :=
      mul_nonneg hlam0 (hgd (ℓ z)).le
    rcases hlam1.eq_or_lt with h | h
    · rw [h, one_mul]
      linarith [hgd (ℓ z)]
    · linarith
  have hker : ∀ u : F, u + fderiv ℝ c z u • e = 0 → u = 0 := by
    intro u hu
    have h1 := congrArg (fderiv ℝ c z) hu
    rw [map_add, map_smul, smul_eq_mul, map_zero] at h1
    have h2 : fderiv ℝ c z u * (1 + fderiv ℝ c z e) = 0 := by linarith
    have h3 : fderiv ℝ c z u = 0 := (mul_eq_zero.1 h2).resolve_right hpos.ne'
    rw [h3, zero_smul, add_zero] at hu
    exact hu
  rw [hFd.fderiv]
  intro w w' hww'
  have h1 := sub_eq_zero.2 hww'
  rw [← map_sub] at h1
  exact sub_eq_zero.1 (hker _ h1)

end LineShear

/-! ### Shears of the coordinates of `ℝ³` -/

section CoordShear

variable {g : ℝ → ℝ} {Λ : E3 → ℝ}

/-- The coordinates of a point sheared along the coordinate `k`. -/
theorem lineShear_single_apply (k j : Fin 3) (v : ℝ) (z : E3) :
    lineShear (EuclideanSpace.proj k) (EuclideanSpace.single k (1 : ℝ)) g Λ (v, z) j =
      if j = k then z k + Real.smoothTransition v * Λ z * (g (z k) - z k) else z j := by
  by_cases hj : j = k
  · subst hj
    simp [lineShear]
  · simp [lineShear, hj]

/-- A family of shears along a coordinate, with a weight which does not depend on this
coordinate and a function with positive derivative, is a compactly supported isotopy if it is
the identity outside a compact set. -/
theorem isCompactIsotopy_lineShear (k : Fin 3) (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, 0 < deriv g t)
    (hΛ : ContDiff ℝ ∞ Λ) (hΛ0 : ∀ z, 0 ≤ Λ z) (hΛ1 : ∀ z, Λ z ≤ 1)
    (hΛe : ∀ (z : E3) (a : ℝ), Λ (z + a • EuclideanSpace.single k (1 : ℝ)) = Λ z) {K : Set E3}
    (hK : IsCompact K) (hsupp : ∀ v z, z ∉ K →
      lineShear (EuclideanSpace.proj k) (EuclideanSpace.single k (1 : ℝ)) g Λ (v, z) = z) :
    IsCompactIsotopy (fun v z =>
      lineShear (EuclideanSpace.proj k) (EuclideanSpace.single k (1 : ℝ)) g Λ (v, z)) K := by
  have he : (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) (EuclideanSpace.single k (1 : ℝ)) = 1 := by
    simp
  exact isCompactIsotopy_of_injective (contDiff_lineShear hg hΛ) lineShear_zero
    (injective_lineShear he (strictMono_of_deriv_pos hgd) hΛ0 hΛ1 hΛe)
    (injective_fderiv_lineShear he hg hgd hΛ hΛ0 hΛ1 hΛe) hK hsupp

end CoordShear

/-! ### An expansion of the line -/

/-- **An expansion of the line.**  For `0 < δ ≤ 1 / 3` and a point `z` within `2 ρ` of `c` the
inverse of the squeeze `Skein.exists_squeezeLine`, at the scale `ρ` round `c`, is a smooth
function of the line with positive derivative which is the identity outside
`(c - 4 ρ, c + 4 ρ)`, takes values in `[c - 3 ρ, c + 3 ρ]` only at the points within `3 δ ρ` of
`z`, and maps the points on the right of `c + 3 ρ` to the right of `c + 3 ρ` and those on the
left of `c - 3 ρ` to the left of `c - 3 ρ`. -/
theorem exists_expandLine {c ρ z δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδ3 : δ ≤ 1 / 3)
    (hz : |z - c| ≤ 2 * ρ) :
    ∃ E : ℝ → ℝ, ContDiff ℝ ∞ E ∧ (∀ t, 0 < deriv E t) ∧ (∀ t, 4 * ρ ≤ |t - c| → E t = t) ∧
      (∀ s, |E s - c| ≤ 3 * ρ → |s - z| ≤ 3 * δ * ρ) ∧
      (∀ s, c + 3 * ρ < s → c + 3 * ρ < E s) ∧ ∀ s, s < c - 3 * ρ → E s < c - 3 * ρ := by
  have hx : |(z - c) / ρ| ≤ 2 := by
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    exact hz
  obtain ⟨G, hG, hGd, hG3, hG4⟩ := exists_squeezeLine hδ hδ3 hx
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hmono : StrictMono G := strictMono_of_deriv_pos hGd
  have hsurj : Surjective G := by
    intro s
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max |s| 4 + 1 := ⟨_, rfl⟩
    have hT4 : 4 ≤ T := by rw [hT]; linarith [le_max_right |s| 4]
    have hTs : |s| < T := by rw [hT]; linarith [le_max_left |s| 4]
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hTs
    have h1 : G (-T) = -T := hG4 _ (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hT4)
    have h2 : G T = T := hG4 _ (by rw [abs_of_nonneg (by linarith)]; exact hT4)
    have h3 : s ∈ Icc (G (-T)) (G T) := by
      rw [h1, h2]
      exact ⟨hs1.le, hs2.le⟩
    obtain ⟨t, -, ht⟩ :=
      intermediate_value_Icc (by linarith : -T ≤ T) hG.continuous.continuousOn h3
    exact ⟨t, ht⟩
  have hr' : ∀ s, G (invFun G s) = s := fun s => MonotoneInterpolation.apply_invFun (hsurj s)
  have hl' : ∀ t, invFun G (G t) = t := MonotoneInterpolation.invFun_apply hGd
  have hG3' : G 3 = (z - c) / ρ + δ * 3 := hG3 3 (by norm_num)
  have hG3'' : G (-3) = (z - c) / ρ + δ * (-3) := hG3 (-3) (by norm_num)
  have hIs : ContDiff ℝ ∞ (invFun G) := by
    rw [← MonotoneInterpolation.homeomorph_symm_eq_invFun hGd hsurj]
    exact MonotoneInterpolation.contDiff_homeomorph_symm hG hGd hsurj
  have hId : ∀ t, 0 < deriv (invFun G) t := fun t =>
    MonotoneInterpolation.deriv_invFun_pos hG hGd (hsurj t)
  -- the normalised expansion
  have hI4 : ∀ t, 4 ≤ |t| → invFun G t = t := by
    intro t ht
    conv_lhs => rw [← hG4 t ht]
    exact hl' t
  have hI3 : ∀ s, |invFun G s| ≤ 3 → |s - (z - c) / ρ| ≤ 3 * δ := by
    intro s hs
    have h1 : s = (z - c) / ρ + δ * invFun G s := by
      conv_lhs => rw [← hr' s]
      exact hG3 _ hs
    have h2 : s - (z - c) / ρ = δ * invFun G s := by linarith
    rw [h2, abs_mul, abs_of_pos hδ, mul_comm]
    exact mul_le_mul_of_nonneg_right hs hδ.le
  have hIr : ∀ s, 3 < s → 3 < invFun G s := by
    intro s hs
    by_contra hcon
    have h1 : G (invFun G s) ≤ G 3 := hmono.monotone (not_lt.1 hcon)
    rw [hr' s, hG3'] at h1
    linarith
  have hIl : ∀ s, s < -3 → invFun G s < -3 := by
    intro s hs
    by_contra hcon
    have h1 : G (-3) ≤ G (invFun G s) := hmono.monotone (not_lt.1 hcon)
    rw [hr' s, hG3''] at h1
    linarith
  -- the expansion at the scale `ρ` round `c`
  have hu : ∀ t : ℝ, ρ * ((t - c) / ρ) = t - c := fun t => by field_simp
  refine ⟨fun t => c + ρ * invFun G ((t - c) / ρ), ?_, fun t => ?_, fun t ht => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact contDiff_const.add (contDiff_const.mul (hIs.comp
      ((contDiff_id.sub contDiff_const).div_const ρ)))
  · have h1 : HasDerivAt (fun t : ℝ => (t - c) / ρ) (1 / ρ) t :=
      ((hasDerivAt_id t).sub_const c).div_const ρ
    have h2 : HasDerivAt (invFun G) (deriv (invFun G) ((t - c) / ρ)) ((t - c) / ρ) :=
      (hIs.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => invFun G ((t - c) / ρ))
        (deriv (invFun G) ((t - c) / ρ) * (1 / ρ)) t := by
      have h := HasDerivAt.comp t h2 h1
      exact h
    rw [((h3.const_mul ρ).const_add c).deriv]
    exact mul_pos hρ (mul_pos (hId _) (by positivity))
  · have h1 : 4 ≤ |(t - c) / ρ| := by
      rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
      exact ht
    show c + ρ * invFun G ((t - c) / ρ) = t
    rw [hI4 _ h1, hu]
    ring
  · have h1 : |invFun G ((s - c) / ρ)| ≤ 3 := by
      have h2 : c + ρ * invFun G ((s - c) / ρ) - c = ρ * invFun G ((s - c) / ρ) := by ring
      rw [h2, abs_mul, abs_of_pos hρ] at hs
      exact le_of_mul_le_mul_left (by linarith) hρ
    have h3 := hI3 _ h1
    have h4 : (s - c) / ρ - (z - c) / ρ = (s - z) / ρ := by ring
    rw [h4, abs_div, abs_of_pos hρ, div_le_iff₀ hρ] at h3
    exact h3
  · have h1 : 3 < (s - c) / ρ := by
      rw [lt_div_iff₀ hρ]
      linarith
    have h2 := hIr _ h1
    show c + 3 * ρ < c + ρ * invFun G ((s - c) / ρ)
    nlinarith
  · have h1 : (s - c) / ρ < -3 := by
      rw [div_lt_iff₀ hρ]
      linarith
    have h2 := hIl _ h1
    show c + ρ * invFun G ((s - c) / ρ) < c - 3 * ρ
    nlinarith

/-! ### Cut-off functions -/

/-- A smooth function with values in `[0, 1]` which is `1` on `[b, c]` and `0` outside
`(a, d)`. -/
theorem exists_plateau {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, f t ≤ 1) ∧
      (∀ t, b ≤ t → t ≤ c → f t = 1) ∧ (∀ t, t ≤ a → f t = 0) ∧ ∀ t, d ≤ t → f t = 0 := by
  refine ⟨fun t => MonotoneInterpolation.switch a b t * (1 - MonotoneInterpolation.switch c d t),
    (MonotoneInterpolation.contDiff_switch _ _).mul
      (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _)),
    fun t => mul_nonneg (MonotoneInterpolation.switch_nonneg _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _)),
    fun t => mul_le_one₀ (MonotoneInterpolation.switch_le_one _ _ _)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _))
      (by linarith [MonotoneInterpolation.switch_nonneg c d t]), fun t h1 h2 => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · show MonotoneInterpolation.switch a b t * (1 - MonotoneInterpolation.switch c d t) = 1
    rw [MonotoneInterpolation.switch_of_ge hab h1, MonotoneInterpolation.switch_of_le hcd h2]
    norm_num
  · show MonotoneInterpolation.switch a b t * (1 - MonotoneInterpolation.switch c d t) = 0
    rw [MonotoneInterpolation.switch_of_le hab ht, zero_mul]
  · show MonotoneInterpolation.switch a b t * (1 - MonotoneInterpolation.switch c d t) = 0
    rw [MonotoneInterpolation.switch_of_ge hcd ht, sub_self, mul_zero]

/-- A smooth function with values in `[0, 1]` which is `1` where `|t - c| ≤ a` and `0` where
`b ≤ |t - c|`. -/
theorem exists_bump {c a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, f t ≤ 1) ∧
      (∀ t, |t - c| ≤ a → f t = 1) ∧ ∀ t, b ≤ |t - c| → f t = 0 := by
  obtain ⟨f, hf, hf0, hf1, hfin, hfl, hfr⟩ :=
    exists_plateau (a := c - b) (b := c - a) (c := c + a) (d := c + b) (by linarith) (by linarith)
  refine ⟨f, hf, hf0, hf1, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    exact hfin t (by linarith) (by linarith)
  · rcases le_abs'.1 ht with h | h
    · exact hfl t (by linarith)
    · exact hfr t (by linarith)

/-- A smooth function of the height with values in `[0, 1]` which vanishes where `|t - c| ≤ a`
and beyond `H + 1`, and is `1` where `a + d ≤ |t - c| ≤ H`, on both sides. -/
theorem exists_clearCutoff {c a d H : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, f t ≤ 1) ∧
      (∀ t, |t - c| ≤ a → f t = 0) ∧ (∀ t, a + d ≤ |t - c| → |t - c| ≤ H → f t = 1) ∧
      ∀ t, H + 1 ≤ |t - c| → f t = 0 := by
  obtain ⟨μ, hμ, hμ0, hμ1, hμin, hμl, hμr⟩ :=
    exists_plateau (a := a) (b := a + d) (c := H) (d := H + 1) (by linarith) (by linarith)
  have hpos : ContDiff ℝ ∞ fun t : ℝ => μ (t - c) := hμ.comp (contDiff_id.sub contDiff_const)
  have hneg : ContDiff ℝ ∞ fun t : ℝ => μ (c - t) := hμ.comp (contDiff_const.sub contDiff_id)
  refine ⟨fun t => μ (t - c) + μ (c - t), hpos.add hneg,
    fun t => add_nonneg (hμ0 _) (hμ0 _), fun t => ?_, fun t ht => ?_, fun t h1 h2 => ?_,
    fun t ht => ?_⟩
  · rcases le_total c t with h | h
    · show μ (t - c) + μ (c - t) ≤ 1
      rw [hμl (c - t) (by linarith), add_zero]
      exact hμ1 _
    · show μ (t - c) + μ (c - t) ≤ 1
      rw [hμl (t - c) (by linarith), zero_add]
      exact hμ1 _
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    show μ (t - c) + μ (c - t) = 0
    rw [hμl (t - c) h2, hμl (c - t) (by linarith), add_zero]
  · rcases le_total c t with h | h
    · rw [abs_of_nonneg (by linarith)] at h1 h2
      show μ (t - c) + μ (c - t) = 1
      rw [hμin (t - c) h1 h2, hμl (c - t) (by linarith), add_zero]
    · rw [abs_of_nonpos (by linarith)] at h1 h2
      show μ (t - c) + μ (c - t) = 1
      rw [hμin (c - t) (by linarith) (by linarith), hμl (t - c) (by linarith), zero_add]
  · rcases le_total c t with h | h
    · rw [abs_of_nonneg (by linarith)] at ht
      show μ (t - c) + μ (c - t) = 0
      rw [hμr (t - c) ht, hμl (c - t) (by linarith), add_zero]
    · rw [abs_of_nonpos (by linarith)] at ht
      show μ (t - c) + μ (c - t) = 0
      rw [hμr (c - t) (by linarith), hμl (t - c) (by linarith), zero_add]

/-- A mean of two numbers on the right of `a` is on the right of `a`. -/
theorem lt_mean {a s t l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : a < s) (ht : a < t) :
    a < s + l * (t - s) := by
  nlinarith [mul_nonneg hl0 (sub_nonneg.2 ht.le),
    mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hs.le), mul_pos (sub_pos.2 hs) (sub_pos.2 ht)]

/-- A mean of two numbers on the left of `a` is on the left of `a`. -/
theorem mean_lt {a s t l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : s < a) (ht : t < a) :
    s + l * (t - s) < a := by
  have := lt_mean hl0 hl1 (a := -a) (s := -s) (t := -t) (by linarith) (by linarith)
  linarith

/-- A mean of two numbers within `r` of `c` is within `r` of `c`. -/
theorem abs_mean_sub_le {c r s t l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : |s - c| ≤ r)
    (ht : |t - c| ≤ r) : |s + l * (t - s) - c| ≤ r := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-! ### The free column -/

/-- **A free column over an affine cube.**  Let the cube of the thickened strip over the square
`|x - x₀|, |y - y₀| ≤ 3 ρ` at the heights `|h - h₀| ≤ 3 ρ` lie inside the strip, at the distance
`3 ρ` from the walls at least, and let `K` be a compact set which does not meet the top and the
bottom of the cube and which leaves points of the strip arbitrarily close to `(x₀, y₀)` free:
no point of `K` lies over them.  Then some interior diffeotopy ends at a map which preserves the
orientation, is the identity at the heights of the cube, and after which every point of `K` over
the square lies at the heights of the cube. -/
theorem exists_diffeotopy_clear {x₀ y₀ h₀ ρ : ℝ} (hρ : 0 < ρ) (hx0 : 6 * ρ < x₀)
    (hx1 : x₀ + 6 * ρ < 1) {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} (hK : IsCompact K)
    (hfaces : ∀ p ∈ K, |(p.1.1 : ℝ) - x₀| ≤ 3 * ρ → |p.1.2 - y₀| ≤ 3 * ρ →
      |p.2 - h₀| ≠ 3 * ρ)
    (hthin : ∀ ε > 0, ∃ x y : ℝ, |x - x₀| < ε ∧ |y - y₀| < ε ∧
      ∀ p ∈ K, ¬ ((p.1.1 : ℝ) = x ∧ p.1.2 = y)) :
    ∃ Θ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
      IsInteriorDiffeotopy (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) Θ ∧
      (thickenedOrientation orientation).Preserves (thickenedOrientation orientation) (Θ 1) ∧
      (∀ p, |p.2 - h₀| ≤ 3 * ρ → Θ 1 p = p) ∧
      ∀ p ∈ K, |((Θ 1 p).1.1 : ℝ) - x₀| ≤ 3 * ρ → |(Θ 1 p).1.2 - y₀| ≤ 3 * ρ →
        |p.2 - h₀| ≤ 3 * ρ := by
  have hcx : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => (p.1.1 : ℝ) := by fun_prop
  have hcy : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.1.2 := by fun_prop
  have hch : Continuous fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.2 := by fun_prop
  -- a gap above and below the cube
  obtain ⟨d, hd, hgap⟩ : ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, |(p.1.1 : ℝ) - x₀| ≤ 3 * ρ →
      |p.1.2 - y₀| ≤ 3 * ρ → 3 * ρ ≤ |p.2 - h₀| → 3 * ρ + d < |p.2 - h₀| := by
    obtain ⟨A, hA⟩ : ∃ A : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ), A = K ∩
        ({p | |(p.1.1 : ℝ) - x₀| ≤ 3 * ρ} ∩ ({p | |p.1.2 - y₀| ≤ 3 * ρ} ∩
          {p | 3 * ρ ≤ |p.2 - h₀|})) := ⟨_, rfl⟩
    have hAc : IsCompact A := by
      rw [hA]
      exact hK.inter_right ((isClosed_le ((hcx.sub continuous_const).abs) continuous_const).inter
        ((isClosed_le ((hcy.sub continuous_const).abs) continuous_const).inter
          (isClosed_le continuous_const ((hch.sub continuous_const).abs))))
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · refine ⟨1, one_pos, fun p hp h1 h2 h3 => ?_⟩
      have : p ∈ A := by
        rw [hA]
        exact ⟨hp, h1, h2, h3⟩
      rw [hAe] at this
      exact absurd this (notMem_empty p)
    · have hc : ContinuousOn (fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => |p.2 - h₀|) A :=
        ((hch.sub continuous_const).abs).continuousOn
      obtain ⟨p₀, hp₀, hmin⟩ := hAc.exists_isMinOn hAne hc
      have hp₀' := hp₀
      rw [hA] at hp₀'
      have h3 : 3 * ρ < |p₀.2 - h₀| :=
        lt_of_le_of_ne hp₀'.2.2.2 (Ne.symm (hfaces p₀ hp₀'.1 hp₀'.2.1 hp₀'.2.2.1))
      refine ⟨(|p₀.2 - h₀| - 3 * ρ) / 2, by linarith, fun p hp h1 h2 h3' => ?_⟩
      have hpA : p ∈ A := by
        rw [hA]
        exact ⟨hp, h1, h2, h3'⟩
      have h4 : |p₀.2 - h₀| ≤ |p.2 - h₀| := hmin hpA
      linarith
  -- a thin free column
  obtain ⟨zx, zy, hzx, hzy, hfree⟩ := hthin ρ hρ
  obtain ⟨δ, hδ, hδ3, hthin'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 3 ∧ ∀ p ∈ K,
      ¬ (|(p.1.1 : ℝ) - zx| ≤ 3 * δ * ρ ∧ |p.1.2 - zy| ≤ 3 * δ * ρ) := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1 / 3, by norm_num, le_rfl, fun p hp => ?_⟩
      rw [hKe] at hp
      exact absurd hp (notMem_empty p)
    · have hc : ContinuousOn (fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ =>
          max |(p.1.1 : ℝ) - zx| |p.1.2 - zy|) K :=
        (((hcx.sub continuous_const).abs).max ((hcy.sub continuous_const).abs)).continuousOn
      obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne hc
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max |(p₀.1.1 : ℝ) - zx| |p₀.1.2 - zy| := ⟨_, rfl⟩
      have hpos : 0 < m := by
        rw [hm]
        by_contra hcon
        have h1 : |(p₀.1.1 : ℝ) - zx| ≤ 0 := (le_max_left _ _).trans (not_lt.1 hcon)
        have h2 : |p₀.1.2 - zy| ≤ 0 := (le_max_right _ _).trans (not_lt.1 hcon)
        exact hfree p₀ hp₀ ⟨sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))),
          sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))⟩
      refine ⟨min (m / (6 * ρ)) (1 / 3), lt_min (by positivity) (by norm_num),
        min_le_right _ _, fun p hp hcon => ?_⟩
      have h1 : m ≤ max |(p.1.1 : ℝ) - zx| |p.1.2 - zy| := by
        rw [hm]
        exact hmin hp
      have h2 : max |(p.1.1 : ℝ) - zx| |p.1.2 - zy| ≤ 3 * min (m / (6 * ρ)) (1 / 3) * ρ :=
        max_le hcon.1 hcon.2
      have h3 : 3 * min (m / (6 * ρ)) (1 / 3) * ρ ≤ 3 * (m / (6 * ρ)) * ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
          hρ.le
      have h4 : 3 * (m / (6 * ρ)) * ρ = m / 2 := by
        field_simp
        ring
      linarith
  -- a bound for the heights
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ p ∈ K, |p.2 - h₀| ≤ H := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (f := fun p : (Icc (0 : ℝ) 1 × ℝ) × ℝ => p.2 - h₀) (hch.sub continuous_const).continuousOn
    exact ⟨B, fun p hp => by simpa using hB p hp⟩
  -- the functions
  obtain ⟨gx, hgx, hgxd, hgx4, hgx3, hgxr, hgxl⟩ :=
    exists_expandLine (c := x₀) (z := zx) hρ hδ hδ3 (by linarith)
  obtain ⟨gy, hgy, hgyd, hgy4, hgy3, hgyr, hgyl⟩ :=
    exists_expandLine (c := y₀) (z := zy) hρ hδ hδ3 (by linarith)
  obtain ⟨θx, hθx, hθx0, hθx1, hθxin, hθxout⟩ :=
    exists_bump (c := x₀) (a := 3 * ρ) (b := 4 * ρ) (by linarith)
  obtain ⟨θy, hθy, hθy0, hθy1, hθyin, hθyout⟩ :=
    exists_bump (c := y₀) (a := 3 * ρ) (b := 4 * ρ) (by linarith)
  obtain ⟨lam, hlam, hlam0, hlam1, hlamin, hlamone, hlamout⟩ :=
    exists_clearCutoff (c := h₀) (a := 3 * ρ) (d := d) (H := H) (by positivity) hd
  have hgbox : ∀ (g : ℝ → ℝ) (c : ℝ), (∀ t, 0 < deriv g t) → (∀ t, 4 * ρ ≤ |t - c| → g t = t) →
      ∀ t, |t - c| ≤ 4 * ρ → |g t - c| ≤ 4 * ρ := by
    intro g c hgd hg4 t ht
    have hmono : Monotone g := (strictMono_of_deriv_pos hgd).monotone
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    have h3 : g (c + 4 * ρ) = c + 4 * ρ :=
      hg4 _ (by rw [add_sub_cancel_left, abs_of_pos (by positivity)])
    have h4 : g (c - 4 * ρ) = c - 4 * ρ := hg4 _ (by
      have : c - 4 * ρ - c = -(4 * ρ) := by ring
      rw [this, abs_neg, abs_of_pos (by positivity)])
    have h5 : g (c - 4 * ρ) ≤ g t := hmono (by linarith)
    have h6 : g t ≤ g (c + 4 * ρ) := hmono (by linarith)
    rw [h4] at h5
    rw [h3] at h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the weights
  have hcoord : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : E3 => z j := fun j =>
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff
  obtain ⟨Λ₁, hΛ₁def⟩ : ∃ Λ₁ : E3 → ℝ, Λ₁ = fun z => lam (z 2) * θy (z 1) := ⟨_, rfl⟩
  obtain ⟨Λ₂, hΛ₂def⟩ : ∃ Λ₂ : E3 → ℝ, Λ₂ = fun z => lam (z 2) * θx (z 0) := ⟨_, rfl⟩
  have hΛ₁a : ∀ z, Λ₁ z = lam (z 2) * θy (z 1) := fun z => by rw [hΛ₁def]
  have hΛ₂a : ∀ z, Λ₂ z = lam (z 2) * θx (z 0) := fun z => by rw [hΛ₂def]
  have hΛ₁ : ContDiff ℝ ∞ Λ₁ := by
    rw [hΛ₁def]
    exact (hlam.comp (hcoord 2)).mul (hθy.comp (hcoord 1))
  have hΛ₂ : ContDiff ℝ ∞ Λ₂ := by
    rw [hΛ₂def]
    exact (hlam.comp (hcoord 2)).mul (hθx.comp (hcoord 0))
  have hΛ₁0 : ∀ z, 0 ≤ Λ₁ z := fun z => by
    rw [hΛ₁a]
    exact mul_nonneg (hlam0 _) (hθy0 _)
  have hΛ₂0 : ∀ z, 0 ≤ Λ₂ z := fun z => by
    rw [hΛ₂a]
    exact mul_nonneg (hlam0 _) (hθx0 _)
  have hΛ₁1 : ∀ z, Λ₁ z ≤ 1 := fun z => by
    rw [hΛ₁a]
    exact mul_le_one₀ (hlam1 _) (hθy0 _) (hθy1 _)
  have hΛ₂1 : ∀ z, Λ₂ z ≤ 1 := fun z => by
    rw [hΛ₂a]
    exact mul_le_one₀ (hlam1 _) (hθx0 _) (hθx1 _)
  have hΛ₁e : ∀ (z : E3) (a : ℝ), Λ₁ (z + a • EuclideanSpace.single 0 (1 : ℝ)) = Λ₁ z := by
    intro z a
    rw [hΛ₁a, hΛ₁a]
    simp
  have hΛ₂e : ∀ (z : E3) (a : ℝ), Λ₂ (z + a • EuclideanSpace.single 1 (1 : ℝ)) = Λ₂ z := by
    intro z a
    rw [hΛ₂a, hΛ₂a]
    simp
  -- the support
  obtain ⟨B, hBdef⟩ : ∃ B : Set E3, B = ofCoords3 '' (Icc (x₀ - 4 * ρ) (x₀ + 4 * ρ) ×ˢ
      Icc (y₀ - 4 * ρ) (y₀ + 4 * ρ) ×ˢ Icc (h₀ - (H + 1)) (h₀ + (H + 1))) := ⟨_, rfl⟩
  have hBc : IsCompact B := by
    rw [hBdef]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image ofCoords3.continuous
  have hBmem : ∀ z : E3, |z 0 - x₀| ≤ 4 * ρ → |z 1 - y₀| ≤ 4 * ρ → |z 2 - h₀| ≤ H + 1 →
      z ∈ B := by
    intro z h0 h1 h2
    obtain ⟨h01, h02⟩ := abs_le.1 h0
    obtain ⟨h11, h12⟩ := abs_le.1 h1
    obtain ⟨h21, h22⟩ := abs_le.1 h2
    rw [hBdef]
    refine ⟨coords3 z, ?_, ofCoords3_coords3 z⟩
    rw [coords3_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hBfst : ∀ z ∈ B, |z 0 - x₀| ≤ 4 * ρ := by
    intro z hz
    rw [hBdef] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    have h0 : (ofCoords3 q) 0 = q.1 := by
      rw [ofCoords3_apply]
      rfl
    rw [h0]
    exact abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  -- the two shears
  obtain ⟨S₁, hS₁def⟩ : ∃ S₁ : ℝ → E3 → E3, S₁ = fun v z =>
      lineShear (EuclideanSpace.proj 0) (EuclideanSpace.single 0 (1 : ℝ)) gx Λ₁ (v, z) :=
    ⟨_, rfl⟩
  obtain ⟨S₂, hS₂def⟩ : ∃ S₂ : ℝ → E3 → E3, S₂ = fun v z =>
      lineShear (EuclideanSpace.proj 1) (EuclideanSpace.single 1 (1 : ℝ)) gy Λ₂ (v, z) :=
    ⟨_, rfl⟩
  have hS₁0 : ∀ v z, S₁ v z 0 = z 0 + Real.smoothTransition v * Λ₁ z * (gx (z 0) - z 0) :=
    fun v z => by rw [hS₁def]; exact (lineShear_single_apply 0 0 v z).trans (if_pos rfl)
  have hS₁1 : ∀ v z, S₁ v z 1 = z 1 :=
    fun v z => by rw [hS₁def]; exact (lineShear_single_apply 0 1 v z).trans (if_neg (by decide))
  have hS₁2 : ∀ v z, S₁ v z 2 = z 2 :=
    fun v z => by rw [hS₁def]; exact (lineShear_single_apply 0 2 v z).trans (if_neg (by decide))
  have hS₂0 : ∀ v z, S₂ v z 0 = z 0 :=
    fun v z => by rw [hS₂def]; exact (lineShear_single_apply 1 0 v z).trans (if_neg (by decide))
  have hS₂1 : ∀ v z, S₂ v z 1 = z 1 + Real.smoothTransition v * Λ₂ z * (gy (z 1) - z 1) :=
    fun v z => by rw [hS₂def]; exact (lineShear_single_apply 1 1 v z).trans (if_pos rfl)
  have hS₂2 : ∀ v z, S₂ v z 2 = z 2 :=
    fun v z => by rw [hS₂def]; exact (lineShear_single_apply 1 2 v z).trans (if_neg (by decide))
  have hext : ∀ z w : E3, z 0 = w 0 → z 1 = w 1 → z 2 = w 2 → z = w := by
    intro z w h0 h1 h2
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  -- the shears are the identity where a weight vanishes
  have hS₁id : ∀ v z, Λ₁ z = 0 ∨ gx (z 0) = z 0 → S₁ v z = z := by
    intro v z h
    refine hext _ _ ?_ (hS₁1 v z) (hS₁2 v z)
    rw [hS₁0]
    rcases h with h | h
    · rw [h, mul_zero, zero_mul, add_zero]
    · rw [h, sub_self, mul_zero, add_zero]
  have hS₂id : ∀ v z, Λ₂ z = 0 ∨ gy (z 1) = z 1 → S₂ v z = z := by
    intro v z h
    refine hext _ _ (hS₂0 v z) ?_ (hS₂2 v z)
    rw [hS₂1]
    rcases h with h | h
    · rw [h, mul_zero, zero_mul, add_zero]
    · rw [h, sub_self, mul_zero, add_zero]
  have hsupp₁ : ∀ v z, z ∉ B → S₁ v z = z := by
    intro v z hz
    refine hS₁id v z ?_
    by_cases h0 : |z 0 - x₀| ≤ 4 * ρ
    · left
      rw [hΛ₁a]
      by_cases h1 : |z 1 - y₀| ≤ 4 * ρ
      · have h2 : H + 1 ≤ |z 2 - h₀| := (not_le.1 fun h2 => hz (hBmem z h0 h1 h2)).le
        rw [hlamout _ h2, zero_mul]
      · rw [hθyout _ (not_le.1 h1).le, mul_zero]
    · right
      exact hgx4 _ (not_le.1 h0).le
  have hsupp₂ : ∀ v z, z ∉ B → S₂ v z = z := by
    intro v z hz
    refine hS₂id v z ?_
    by_cases h1 : |z 1 - y₀| ≤ 4 * ρ
    · left
      rw [hΛ₂a]
      by_cases h0 : |z 0 - x₀| ≤ 4 * ρ
      · have h2 : H + 1 ≤ |z 2 - h₀| := (not_le.1 fun h2 => hz (hBmem z h0 h1 h2)).le
        rw [hlamout _ h2, zero_mul]
      · rw [hθxout _ (not_le.1 h0).le, mul_zero]
    · right
      exact hgy4 _ (not_le.1 h1).le
  have hD₁ : IsCompactIsotopy S₁ B := by
    rw [hS₁def]
    exact isCompactIsotopy_lineShear 0 hgx hgxd hΛ₁ hΛ₁0 hΛ₁1 hΛ₁e hBc
      (by rw [hS₁def] at hsupp₁; exact hsupp₁)
  have hD₂ : IsCompactIsotopy S₂ B := by
    rw [hS₂def]
    exact isCompactIsotopy_lineShear 1 hgy hgyd hΛ₂ hΛ₂0 hΛ₂1 hΛ₂e hBc
      (by rw [hS₂def] at hsupp₂; exact hsupp₂)
  have hD := hD₂.comp hD₁
  rw [union_self] at hD
  -- the chart of the slab and the implanted isotopy
  obtain ⟨χ, hχ, hχinj, hχc⟩ := exists_slabChart (a := x₀ - 5 * ρ) (b := x₀ + 5 * ρ)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨Θ, hΘ, hΘo, hΘχ, hΘout⟩ := exists_isInteriorDiffeotopy_of_isCompactIsotopy hχ hχinj hD
  have hχ1 : ∀ z : E3, |z 0 - x₀| ≤ 5 * ρ →
      ((χ z).1.1 : ℝ) = z 0 ∧ (χ z).1.2 = z 1 ∧ (χ z).2 = z 2 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := abs_le.1 hz
    have h1 := hχc z ⟨by linarith, by linarith⟩
    have h2 := congrArg coords3 h1
    rw [coords3_ofCoords3, coords3_apply] at h2
    exact ⟨congrArg Prod.fst h2, congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h2,
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h2⟩
  have hcoords : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (ofCoords3 (thickCoord p)) 0 = (p.1.1 : ℝ) ∧
      (ofCoords3 (thickCoord p)) 1 = p.1.2 ∧ (ofCoords3 (thickCoord p)) 2 = p.2 := by
    intro p
    rw [ofCoords3_apply]
    exact ⟨rfl, rfl, rfl⟩
  have hpχ : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - x₀| ≤ 5 * ρ →
      χ (ofCoords3 (thickCoord p)) = p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := abs_le.1 hp
    have h1 := hχc (ofCoords3 (thickCoord p)) (by
      rw [(hcoords p).1]
      exact ⟨by linarith, by linarith⟩)
    have h2 := congrArg coords3 h1
    rw [coords3_ofCoords3, coords3_ofCoords3] at h2
    exact thickCoord_injective h2
  -- the first coordinate stays in the slab
  have hl₁ : ∀ v z, 0 ≤ Real.smoothTransition v * Λ₁ z ∧ Real.smoothTransition v * Λ₁ z ≤ 1 :=
    fun v z => ⟨mul_nonneg (Real.smoothTransition.nonneg v) (hΛ₁0 z),
      mul_le_one₀ (Real.smoothTransition.le_one v) (hΛ₁0 z) (hΛ₁1 z)⟩
  have hslab : ∀ v z, |z 0 - x₀| ≤ 5 * ρ → |S₂ v (S₁ v z) 0 - x₀| ≤ 5 * ρ := by
    intro v z hz
    rw [hS₂0, hS₁0]
    by_cases h0 : |z 0 - x₀| ≤ 4 * ρ
    · exact (abs_mean_sub_le (hl₁ v z).1 (hl₁ v z).2 h0 (hgbox gx x₀ hgxd hgx4 _ h0)).trans
        (by linarith)
    · rw [hgx4 _ (not_le.1 h0).le, sub_self, mul_zero, add_zero]
      exact hz
  refine ⟨Θ, hΘ, hΘo 1, fun p hp => ?_, fun p hp hX hY => ?_⟩
  · -- the heights of the cube are fixed
    by_cases hpB : p ∈ χ '' B
    · obtain ⟨z, hz, rfl⟩ := hpB
      have hz5 : |z 0 - x₀| ≤ 5 * ρ := (hBfst z hz).trans (by linarith)
      rw [(hχ1 z hz5).2.2] at hp
      have h1 : S₁ 1 z = z := hS₁id 1 z (Or.inl (by rw [hΛ₁a, hlamin _ hp, zero_mul]))
      have h2 : S₂ 1 z = z := hS₂id 1 z (Or.inl (by rw [hΛ₂a, hlamin _ hp, zero_mul]))
      rw [hΘχ]
      show χ (S₂ 1 (S₁ 1 z)) = χ z
      rw [h1, h2]
    · exact hΘout 1 p hpB
  · by_contra hcon
    have hcon' : 3 * ρ < |p.2 - h₀| := not_le.1 hcon
    -- the point lies in the slab of the chart
    have hpx : |(p.1.1 : ℝ) - x₀| ≤ 5 * ρ := by
      by_contra hpx
      have hpB : p ∉ χ '' B := by
        rintro ⟨z, hz, rfl⟩
        have hz4 := hBfst z hz
        rw [(hχ1 z (hz4.trans (by linarith))).1] at hpx
        exact hpx (hz4.trans (by linarith))
      rw [hΘout 1 p hpB] at hX
      exact hpx (hX.trans (by linarith))
    obtain ⟨x, hxdef⟩ : ∃ x : E3, x = ofCoords3 (thickCoord p) := ⟨_, rfl⟩
    have hx0 : x 0 = (p.1.1 : ℝ) := by rw [hxdef]; exact (hcoords p).1
    have hx1 : x 1 = p.1.2 := by rw [hxdef]; exact (hcoords p).2.1
    have hx2 : x 2 = p.2 := by rw [hxdef]; exact (hcoords p).2.2
    have hχx : χ x = p := by rw [hxdef]; exact hpχ p hpx
    have hT : Θ 1 p = χ (S₂ 1 (S₁ 1 x)) := by
      conv_lhs => rw [← hχx]
      exact hΘχ 1 x
    obtain ⟨hc1, hc2, -⟩ := hχ1 _ (hslab 1 x (by rw [hx0]; exact hpx))
    rw [hT, hc1, hS₂0, hS₁0, Real.smoothTransition.one, one_mul] at hX
    rw [hT, hc2, hS₂1, hS₁1, Real.smoothTransition.one, one_mul] at hY
    -- the point lies over the square
    have hx3 : |x 0 - x₀| ≤ 3 * ρ := by
      by_contra h
      rcases lt_abs.1 (not_le.1 h) with h' | h'
      · have h1 := lt_mean (a := x₀ + 3 * ρ) (s := x 0) (t := gx (x 0)) (hΛ₁0 x) (hΛ₁1 x)
          (by linarith) (hgxr _ (by linarith))
        linarith [(abs_le.1 hX).2]
      · have h1 := mean_lt (a := x₀ - 3 * ρ) (s := x 0) (t := gx (x 0)) (hΛ₁0 x) (hΛ₁1 x)
          (by linarith) (hgxl _ (by linarith))
        linarith [(abs_le.1 hX).1]
    have hy3 : |x 1 - y₀| ≤ 3 * ρ := by
      by_contra h
      rcases lt_abs.1 (not_le.1 h) with h' | h'
      · have h1 := lt_mean (a := y₀ + 3 * ρ) (s := x 1) (t := gy (x 1)) (hΛ₂0 (S₁ 1 x))
          (hΛ₂1 (S₁ 1 x)) (by linarith) (hgyr _ (by linarith))
        linarith [(abs_le.1 hY).2]
      · have h1 := mean_lt (a := y₀ - 3 * ρ) (s := x 1) (t := gy (x 1)) (hΛ₂0 (S₁ 1 x))
          (hΛ₂1 (S₁ 1 x)) (by linarith) (hgyl _ (by linarith))
        linarith [(abs_le.1 hY).1]
    -- so it lies beyond the gap, where the shears are at full strength
    have hgap' := hgap p hp (by rw [← hx0]; exact hx3) (by rw [← hx1]; exact hy3) hcon'.le
    have hlamx : lam (x 2) = 1 := by
      rw [hx2]
      exact hlamone _ hgap'.le (hH p hp)
    have hΛ₁x : Λ₁ x = 1 := by rw [hΛ₁a, hlamx, hθyin _ hy3, one_mul]
    rw [hΛ₁x, one_mul, add_sub_cancel] at hX
    have hw0 : S₁ 1 x 0 = gx (x 0) := by
      rw [hS₁0, Real.smoothTransition.one, one_mul, hΛ₁x, one_mul, add_sub_cancel]
    have hΛ₂x : Λ₂ (S₁ 1 x) = 1 := by
      rw [hΛ₂a, hS₁2, hlamx, hw0, hθxin _ hX, one_mul]
    rw [hΛ₂x, one_mul, add_sub_cancel] at hY
    have h1 := hgx3 _ hX
    have h2 := hgy3 _ hY
    rw [hx0] at h1
    rw [hx1] at h2
    exact hthin' p hp ⟨h1, h2⟩

end Bigon

end Skein
