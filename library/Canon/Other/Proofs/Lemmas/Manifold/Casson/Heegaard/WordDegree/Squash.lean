import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Quaternion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squashing the unit quaternions around `-1`

A smooth homotopy from the identity of the unit quaternions to a map that is the identity near `-1`
and constant `1` away from a small ball about `-1`, and takes the value `-1` only at `-1`. Both
are extended radially to the non-zero quaternions.

## Main definitions

* `Canon.CassonHeegaard.squash`

## Main results

* `Canon.CassonHeegaard.squash_zero`, `Canon.CassonHeegaard.squash_one_of_le`
* `Canon.CassonHeegaard.squash_one_eq_self`, `Canon.CassonHeegaard.squash_one_eq_neg_one`
* `Canon.CassonHeegaard.contDiffAt_squash`
-/

noncomputable section

open Quaternion
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

/-- The unit quaternion on the ray of a quaternion. -/
def unitize (z : ℍ[ℝ]) : ℍ[ℝ] := ‖z‖⁻¹ • z

theorem norm_unitize {z : ℍ[ℝ]} (hz : z ≠ 0) : ‖unitize z‖ = 1 :=
  norm_smul_inv_norm hz

theorem unitize_of_norm_eq_one {z : ℍ[ℝ]} (hz : ‖z‖ = 1) : unitize z = z := by
  simp [unitize, hz]

theorem unitize_smul {r : ℝ} (hr : 0 < r) (z : ℍ[ℝ]) : unitize (r • z) = unitize z := by
  rw [unitize, unitize, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  congr 1
  field_simp

theorem contDiffAt_unitize {z : ℍ[ℝ]} (hz : z ≠ 0) : ContDiffAt ℝ ∞ unitize z :=
  ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id

/-- A smooth function of the real part: `1` close to `-1` and `0` from `-1 + δ` on. -/
def nearNegOne (δ a : ℝ) : ℝ := Real.smoothTransition (2 * (-1 + δ - a) / δ)

theorem nearNegOne_of_le {δ a : ℝ} (hδ : 0 < δ) (h : a ≤ -1 + δ / 2) : nearNegOne δ a = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))

theorem nearNegOne_of_ge {δ a : ℝ} (hδ : 0 < δ) (h : -1 + δ ≤ a) : nearNegOne δ a = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

/-- The weight of the identity at time `t` at a unit quaternion with real part `a`. -/
def squashWeight (δ t a : ℝ) : ℝ := 1 - t + t * nearNegOne δ a

/-- From the radial retraction at `t = 0` to the squash around `-1` of radius governed by `δ` at
`t = 1`. -/
def squash (δ t : ℝ) (z : ℍ[ℝ]) : ℍ[ℝ] :=
  unitize ((1 - squashWeight δ t (unitize z).re) • 1 +
    squashWeight δ t (unitize z).re • unitize z)

/-- A combination of `1` and a unit quaternion is a non-positive real only for one opposite
to `1`, or with the weight of the latter non-zero. -/
theorem eq_neg_one_of_combination {u : ℍ[ℝ]} (hu : ‖u‖ = 1) {c r : ℝ} (hr : r ≤ 0)
    (h : (1 - c) • (1 : ℍ[ℝ]) + c • u = r • 1) : u = -1 := by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp at h1 h2 h3 h4
  have hc : c ≠ 0 := fun hc => by rw [hc] at h1; linarith
  have e : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    rw [← normSq_def', normSq_eq_norm_mul_self, hu, one_mul]
  have i2 := h2.resolve_left hc
  have i3 := h3.resolve_left hc
  have i4 := h4.resolve_left hc
  rw [i2, i3, i4] at e
  have : u.re = 1 ∨ u.re = -1 := sq_eq_one_iff.1 (by linarith)
  rcases this with hre | hre
  · rw [hre] at h1
    linarith
  · ext <;> simp [hre, i2, i3, i4]

variable {δ : ℝ}

theorem squash_arg_ne_zero (hδ : 0 < δ) (t : ℝ) {u : ℍ[ℝ]} (hu : ‖u‖ = 1) :
    (1 - squashWeight δ t u.re) • (1 : ℍ[ℝ]) + squashWeight δ t u.re • u ≠ 0 := fun h => by
  have hu1 := eq_neg_one_of_combination hu le_rfl (h.trans (zero_smul ℝ _).symm)
  subst hu1
  rw [show squashWeight δ t (-1 : ℍ[ℝ]).re = 1 by
    simp [squashWeight, nearNegOne_of_le hδ (show (-1 : ℝ) ≤ -1 + δ / 2 by linarith)]] at h
  simp at h

theorem norm_squash (hδ : 0 < δ) (t : ℝ) {z : ℍ[ℝ]} (hz : z ≠ 0) : ‖squash δ t z‖ = 1 :=
  norm_unitize (squash_arg_ne_zero hδ t (norm_unitize hz))

theorem squash_zero {z : ℍ[ℝ]} (hz : z ≠ 0) : squash δ 0 z = unitize z := by
  simp [squash, squashWeight, unitize_of_norm_eq_one (norm_unitize hz)]

theorem squash_one_of_le (hδ : 0 < δ) {z : ℍ[ℝ]} (h : -1 + δ ≤ (unitize z).re) :
    squash δ 1 z = 1 := by
  simp [squash, squashWeight, nearNegOne_of_ge hδ h, unitize_of_norm_eq_one]

theorem squash_one_eq_self (hδ : 0 < δ) {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (h : u.re ≤ -1 + δ / 2) :
    squash δ 1 u = u := by
  simp [squash, squashWeight, unitize_of_norm_eq_one hu, nearNegOne_of_le hδ h]

theorem squash_one_eq_neg_one (hδ : 0 < δ) {u : ℍ[ℝ]} (hu : ‖u‖ = 1)
    (h : squash δ 1 u = -1) : u = -1 := by
  rw [squash, unitize_of_norm_eq_one hu, unitize] at h
  set v := (1 - squashWeight δ 1 u.re) • (1 : ℍ[ℝ]) + squashWeight δ 1 u.re • u with hv
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 (squash_arg_ne_zero hδ 1 hu)
  refine eq_neg_one_of_combination (c := squashWeight δ 1 u.re) hu
    (neg_nonpos.2 (norm_nonneg v)) ?_
  rw [← hv, neg_smul, ← smul_neg, ← h, smul_inv_smul₀ hne]

theorem contDiffAt_squash (hδ : 0 < δ) {p : ℝ × ℍ[ℝ]} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => squash δ q.1 q.2) p := by
  have hu : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => unitize q.2) p :=
    (contDiffAt_unitize hp).comp p contDiffAt_snd
  have hre : ContDiff ℝ ∞ (fun z : ℍ[ℝ] => z.re) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun z : ℍ[ℝ] => z.re
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).contDiff
  have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => squashWeight δ q.1 (unitize q.2).re) p := by
    have hn : ContDiff ℝ ∞ (nearNegOne δ) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (contDiffAt_const.sub contDiffAt_fst).add
      (contDiffAt_fst.mul (hn.contDiffAt.comp p (hre.contDiffAt.comp p hu)))
  exact (contDiffAt_unitize (squash_arg_ne_zero hδ p.1 (norm_unitize hp))).comp p
    (((contDiffAt_const.sub hw).smul contDiffAt_const).add (hw.smul hu))

end Canon.CassonHeegaard

end
