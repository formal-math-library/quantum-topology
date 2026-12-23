import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.FibreShear
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Piecewise

/-!
# Shears of space along and across the levels

Shears of `ℝ³` in its first or second coordinate, with tapers that make them the identity far out,
and continuity of a vanishing multiple of a clamped quotient.

## Main definitions

* `Canon.SeifertHandle.alongShear`, `Canon.SeifertHandle.acrossShear`: the shears;
* `Canon.SeifertHandle.taper`: the taper round the strip of the walls.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SeifertHandle

/-- A number cut off to the unit interval. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min x 1)

theorem continuous_clampUnit : Continuous clampUnit := by unfold clampUnit; fun_prop

theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_left _ _

theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clampUnit_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : clampUnit x = x := by
  rw [clampUnit, min_eq_left h.2, max_eq_right h.1]

theorem clampUnit_of_nonpos {x : ℝ} (h : x ≤ 0) : clampUnit x = 0 := by
  rw [clampUnit, max_eq_left ((min_le_left _ _).trans h)]

theorem clampUnit_of_one_le {x : ℝ} (h : 1 ≤ x) : clampUnit x = 1 := by
  rw [clampUnit, min_eq_right h, max_eq_right zero_le_one]

theorem monotone_clampUnit : Monotone clampUnit := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

/-- A multiple of a clamped quotient is continuous when the multiplier vanishes with the
denominator. -/
theorem continuous_mul_clampUnit_div {X : Type*} [TopologicalSpace X] {d g a : X → ℝ}
    (hd : Continuous d) (hg : Continuous g) (ha : Continuous a) (h0 : ∀ x, g x = 0 → d x = 0) :
    Continuous fun x => d x * clampUnit (a x / g x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : g x = 0
  · rw [ContinuousAt, h0 x hx, zero_mul]
    refine squeeze_zero_norm (fun y => ?_) ((hd.norm.tendsto' x 0 (by simp [h0 x hx])))
    rw [norm_mul, Real.norm_of_nonneg (clampUnit_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (clampUnit_le_one _)
  · exact hd.continuousAt.mul
      (continuous_clampUnit.continuousAt.comp (ha.continuousAt.div hg.continuousAt hx))

/-- A continuous map of the line which fixes what is far out stays at bounded distance from the
identity. -/
theorem exists_bound_of_eq_self {f : ℝ → ℝ} (hf : Continuous f) (L : ℝ)
    (h : ∀ s, L ≤ |s| → f s = s) : ∃ C, ∀ s, |f s - s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -L) (b := L)).exists_bound_of_continuousOn
    (hf.sub continuous_id).continuousOn
  refine ⟨max C 0, fun s => ?_⟩
  rcases le_total L |s| with hs | hs
  · rw [h s hs, sub_self, abs_zero]; exact le_max_right _ _
  · exact (hC s (abs_le.1 hs)).trans (le_max_left _ _)

/-- Blending with the identity keeps a map of the line increasing. -/
theorem strictMono_blend {f : ℝ → ℝ} (hf : StrictMono f) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    StrictMono fun s => (1 - c) * s + c * f s := fun s t hst => by
  have h := hf hst
  rcases hc.1.eq_or_lt with rfl | hc0
  · simpa using hst
  · have := mul_lt_mul_of_pos_left h hc0
    show (1 - c) * s + c * f s < (1 - c) * t + c * f t
    nlinarith [hc.2]

/-- The taper: `1` on the strip of the walls, `0` away from it. -/
def taper (s τ : ℝ) : ℝ := max 0 (1 - max (-s) 0 - max (s - 1) 0 - |τ|)

theorem taper_mem (s τ : ℝ) : taper s τ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    linarith [le_max_right (-s) 0, le_max_right (s - 1) 0, abs_nonneg τ])⟩

theorem taper_of_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : taper s 0 = 1 := by
  rw [taper, max_eq_right (by linarith [h.1] : -s ≤ 0),
    max_eq_right (by linarith [h.2] : s - 1 ≤ 0)]
  simp

theorem taper_of_far {s τ : ℝ} (h : s ≤ -1 ∨ 2 ≤ s ∨ 1 ≤ |τ|) : taper s τ = 0 :=
  max_eq_left (by
    have := le_max_right (-s) 0
    have := le_max_left (-s) 0
    have := le_max_right (s - 1) 0
    have := le_max_left (s - 1) 0
    have := abs_nonneg τ
    rcases h with h | h | h <;> linarith)

/-- The shear of space in the first coordinate. -/
def alongShear (F : FibreShear (ℝ × ℝ)) : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
  (Homeomorph.prodComm _ _).trans (F.homeomorph.trans (Homeomorph.prodComm _ _))

theorem alongShear_apply (F : FibreShear (ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    alongShear F p = (F.toFun p.2 p.1, p.2) := rfl

/-- The coordinates reordered with the second one last. -/
def secondLast : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun p := ((p.1, p.2.2), p.2.1)
  invFun q := (q.1.1, q.2, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear of space in the second coordinate. -/
def acrossShear (F : FibreShear (ℝ × ℝ)) : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
  secondLast.trans (F.homeomorph.trans secondLast.symm)

theorem acrossShear_apply (F : FibreShear (ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    acrossShear F p = (p.1, F.toFun (p.1, p.2.2) p.2.1, p.2.2) := rfl

end Canon.SeifertHandle

end
