/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Strands

/-!
# A strand from a point of the bottom to a point of the top

The tangle of this file has one arc in the plane `y = 0` of a box of width `3` and height `1`:
it leaves the bottom point `a` vertically, moves sideways in the middle of the box and arrives
vertically at the top point `b`. For `a = b` it is a vertical segment. The end points of these
tangles are not the same, so that the family tells apart what a rescaling of the box and what
an isotopy with fixed end points can do.

## Main definitions

* `Tangle.slantedX`: the coordinate `x` along the strand.
* `Tangle.slantedStrand`: the tangle.

## Main statements

* `Tangle.deriv_slantedStrand_near_ends`: the strand is vertical near its end points.
* `Tangle.slantedX_affine`: an affine rescaling of `x` carries the strands to each other.
* `Tangle.contDiff_slantedStrand_arc`: the strand depends smoothly on its end points.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Tangle

/-- The coordinate `x` of a strand that runs from `a` to `b`: it is `a` up to the parameter
`1 / 4` and `b` from the parameter `3 / 4` on. -/
def slantedX (a b s : ℝ) : ℝ := a + (b - a) * Real.smoothTransition (2 * s - 1 / 2)

theorem slantedX_of_le (a b : ℝ) {s : ℝ} (hs : s ≤ 1 / 4) : slantedX a b s = a := by
  rw [slantedX, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem slantedX_of_ge (a b : ℝ) {s : ℝ} (hs : 3 / 4 ≤ s) : slantedX a b s = b := by
  rw [slantedX, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

theorem slantedX_self (a s : ℝ) : slantedX a a s = a := by
  rw [slantedX, sub_self, zero_mul, add_zero]

theorem slantedX_mem {a b l r : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) (s : ℝ) :
    slantedX a b s ∈ Ioo l r := by
  have := (convex_Ioo l r).add_smul_sub_mem ha hb
    ⟨Real.smoothTransition.nonneg (2 * s - 1 / 2), Real.smoothTransition.le_one _⟩
  rw [smul_eq_mul, mul_comm] at this
  exact this

/-- An affine map with positive slope carries the strand from `a` to `b` to the strand from the
image of `a` to the image of `b`. -/
theorem slantedX_affine (m c a b s : ℝ) :
    m * slantedX a b s + c = slantedX (m * a + c) (m * b + c) s := by
  simp only [slantedX]
  ring

theorem contDiff_slantedX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b σ : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun p => slantedX (a p) (b p) (σ p) :=
  ha.add ((hb.sub ha).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul hσ).sub contDiff_const)))

theorem deriv_slantedX_near_ends (a b : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 8) ∪ Icc (7 / 8) 1) : deriv (slantedX a b) s = 0 := by
  rcases hs with hs | hs
  · have hev : slantedX a b =ᶠ[𝓝 s] fun _ => a := by
      filter_upwards [Iio_mem_nhds (by linarith [hs.2] : s < 1 / 4)] with s' hs'
      exact slantedX_of_le a b (le_of_lt hs')
    rw [hev.deriv_eq, deriv_const]
  · have hev : slantedX a b =ᶠ[𝓝 s] fun _ => b := by
      filter_upwards [Ioi_mem_nhds (by linarith [hs.1] : 3 / 4 < s)] with s' hs'
      exact slantedX_of_ge a b (le_of_lt hs')
    rw [hev.deriv_eq, deriv_const]

/-- The velocity of the strand. -/
theorem hasDerivAt_slantedVec (a b s : ℝ) :
    HasDerivAt (fun s => (!₂[slantedX a b s, 0, s] : EuclideanSpace ℝ (Fin 3)))
      !₂[deriv (slantedX a b) s, 0, 1] s :=
  EuclideanSurface.hasDerivAt_vec3
    ((contDiff_slantedX (E := ℝ) contDiff_const contDiff_const contDiff_id).differentiable
      (by simp)).differentiableAt.hasDerivAt
    (hasDerivAt_const s (0 : ℝ)) (hasDerivAt_id s)

/-- The tangle of one strand, in the box of width `3` and height `1`, that runs in the plane
`y = 0` from the bottom point `a` to the top point `b` and is vertical near both. -/
def slantedStrand (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 3) (hb : b ∈ Ioo (0 : ℝ) 3) :
    Tangle (TangleSkeleton.permStrands (Equiv.refl (Fin 1))) where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  circ i := i.elim0
  arc _ s := !₂[slantedX a b s, 0, s]
  circ_contDiff i := i.elim0
  arc_contDiff _ :=
    contDiff_vec3 (contDiff_slantedX contDiff_const contDiff_const contDiff_id) contDiff_const
      contDiff_id
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s _ h := by
    rw [(hasDerivAt_slantedVec a b s).deriv] at h
    have h2 : (1 : ℝ) = 0 := by simpa using congrArg (· 2) h
    exact one_ne_zero h2
  injective := by
    rintro (⟨i, _⟩ | ⟨k, s⟩) (⟨i', _⟩ | ⟨l, t⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · change Fin 1 at k l
      have hst : (s : ℝ) = t := by simpa using congrArg (· 2) h
      rw [Subsingleton.elim k l, Subtype.ext hst]
  topX _ := b
  bottomX _ := a
  topX_strictMono i j hij := by
    change Fin 1 at i j
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  bottomX_strictMono i j hij := by
    change Fin 1 at i j
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  topX_mem _ := hb
  bottomX_mem _ := ha
  arc_end k e := by
    cases e
    · show !₂[slantedX a b 0, 0, 0] = !₂[a, 0, 0]
      rw [slantedX_of_le a b (by norm_num)]
    · show !₂[slantedX a b 1, 0, 1] = !₂[b, 0, 1]
      rw [slantedX_of_ge a b (by norm_num)]
  circ_mem i := i.elim0
  arc_mem _ s hs := ⟨slantedX_mem ha hb s, by norm_num, hs⟩

section Fields

variable {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3) (hb : b ∈ Ioo (0 : ℝ) 3)

theorem slantedStrand_arc (j : Fin 1) (s : ℝ) :
    (slantedStrand a b ha hb).arc j s = !₂[slantedX a b s, 0, s] :=
  rfl

theorem slantedStrand_width : (slantedStrand a b ha hb).width = 3 :=
  rfl

theorem slantedStrand_height : (slantedStrand a b ha hb).height = 1 :=
  rfl

theorem slantedStrand_topX (k : Fin 1) : (slantedStrand a b ha hb).topX k = b :=
  rfl

theorem slantedStrand_bottomX (k : Fin 1) : (slantedStrand a b ha hb).bottomX k = a :=
  rfl

/-- The strand is vertical near its end points: on the first and on the last eighth of the
strand the velocity has no component in the directions of `x` and `y`. -/
theorem deriv_slantedStrand_near_ends (j : Fin 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 8) ∪ Icc (7 / 8) 1) :
    deriv ((slantedStrand a b ha hb).arc j) s 0 = 0 ∧
      deriv ((slantedStrand a b ha hb).arc j) s 1 = 0 := by
  have hd : deriv ((slantedStrand a b ha hb).arc j) s = !₂[deriv (slantedX a b) s, 0, 1] :=
    (hasDerivAt_slantedVec a b s).deriv
  rw [hd, deriv_slantedX_near_ends a b hs]
  exact ⟨rfl, rfl⟩

end Fields

/-- The tangle depends on its end points only. -/
theorem slantedStrand_congr {a b a' b' : ℝ} (ha : a ∈ Ioo (0 : ℝ) 3) (hb : b ∈ Ioo (0 : ℝ) 3)
    (ha' : a' ∈ Ioo (0 : ℝ) 3) (hb' : b' ∈ Ioo (0 : ℝ) 3) (ea : a = a') (eb : b = b') :
    slantedStrand a b ha hb = slantedStrand a' b' ha' hb' := by
  subst ea eb
  rfl

/-- The strand depends smoothly on its end points. -/
theorem contDiff_slantedStrand_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b σ : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun p => (!₂[slantedX (a p) (b p) (σ p), 0, σ p] : EuclideanSpace ℝ (Fin 3)) :=
  contDiff_vec3 (contDiff_slantedX ha hb hσ) contDiff_const hσ

end Tangle
