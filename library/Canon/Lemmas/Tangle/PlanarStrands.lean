/-
Descending strands in the plane `y = 0`: the tangle of a family of position functions, its two
halves, the product of the halves, and three strands two of which move one after the other.
-/
import Canon.Lemmas.Tangle.StringProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Descending strands in the plane `y = 0`

A family of smooth functions `x i` whose values at each time of `[0, 1]` are increasing in `i`
and lie strictly between `0` and `1` gives a tangle in the box of unit width: its `i`-th strand
stays in the plane `y = 0`, descends at constant speed from the top to the bottom of the box and
has the first coordinate `x i t` at the time `t`.  Such a tangle is the product of its upper half
and its lower half, which are tangles of the same kind.

## Main definitions

* `TangleB.IsStrandPositions`: the conditions on the functions `x i`.
* `TangleB.planarStrands`: the tangle of the descending strands with the positions `x i`.
* `TangleB.shearPosition`: three positions; the first one moves towards the second during the
  first half of the time, the third one moves away from the second during the second half.

## Main results

* `TangleB.isProduct_planarStrands`: the tangle of height `2 h` with the positions `x i` is the
  product of the tangles of height `h` with the positions `x i (t / 2)` and `x i ((t + 1) / 2)`.
* `TangleB.isStrandPositions_shearPosition`: the three positions of `TangleB.shearPosition` give
  a tangle.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {n : ℕ}

/-- The strand in the plane `y = 0` that descends at constant speed through the height `h`
while its first coordinate follows the function `x`. -/
def planarStrand (h : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (x t, 0, h * (1 - t))

/-- The velocity of a descending strand in the plane `y = 0`. -/
theorem planarStrand_hasDerivAt (h : ℝ) {x : ℝ → ℝ} {x' t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (planarStrand h x) (x', 0, -h) t := by
  have h3 : HasDerivAt (fun t : ℝ => h * (1 - t)) (-h) t :=
    (((hasDerivAt_id' t).const_sub 1).const_mul h).congr_deriv (by ring)
  exact hx.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk h3)

/-- The functions `x i` are the positions of `n` descending strands in the plane `y = 0` of the
box of unit width: they are smooth, and at each time of `[0, 1]` their values are increasing in
`i` and lie strictly between `0` and `1`. -/
structure IsStrandPositions (x : Fin n → ℝ → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (x i)
  strictMono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun i => x i t
  mem_Ioo : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, x i t ∈ Ioo (0 : ℝ) 1

namespace IsStrandPositions

variable {x : Fin n → ℝ → ℝ}

/-- The positions are differentiable. -/
theorem hasDerivAt (hx : IsStrandPositions x) (i : Fin n) (t : ℝ) :
    HasDerivAt (x i) (deriv (x i) t) t :=
  ((hx.contDiff i).differentiable (by simp) t).hasDerivAt

/-- The positions during the first half of the time, at half speed. -/
theorem upper (hx : IsStrandPositions x) : IsStrandPositions fun i t => x i (t / 2) where
  contDiff i := (hx.contDiff i).comp (contDiff_id.div_const 2)
  strictMono t ht := hx.strictMono (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  mem_Ioo i t ht := hx.mem_Ioo i (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The positions during the second half of the time, at half speed. -/
theorem lower (hx : IsStrandPositions x) : IsStrandPositions fun i t => x i ((t + 1) / 2) where
  contDiff i := (hx.contDiff i).comp ((contDiff_id.add contDiff_const).div_const 2)
  strictMono t ht := hx.strictMono ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  mem_Ioo i t ht := hx.mem_Ioo i ((t + 1) / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩

end IsStrandPositions

/-- The tangle in the box of unit width and height `h` whose `i`-th strand descends in the plane
`y = 0` at constant speed, with the first coordinate `x i t` at the time `t`. -/
def planarStrands (h : ℝ) (hh : 0 < h) (x : Fin n → ℝ → ℝ) (hx : IsStrandPositions x) :
    TangleB n 0 :=
  ofStrands 1 h one_pos hh (fun i => planarStrand h (x i))
    (fun i => (hx.contDiff i).prodMk (contDiff_const.prodMk
      (contDiff_const.mul (contDiff_const.sub contDiff_id))))
    (fun i t _ => by
      rw [(planarStrand_hasDerivAt h (hx.hasDerivAt i t)).deriv]
      intro h0
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
      simp only [Prod.snd_zero, neg_eq_zero] at h1
      exact hh.ne' h1)
    (fun i i' t ht t' _ hst => by
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hst
      simp only [planarStrand] at hz
      have htt : t = t' := by
        have := mul_left_cancel₀ hh.ne' hz
        linarith
      subst htt
      have hxx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hst
      exact ⟨(hx.strictMono t ht).injective hxx, rfl⟩)
    (fun i t ht => by
      have h1 := hx.mem_Ioo i t ⟨ht.1.le, ht.2.le⟩
      refine ⟨h1.1, h1.2, ?_, ?_, ?_, ?_⟩
      · change (-1 : ℝ) < 0
        norm_num
      · change (0 : ℝ) < 1
        norm_num
      · exact mul_pos hh (by linarith [ht.2])
      · change h * (1 - t) < h
        nlinarith [ht.1])
    (fun i => by
      have h1 := hx.mem_Ioo i 0 ⟨le_rfl, zero_le_one⟩
      exact ⟨h1.1, h1.2, rfl, Or.inr (by simp [planarStrand])⟩)
    (fun i => by
      have h1 := hx.mem_Ioo i 1 ⟨zero_le_one, le_rfl⟩
      exact ⟨h1.1, h1.2, rfl, Or.inl (by simp [planarStrand])⟩)

variable (h : ℝ) (hh : 0 < h) {x : Fin n → ℝ → ℝ} (hx : IsStrandPositions x)

/-- The box of `TangleB.planarStrands` has the given height. -/
@[simp] theorem planarStrands_height : (planarStrands h hh x hx).height = h := rfl

/-- The arcs of `TangleB.planarStrands`. -/
theorem planarStrands_arc (i : Fin n) (t : ℝ) :
    (planarStrands h hh x hx).arc i t = (x i t, 0, h * (1 - t)) := rfl

/-- The velocities of the arcs of `TangleB.planarStrands`. -/
theorem deriv_planarStrands_arc (i : Fin n) (t : ℝ) :
    deriv ((planarStrands h hh x hx).arc i) t = (deriv (x i) t, 0, -h) :=
  (planarStrand_hasDerivAt h (hx.hasDerivAt i t)).deriv

/-- **A tangle of descending strands is the product of its halves.**  The strands with the
positions `x i` that descend through the height `2 h` are a product of the strands with the
positions of the first half of the time and the strands with the positions of the second half,
each descending through the height `h`. -/
theorem isProduct_planarStrands :
    IsProduct (planarStrands h hh (fun i t => x i (t / 2)) hx.upper)
      (planarStrands h hh (fun i t => x i ((t + 1) / 2)) hx.lower)
      (planarStrands (2 * h) (mul_pos two_pos hh) x hx) := by
  have hu : ∀ i, deriv (fun t => x i (t / 2)) 1 = deriv (x i) (1 / 2) * (1 / 2) := fun i => by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 1 := (hasDerivAt_id' (1 : ℝ)).div_const 2
    exact (HasDerivAt.comp (1 : ℝ) (hx.hasDerivAt i (1 / 2)) h1).deriv
  have hl : ∀ i, deriv (fun t => x i ((t + 1) / 2)) 0 = deriv (x i) (1 / 2) * (1 / 2) :=
    fun i => by
      have h1 : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).add_const 1).div_const 2
      have h2 : HasDerivAt (x i) (deriv (x i) (1 / 2)) ((0 + 1) / 2) := by
        rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num]
        exact hx.hasDerivAt i (1 / 2)
      exact (HasDerivAt.comp (0 : ℝ) h2 h1).deriv
  refine ⟨rfl, rfl, two_mul h, fun p v => ?_, ?_⟩
  · rw [mem_orientedCarrier_face_iff _ (Or.inl rfl), mem_orientedCarrier_face_iff _ (Or.inr rfl)]
    simp only [planarStrands_arc, deriv_planarStrands_arc, planarStrands_height]
    constructor
    · rintro ⟨i, t, rfl | rfl, e, k, hk, rfl⟩
      · have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
        simp only [sub_zero, mul_one] at hz
        exact absurd hz hh.ne'
      · have hp := congrArg (fun q : ℝ × ℝ × ℝ => q.1) e
        simp only at hp
        refine ⟨i, 0, Or.inl rfl, ?_, k, hk, ?_⟩
        · rw [← hp]
          norm_num
        · rw [hu, hl]
    · rintro ⟨i, t, rfl | rfl, e, k, hk, rfl⟩
      · have hp := congrArg (fun q : ℝ × ℝ × ℝ => q.1) e
        simp only at hp
        refine ⟨i, 1, Or.inr rfl, ?_, k, hk, ?_⟩
        · rw [← hp]
          norm_num
        · rw [hu, hl]
      · have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
        simp only [sub_self, mul_zero] at hz
        exact absurd hz hh.ne
  · rw [orientedCarrier_eq_iUnion_arc, orientedCarrier_eq_iUnion_arc,
      orientedCarrier_eq_iUnion_arc, image_iUnion, ← iUnion_union_distrib]
    refine iUnion_congr fun i => ?_
    refine curveRays_Icc_of_double (0, 0, h) (fun t => ?_) (fun t => ?_)
    · simp only [planarStrands_arc, Prod.mk_add_mk, add_zero]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change x i t = x i (2 * t / 2)
        rw [mul_div_cancel_left₀ t two_ne_zero]
      · change 2 * h * (1 - t) = h * (1 - 2 * t) + h
        ring
    · simp only [planarStrands_arc]
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · change x i t = x i ((2 * t - 1 + 1) / 2)
        rw [sub_add_cancel, mul_div_cancel_left₀ t two_ne_zero]
      · change 2 * h * (1 - t) = h * (1 - (2 * t - 1))
        ring

/-! ### Three strands that move one after the other -/

/-- The positions of three strands: the first moves from `1/8` to `1/4`, towards the second,
during the first half of the time; the second stays at `1/2`; the third moves from `5/8` to
`3/4`, away from the second, during the second half of the time. -/
noncomputable def shearPosition : Fin 3 → ℝ → ℝ :=
  ![fun t => 1 / 8 + Real.smoothTransition (2 * t) / 8, fun _ => 1 / 2,
    fun t => 5 / 8 + Real.smoothTransition (2 * t - 1) / 8]

/-- The first position of `TangleB.shearPosition`. -/
theorem shearPosition_zero (t : ℝ) :
    shearPosition 0 t = 1 / 8 + Real.smoothTransition (2 * t) / 8 := rfl

/-- The second position of `TangleB.shearPosition`. -/
theorem shearPosition_one (t : ℝ) : shearPosition 1 t = 1 / 2 := rfl

/-- The third position of `TangleB.shearPosition`. -/
theorem shearPosition_two (t : ℝ) :
    shearPosition 2 t = 5 / 8 + Real.smoothTransition (2 * t - 1) / 8 := rfl

/-- The three positions of `TangleB.shearPosition` are the positions of three descending
strands. -/
theorem isStrandPositions_shearPosition : IsStrandPositions shearPosition where
  contDiff i := by
    have h0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    fin_cases i
    · exact contDiff_const.add ((h0.comp (contDiff_const.mul contDiff_id)).div_const 8)
    · exact contDiff_const
    · exact contDiff_const.add
        ((h0.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const 8)
  strictMono t _ := by
    have h0 := Real.smoothTransition.nonneg (2 * t)
    have h1 := Real.smoothTransition.le_one (2 * t)
    have h2 := Real.smoothTransition.nonneg (2 * t - 1)
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · change 1 / 8 + Real.smoothTransition (2 * t) / 8 < 1 / 2
      linarith
    · change (1 / 2 : ℝ) < 5 / 8 + Real.smoothTransition (2 * t - 1) / 8
      linarith
  mem_Ioo i t _ := by
    have h0 := Real.smoothTransition.nonneg (2 * t)
    have h1 := Real.smoothTransition.le_one (2 * t)
    have h2 := Real.smoothTransition.nonneg (2 * t - 1)
    have h3 := Real.smoothTransition.le_one (2 * t - 1)
    fin_cases i
    · change 0 < 1 / 8 + Real.smoothTransition (2 * t) / 8 ∧
        1 / 8 + Real.smoothTransition (2 * t) / 8 < 1
      constructor <;> linarith
    · change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      constructor <;> norm_num
    · change 0 < 5 / 8 + Real.smoothTransition (2 * t - 1) / 8 ∧
        5 / 8 + Real.smoothTransition (2 * t - 1) / 8 < 1
      constructor <;> linarith

/-- The derivative of the smooth transition function vanishes on the half line where the
function is zero. -/
theorem hasDerivAt_smoothTransition_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    HasDerivAt Real.smoothTransition 0 y := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have h0 : HasDerivWithinAt Real.smoothTransition 0 (Iic y) y :=
    (hasDerivWithinAt_const y (Iic y) (0 : ℝ)).congr
      (fun z hz => Real.smoothTransition.zero_of_nonpos (le_trans hz hy))
      (Real.smoothTransition.zero_of_nonpos hy)
  rwa [(uniqueDiffWithinAt_Iic y).eq_deriv _ hd.hasDerivWithinAt h0] at hd

/-- The derivative of the smooth transition function vanishes on the half line where the
function is one. -/
theorem hasDerivAt_smoothTransition_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt Real.smoothTransition 0 y := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have h0 : HasDerivWithinAt Real.smoothTransition 0 (Ici y) y :=
    (hasDerivWithinAt_const y (Ici y) (1 : ℝ)).congr
      (fun z hz => Real.smoothTransition.one_of_one_le (le_trans hy hz))
      (Real.smoothTransition.one_of_one_le hy)
  rwa [(uniqueDiffWithinAt_Ici y).eq_deriv _ hd.hasDerivWithinAt h0] at hd

/-- The first strand of `TangleB.shearPosition` stands still during the second half of the
time. -/
theorem deriv_shearPosition_zero {s : ℝ} (hs : 1 / 2 ≤ s) : deriv (shearPosition 0) s = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul 2
  have h2 : HasDerivAt Real.smoothTransition 0 (2 * s) :=
    hasDerivAt_smoothTransition_of_one_le (by linarith)
  have h3 : HasDerivAt (fun t : ℝ => 1 / 8 + Real.smoothTransition (2 * t) / 8) (0 * 2 / 8) s :=
    ((h2.comp s h1).div_const 8).const_add (1 / 8)
  exact h3.deriv.trans (by norm_num)

/-- The second strand of `TangleB.shearPosition` stands still. -/
theorem deriv_shearPosition_one (s : ℝ) : deriv (shearPosition 1) s = 0 :=
  (hasDerivAt_const s (1 / 2 : ℝ)).deriv

/-- The third strand of `TangleB.shearPosition` stands still during the first half of the
time. -/
theorem deriv_shearPosition_two {s : ℝ} (hs : s ≤ 1 / 2) : deriv (shearPosition 2) s = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 s := by
    simpa using ((hasDerivAt_id' s).const_mul 2).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition 0 (2 * s - 1) :=
    hasDerivAt_smoothTransition_of_nonpos (by linarith)
  have h3 : HasDerivAt (fun t : ℝ => 5 / 8 + Real.smoothTransition (2 * t - 1) / 8)
      (0 * 2 / 8) s :=
    ((h2.comp s h1).div_const 8).const_add (5 / 8)
  exact h3.deriv.trans (by norm_num)

/-- Three descending strands in the plane `y = 0`, in the box of unit width and height `2 h`:
in the upper half of the box the first strand moves towards the second, in the lower half the
third strand moves away from the second. -/
noncomputable def shearStrands (h : ℝ) (hh : 0 < h) : TangleB 3 0 :=
  planarStrands (2 * h) (mul_pos two_pos hh) shearPosition isStrandPositions_shearPosition

/-- The upper half of `TangleB.shearStrands`, a tangle of height `h`: the first strand moves
towards the second, the third stands still. -/
noncomputable def shearUpper (h : ℝ) (hh : 0 < h) : TangleB 3 0 :=
  planarStrands h hh (fun i t => shearPosition i (t / 2)) isStrandPositions_shearPosition.upper

/-- The lower half of `TangleB.shearStrands`, a tangle of height `h`: the first strand stands
still, the third moves away from the second. -/
noncomputable def shearLower (h : ℝ) (hh : 0 < h) : TangleB 3 0 :=
  planarStrands h hh (fun i t => shearPosition i ((t + 1) / 2))
    isStrandPositions_shearPosition.lower

/-- The three strands of `TangleB.shearStrands` are the product of their upper half and their
lower half. -/
theorem isProduct_shearStrands (h : ℝ) (hh : 0 < h) :
    IsProduct (shearUpper h hh) (shearLower h hh) (shearStrands h hh) :=
  isProduct_planarStrands h hh isStrandPositions_shearPosition

end TangleB
