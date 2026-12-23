import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BottomSlide

/-!
# Shears that straighten the sides of the model knot

Between the top and the bottom arc the model knot is a fixed point and a point that moves round
the torus. Shears of the two angles carry the start of the moving point along with it and fix the
other point, so in the sheared coordinates both sides are vertical, and a closed curve that moves there
off their two vertical lines moves by an isotopy beside every link above it.

## Main definitions

* `Canon.PretzelTwoThree.levelShear`
* `Canon.PretzelTwoThree.straightPoint`
* `Canon.PretzelTwoThree.IsStraightKnot`
* `Canon.PretzelTwoThree.IsStraightBand`

## Main results

* `Canon.PretzelTwoThree.isIsotopic_union_straightFamily`
* `Canon.PretzelTwoThree.levelShear_top`
* `Canon.PretzelTwoThree.levelShear_bottom`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

/-- One at the angle `1/4` and zero at the angle `3/4`. -/
def shortBump (w : ℝ) : ℝ := step (-1 / 2) (1 / 2) (sin (2 * π * w))

/-- One at the angle `3/4` and zero at the angle `1/4`. -/
def longBump (u : ℝ) : ℝ := step (-1 / 2) (1 / 2) (-sin (2 * π * u))

/-- A shear along the inner circle, by `a` at the angle `1/4` around it. -/
def alongShear (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 + a * shortBump x.2, x.2)

/-- A shear around the inner circle, by `b` at the angle `3/4` along it. -/
def aroundShear (b : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1, x.2 + b * longBump x.1)

/-- The shears that carry the starting point of the moving side to its place at the time `θ`. -/
def levelShear (n : ℤ) (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  aroundShear (step (34 / 100) (37 / 100) θ) (alongShear (n * step (30 / 100) (33 / 100) θ)
    (aroundShear (step (26 / 100) (29 / 100) θ) (alongShear (step (22 / 100) (25 / 100) θ) x)))

/-- The shears in the opposite direction and order. -/
def levelShearInv (n : ℤ) (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  alongShear (-step (22 / 100) (25 / 100) θ) (aroundShear (-step (26 / 100) (29 / 100) θ)
    (alongShear (-(n * step (30 / 100) (33 / 100) θ))
      (aroundShear (-step (34 / 100) (37 / 100) θ) x)))

variable {n : ℤ}

lemma shortBump_add_int (w : ℝ) (l : ℤ) : shortBump (w + l) = shortBump w := by
  rw [shortBump, mul_add, mul_comm (2 * π) (l : ℝ), sin_add_int_mul_two_pi, ← shortBump]

lemma longBump_add_int (u : ℝ) (k : ℤ) : longBump (u + k) = longBump u := by
  rw [longBump, mul_add, mul_comm (2 * π) (k : ℝ), sin_add_int_mul_two_pi, ← longBump]

lemma contDiff_shortBump : ContDiff ℝ ∞ shortBump :=
  (contDiff_step _ _).comp (contDiff_sin.comp (contDiff_const.mul contDiff_id))

lemma contDiff_longBump : ContDiff ℝ ∞ longBump :=
  (contDiff_step _ _).comp (contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg

lemma shortBump_quarter : shortBump (1 / 4) = 1 := by
  rw [shortBump, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two,
    step_of_ge (by norm_num) (by norm_num)]

lemma shortBump_three_quarters : shortBump (3 / 4) = 0 := by
  rw [shortBump, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two,
    step_of_le (by norm_num) (by norm_num)]

lemma longBump_three_quarters : longBump (3 / 4) = 1 := by
  rw [longBump, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two,
    step_of_ge (by norm_num) (by norm_num)]

lemma longBump_quarter : longBump (1 / 4) = 0 := by
  rw [longBump, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two,
    step_of_le (by norm_num) (by norm_num)]

lemma alongShear_add_int (a : ℝ) (x : ℝ × ℝ) (k l : ℤ) :
    alongShear a (x + ((k : ℝ), (l : ℝ))) = alongShear a x + ((k : ℝ), (l : ℝ)) := by
  simp [alongShear, shortBump_add_int, add_right_comm]

lemma aroundShear_add_int (b : ℝ) (x : ℝ × ℝ) (k l : ℤ) :
    aroundShear b (x + ((k : ℝ), (l : ℝ))) = aroundShear b x + ((k : ℝ), (l : ℝ)) := by
  simp [aroundShear, longBump_add_int, add_right_comm]

lemma levelShear_add_int (θ : ℝ) (x : ℝ × ℝ) (k l : ℤ) :
    levelShear n θ (x + ((k : ℝ), (l : ℝ))) = levelShear n θ x + ((k : ℝ), (l : ℝ)) := by
  simp only [levelShear, alongShear_add_int, aroundShear_add_int]

lemma levelShearInv_add_int (θ : ℝ) (x : ℝ × ℝ) (k l : ℤ) :
    levelShearInv n θ (x + ((k : ℝ), (l : ℝ))) = levelShearInv n θ x + ((k : ℝ), (l : ℝ)) := by
  simp only [levelShearInv, alongShear_add_int, aroundShear_add_int]

lemma levelShearInv_levelShear (θ : ℝ) (x : ℝ × ℝ) :
    levelShearInv n θ (levelShear n θ x) = x := by
  simp [levelShearInv, levelShear, alongShear, aroundShear]

lemma contDiff_levelShear : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => levelShear n p.1 p.2 := by
  have h : ∀ {a : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ f →
      (ContDiff ℝ ∞ fun p => alongShear (a p) (f p)) ∧
        ContDiff ℝ ∞ fun p => aroundShear (a p) (f p) := fun ha hf =>
    ⟨(hf.fst.add (ha.mul (contDiff_shortBump.comp hf.snd))).prodMk hf.snd,
      hf.fst.prodMk (hf.snd.add (ha.mul (contDiff_longBump.comp hf.fst)))⟩
  have hs : ∀ a b : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => step a b p.1 := fun a b =>
    (contDiff_step a b).comp contDiff_fst
  exact (h (hs _ _) (h (contDiff_const.mul (hs _ _)) (h (hs _ _)
    (h (hs _ _) contDiff_snd).1).2).1).2

lemma contDiff_levelShearInv (θ : ℝ) : ContDiff ℝ ∞ (levelShearInv n θ) := by
  have h : ∀ (a : ℝ) {f : ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ f →
      (ContDiff ℝ ∞ fun p => alongShear a (f p)) ∧
        ContDiff ℝ ∞ fun p => aroundShear a (f p) := fun a f hf =>
    ⟨(hf.fst.add (contDiff_const.mul (contDiff_shortBump.comp hf.snd))).prodMk hf.snd,
      hf.fst.prodMk (hf.snd.add (contDiff_const.mul (contDiff_longBump.comp hf.fst)))⟩
  exact (h _ (h _ (h _ (h _ contDiff_id).2).1).2).1

/-- On the top levels nothing is sheared. -/
theorem levelShear_top {θ : ℝ} (h : θ ≤ 22 / 100) (x : ℝ × ℝ) : levelShear n θ x = x := by
  simp [levelShear, alongShear, aroundShear, step_of_le (a := 22 / 100) (b := 25 / 100)
    (by norm_num) h, step_of_le (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith : θ ≤ _),
    step_of_le (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith : θ ≤ _),
    step_of_le (a := 34 / 100) (b := 37 / 100) (by norm_num) (by linarith : θ ≤ _)]

/-- At the bottom the shears are those by whole turns. -/
theorem levelShear_bottom {θ : ℝ} (h : 37 / 100 ≤ θ) (x : ℝ × ℝ) :
    levelShear n θ x = aroundShear 1 (alongShear n (aroundShear 1 (alongShear 1 x))) := by
  simp [levelShear, step_of_ge (a := 22 / 100) (b := 25 / 100) (by norm_num)
      (by linarith : _ ≤ θ),
    step_of_ge (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith : _ ≤ θ),
    step_of_ge (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith : _ ≤ θ),
    step_of_ge (a := 34 / 100) (b := 37 / 100) (by norm_num) h]

/-- The fixed side stays. -/
lemma levelShear_fixed (θ : ℝ) : levelShear n θ (1 / 4, 3 / 4) = (1 / 4, 3 / 4) := by
  have h1 := shortBump_three_quarters
  have h2 := longBump_quarter
  simp only [levelShear, alongShear, aroundShear, h1, h2, mul_zero, add_zero]

lemma chordShift_knotRadius {θ : ℝ} (h : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    chordShift (knotRadius θ) = 1 / 4 := by
  refine chordShift_of_ge ?_
  have e : 2 / π * (π * θ) = 2 * θ := by field_simp
  have := Real.mul_le_sin (mul_nonneg pi_pos.le (by linarith [h.1] : (0 : ℝ) ≤ θ))
    (by nlinarith [pi_pos, h.2] : π * θ ≤ π / 2)
  rw [e] at this
  rw [knotRadius]
  linarith [h.1]

/-- The moving side is the image of its start. -/
lemma levelShear_moving {θ : ℝ} (h : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    levelShear n θ (3 / 4, 1 / 4) = (longAngle n θ, shortAngle θ) := by
  have c0 : capShare θ = 0 := step_of_le (by norm_num) h.2
  have hb : ∀ l : ℤ, shortBump (1 / 4 + l) = 1 := fun l => by
    rw [shortBump_add_int, shortBump_quarter]
  have hu : ∀ k : ℤ, longBump (3 / 4 + k) = 1 := fun k => by
    rw [longBump_add_int, longBump_three_quarters]
  have hU : longAngle n θ = 3 / 4 + step (22 / 100) (25 / 100) θ +
      n * step (30 / 100) (33 / 100) θ := by
    rw [longAngle, chordShift_knotRadius h, c0]; ring
  have hW : shortAngle θ = 1 / 4 + step (26 / 100) (29 / 100) θ + step (34 / 100) (37 / 100) θ := by
    rw [shortAngle, c0]; ring
  simp only [levelShear, alongShear, aroundShear, shortBump_quarter, mul_one, hU, hW]
  rcases le_or_gt θ (26 / 100) with a | a
  · simp [step_of_le (a := 26 / 100) (b := 29 / 100) (by norm_num) a,
      step_of_le (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith : θ ≤ _),
      step_of_le (a := 34 / 100) (b := 37 / 100) (by norm_num) (by linarith : θ ≤ _)]
  rw [step_of_ge (a := 22 / 100) (b := 25 / 100) (by norm_num) (by linarith)]
  have e := hu 1
  rw [Int.cast_one] at e
  rw [e, mul_one]
  rcases le_or_gt θ (30 / 100) with b | b
  · simp [step_of_le (a := 30 / 100) (b := 33 / 100) (by norm_num) b,
      step_of_le (a := 34 / 100) (b := 37 / 100) (by norm_num) (by linarith : θ ≤ _)]
  rw [step_of_ge (a := 26 / 100) (b := 29 / 100) (by norm_num) (by linarith)]
  have e' := hb 1
  rw [Int.cast_one] at e'
  rw [e', mul_one]
  rcases le_or_gt θ (34 / 100) with c | c
  · simp [step_of_le (a := 34 / 100) (b := 37 / 100) (by norm_num) c]
  rw [step_of_ge (a := 30 / 100) (b := 33 / 100) (by norm_num) (by linarith), mul_one]
  have e'' := hu (1 + n)
  push_cast at e''
  rw [show (3 : ℝ) / 4 + 1 + n = 3 / 4 + (1 + n) by ring, e'', mul_one]

/-- The point at the sheared angles on the level of the time: in these coordinates the two sides
are vertical. -/
def straightPoint (n : ℤ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  torusPoint ((levelShear n x.2.2 (x.1, x.2.1)).1, (levelShear n x.2.2 (x.1, x.2.1)).2,
    knotRadius x.2.2)

/-- The derivative of the point in the time. -/
def straightField (n : ℤ) (x : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (straightPoint n) x (0, 0, 1)

lemma knotRadius_mem_Ioo {θ : ℝ} (h : θ ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    0 < knotRadius θ ∧ knotRadius θ < 1 :=
  ⟨mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (by linarith [h.1]))
      (mul_lt_of_lt_one_right pi_pos (by linarith [h.2]))),
    (le_abs_self _).trans_lt ((abs_knotRadius_le θ).trans_lt (by norm_num))⟩

/-- The coordinates over the tori of the straight coordinates. -/
def straightCoords (n : ℤ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((levelShear n x.2.2 (x.1, x.2.1)).1, (levelShear n x.2.2 (x.1, x.2.1)).2, knotRadius x.2.2)

lemma contDiff_straightCoords : ContDiff ℝ ∞ (straightCoords n) := by
  have hS := contDiff_levelShear (n := n) |>.comp
    ((contDiff_snd.comp contDiff_snd).prodMk (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
  exact hS.fst.prodMk (hS.snd.prodMk (contDiff_knotRadius.comp (contDiff_snd.comp contDiff_snd)))

lemma contDiff_straightPoint : ContDiff ℝ ∞ (straightPoint n) :=
  contDiff_iff_contDiffAt.2 fun _ => (contDiffAt_torusPoint (knotRadius_sq_lt_one _)).comp
    (f := straightCoords n) _ (contDiff_straightCoords (n := n)).contDiffAt

lemma straightPoint_add_int (x : ℝ × ℝ × ℝ) (k l : ℤ) :
    straightPoint n (x + ((k : ℝ), (l : ℝ), 0)) = straightPoint n x := by
  have e : ((x + ((k : ℝ), (l : ℝ), (0 : ℝ))).1, (x + ((k : ℝ), (l : ℝ), (0 : ℝ))).2.1) =
      (x.1, x.2.1) + ((k : ℝ), (l : ℝ)) := rfl
  show torusPoint _ = torusPoint (straightCoords n x)
  rw [← torusPoint_add_int (straightCoords n x) k l, e, levelShear_add_int]
  simp [straightCoords]

lemma straightField_add_int (x : ℝ × ℝ × ℝ) (k l : ℤ) :
    straightField n (x + ((k : ℝ), (l : ℝ), 0)) = straightField n x := by
  show fderiv ℝ (straightPoint n) _ _ = fderiv ℝ (straightPoint n) x _
  rw [← fderiv_comp_add_right ((k : ℝ), (l : ℝ), (0 : ℝ))]
  simp only [straightPoint_add_int]

/-- Equal points have equal times and angles equal modulo one. -/
theorem eq_of_straightPoint_eq {x y : ℝ × ℝ × ℝ} (hx : x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20))
    (hy : y.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) (h : straightPoint n x = straightPoint n y) :
    x.2.2 = y.2.2 ∧ ∃ k l : ℤ, x.1 = y.1 + k ∧ x.2.1 = y.2.1 + l := by
  obtain ⟨hr, ⟨k, hk⟩, l, hl⟩ := eq_of_torusPoint_eq (knotRadius_mem_Ioo hx).1
    (knotRadius_mem_Ioo hx).2 (knotRadius_mem_Ioo hy).1 (knotRadius_mem_Ioo hy).2 h
  have hs : sin (π * x.2.2) = sin (π * y.2.2) := by simpa [knotRadius] using hr
  have hθ : x.2.2 = y.2.2 := mul_left_cancel₀ pi_pos.ne' (strictMonoOn_sin.injOn
    ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩
    ⟨by nlinarith [pi_pos, hy.1], by nlinarith [pi_pos, hy.2]⟩ hs)
  refine ⟨hθ, k, l, ?_⟩
  have e : levelShear n x.2.2 (x.1, x.2.1) =
      levelShear n x.2.2 (y.1, y.2.1) + ((k : ℝ), (l : ℝ)) :=
    Prod.ext (hk.trans (by simp [hθ])) (hl.trans (by simp [hθ]))
  have e' := congrArg (levelShearInv n x.2.2) e
  rw [levelShearInv_levelShear, levelShearInv_add_int, levelShearInv_levelShear] at e'
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at e'
  exact e'

/-- The derivative of the point kills no vector. -/
lemma fderiv_straightPoint_eq_zero {x v : ℝ × ℝ × ℝ} (hx : x.2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20))
    (h : fderiv ℝ (straightPoint n) x v = 0) : v = 0 := by
  have hc := ((contDiff_straightCoords (n := n)).differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (straightPoint n) _ x :=
    ((contDiffAt_torusPoint (knotRadius_sq_lt_one x.2.2)).differentiableAt
      (by simp)).hasFDerivAt.comp (f := straightCoords n) x hc
  rw [hd.fderiv] at h
  have h0 := fderiv_torusPoint_eq_zero (knotRadius_mem_Ioo hx).1 (knotRadius_mem_Ioo hx).2 h
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hl : HasDerivAt (fun s : ℝ => straightCoords n (x + s • v)) 0 0 :=
    (hc.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).congr_deriv h0
  have ht : HasDerivAt (fun s : ℝ => x.2.2 + s * v.2.2) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add x.2.2
  have hR : HasDerivAt (fun s : ℝ => knotRadius (x.2.2 + s * v.2.2)) _ 0 :=
    (hasDerivAt_knotRadius x.2.2).comp_of_eq (h₂ := knotRadius) (0 : ℝ) ht (by simp)
  have hR0 : HasDerivAt (fun s : ℝ => knotRadius (x.2.2 + s * v.2.2)) 0 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have hcos : 0 < cos (π * x.2.2) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩
  have v2 : v.2.2 = 0 := (mul_eq_zero.1 (hR.unique hR0)).resolve_left
    (mul_ne_zero (by norm_num) (mul_ne_zero hcos.ne' pi_ne_zero))
  have hS : HasDerivAt (fun s : ℝ => levelShear n x.2.2 ((x.1, x.2.1) + s • (v.1, v.2.1))) 0 0 := by
    have := (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [map_zero] at this
    refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [straightCoords, v2]
  have hl2 : HasDerivAt (fun s : ℝ => (x.1, x.2.1) + s • (v.1, v.2.1)) (v.1, v.2.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v.1, v.2.1)).const_add (x.1, x.2.1)
  have hi := (((contDiff_levelShearInv (n := n) x.2.2).differentiable (by simp))
    (levelShear n x.2.2 ((x.1, x.2.1) + (0 : ℝ) • (v.1, v.2.1)))).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hS
  rw [map_zero] at hi
  have hv : (v.1, v.2.1) = ((0 : ℝ), (0 : ℝ)) := hl2.unique (hi.congr_of_eventuallyEq
    (.of_forall fun s => (levelShearInv_levelShear x.2.2 _).symm))
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hv
  exact Prod.ext h1 (Prod.ext h2 v2)

/-- A closed curve in straight coordinates: its times lie between the top and the bottom, it is
injective modulo the periods of the angles, and its angles move at all times. -/
structure IsStraightKnot (c : ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ c
  time_mem : ∀ t, (c t).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)
  periodic : ∀ t, ∃ k l : ℤ, c (t + 1) = c t + ((k : ℝ), (l : ℝ), 0)
  injective : ∀ s t, (∃ k l : ℤ, c s = c t + ((k : ℝ), (l : ℝ), 0)) → ∃ m : ℤ, t = s + m
  moving : ∀ t, (deriv c t).1 ≠ 0 ∨ (deriv c t).2.1 ≠ 0

/-- Framed by the derivative in the time, a curve in straight coordinates is a framed knot in
space. -/
theorem IsStraightKnot.isSpaceKnot {c : ℝ → ℝ × ℝ × ℝ} (h : IsStraightKnot c) :
    Skein.IsSpaceKnot (fun t => straightPoint n (c t)) fun t => straightField n (c t) where
  smooth := contDiff_straightPoint.comp h.smooth
  smooth_framing := ((contDiff_straightPoint.fderiv_right le_rfl).clm_apply contDiff_const).comp
    h.smooth
  periodic t := by
    obtain ⟨k, l, e⟩ := h.periodic t
    exact ⟨by rw [e, straightPoint_add_int], by rw [e, straightField_add_int]⟩
  injective s t e := by
    obtain ⟨hθ, k, l, hk, hl⟩ := eq_of_straightPoint_eq (h.time_mem s) (h.time_mem t) e
    exact h.injective s t ⟨k, l, Prod.ext hk (Prod.ext hl (by simp [hθ]))⟩
  independent t := by
    have hd : deriv (fun t => straightPoint n (c t)) t =
        fderiv ℝ (straightPoint n) (c t) (deriv c t) :=
      (((contDiff_straightPoint (n := n)).differentiable (by simp) (c t)).hasFDerivAt
        |>.comp_hasDerivAt t ((h.smooth.differentiable (by simp)) t).hasDerivAt).deriv
    rw [hd, straightField, LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    have hv := fderiv_straightPoint_eq_zero (h.time_mem t) hab
    have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) hv
    have h2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) hv
    have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hv
    simp at h1 h2 h3
    have ha : a = 0 := by
      rcases h.moving t with e | e
      exacts [h1.resolve_right e, h2.resolve_right e]
    exact ⟨ha, by simpa [ha] using h3⟩

/-- A curve in straight coordinates stays off the two starting points. -/
def AvoidsSides (c : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ t, ∀ k l : ℤ, ((c t).1, (c t).2.1) ≠ (3 / 4 + (k : ℝ), 1 / 4 + (l : ℝ)) ∧
    ((c t).1, (c t).2.1) ≠ (1 / 4 + (k : ℝ), 3 / 4 + (l : ℝ))

/-- Off the starting points the knot is missed. -/
theorem straightPoint_notMem {c : ℝ → ℝ × ℝ × ℝ} (hc : AvoidsSides c) {t : ℝ}
    (h : (c t).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20)) :
    straightPoint n (c t) ∉ (modelKnot n).1.image := fun hmem => by
  set θ := (c t).2.2
  obtain ⟨φ, hφ, hr, ⟨k, hk⟩, l, hl⟩ :=
    exists_of_torusPoint_mem (knotRadius_mem_Ioo h).1 (knotRadius_mem_Ioo h).2 hmem
  have hcase : φ = θ ∨ φ = 1 - θ := by
    have hs : sin (π * φ) = sin (π * θ) := by simpa [knotRadius] using hr
    rcases le_or_gt φ (1 / 2) with a | a
    · exact .inl (mul_left_cancel₀ pi_pos.ne' (strictMonoOn_sin.injOn
        ⟨by nlinarith [pi_pos, hφ.1], by nlinarith [pi_pos]⟩
        ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩ hs))
    · have hs' : sin (π * (1 - φ)) = sin (π * θ) := by
        rw [mul_sub, mul_one, sin_pi_sub, hs]
      have := mul_left_cancel₀ pi_pos.ne' (strictMonoOn_sin.injOn
        ⟨by nlinarith [pi_pos, hφ.2], by nlinarith [pi_pos]⟩
        ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩ hs')
      exact .inr (by linarith)
  rcases hcase with rfl | rfl
  · refine (hc t k l).1 ?_
    rw [← levelShearInv_levelShear (n := n) θ ((c t).1, (c t).2.1),
      show levelShear n θ ((c t).1, (c t).2.1) =
          levelShear n θ (3 / 4, 1 / 4) + ((k : ℝ), (l : ℝ)) by
        rw [levelShear_moving h]; exact Prod.ext hk hl,
      levelShearInv_add_int, levelShearInv_levelShear]
    simp
  · have hR : knotRadius (1 - θ) = knotRadius θ := by
      rw [knotRadius, knotRadius, mul_sub, mul_one, sin_pi_sub]
    have hU : longAngle n (1 - θ) = 1 / 4 + ((1 + n : ℤ) : ℝ) := by
      simp only [longAngle, hR, chordShift_knotRadius h, capShare]
      rw [step_of_ge (by norm_num) (by linarith [h.2]), step_of_ge (by norm_num) (by linarith [h.2]),
        step_of_ge (by norm_num) (by linarith [h.2])]
      push_cast; ring
    have hW : shortAngle (1 - θ) = 3 / 4 + ((2 : ℤ) : ℝ) := by
      simp only [shortAngle, capShare]
      rw [step_of_ge (by norm_num) (by linarith [h.2]), step_of_ge (by norm_num) (by linarith [h.2]),
        step_of_ge (by norm_num) (by linarith [h.2])]
      push_cast; ring
    refine (hc t (1 + n + k) (2 + l)).2 ?_
    rw [← levelShearInv_levelShear (n := n) θ ((c t).1, (c t).2.1),
      show levelShear n θ ((c t).1, (c t).2.1) = levelShear n θ (1 / 4, 3 / 4) +
          (((1 + n + k : ℤ) : ℝ), ((2 + l : ℤ) : ℝ)) by
        simp only at hk hl
        rw [levelShear_fixed, Prod.ext_iff, Prod.fst_add, Prod.snd_add, hk, hl, hU, hW]
        exact ⟨by push_cast; ring, by push_cast; ring⟩,
      levelShearInv_add_int, levelShearInv_levelShear]
    simp

/-- A link of the complement of the model knot is the framed curve in straight coordinates. -/
def IsStraightBand (n : ℤ) (ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement)
    (c : ℝ → ℝ × ℝ × ℝ) : Prop :=
  (modelKnot n).IsSpaceBand ν (fun t => straightPoint n (c t)) fun t => straightField n (c t)

/-- A curve in straight coordinates off the starting points is a framed link of the complement. -/
theorem exists_isStraightBand {c : ℝ → ℝ × ℝ × ℝ} (h : IsStraightKnot c) (hc : AvoidsSides c) :
    ∃ ν, IsStraightBand n ν c :=
  (modelKnot n).exists_isSpaceBand h.isSpaceKnot fun t => straightPoint_notMem hc (h.time_mem t)

/-- A curve at a fixed time of straight coordinates differs from the curve over the tori at the
sheared angles by a power of `-A³`. -/
theorem IsTorusBand.mk_union_isFramingMultiple {γ : ℝ → ℝ × ℝ} {θ : ℝ}
    {L ν ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (h : IsTorusBand n ν fun t =>
      ((levelShear n θ (γ t)).1, (levelShear n θ (γ t)).2, knotRadius θ))
    (h' : IsStraightBand n ν' fun t => ((γ t).1, (γ t).2, θ))
    (hd : Disjoint L.image ν.image) (hd' : Disjoint L.image ν'.image) {R : Type*} [CommRing R]
    (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν' hd')) :=
  Knot.IsSpaceBand.mk_union_isFramingMultiple
    (P := fun t => straightPoint n ((γ t).1, (γ t).2, θ)) h h' hd hd' A

/-- Curves that move in straight coordinates off the starting points give isotopic unions with
every link above them. -/
theorem isIsotopic_union_straightFamily {L μ μ' : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (c : ℝ × ℝ → ℝ × ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    (hknot : ∀ s ∈ Icc (0 : ℝ) 1, IsStraightKnot fun t => c (s, t))
    (havoid : ∀ s ∈ Icc (0 : ℝ) 1, AvoidsSides fun t => c (s, t))
    (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image,
      (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (c (s, t)).2.2 ^ 2)
    (hμ : IsStraightBand n μ fun t => c (0, t)) (hμ' : IsStraightBand n μ' fun t => c (1, t))
    (hd : Disjoint L.image μ.image) (hd' : Disjoint L.image μ'.image) :
    (L.union μ hd).IsIsotopic (L.union μ' hd') := by
  refine (modelKnot n).isIsotopic_union_of_family (fun x => straightPoint n (c x))
    (fun x => straightField n (c x)) (contDiff_straightPoint.comp hc)
    (((contDiff_straightPoint.fderiv_right le_rfl).clm_apply contDiff_const).comp hc)
    (fun u hu => (hknot u hu).isSpaceKnot)
    (fun u hu t => straightPoint_notMem (havoid u hu) ((hknot u hu).time_mem t))
    (fun u hu t p hp e => ?_) hμ hμ' hd hd'
  have h := hL u hu t p hp
  rw [← e, straightPoint, coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)] at h
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow] at h
  rw [← mul_add, cos_sq_add_sin_sq, mul_one] at h
  exact lt_irrefl _ h

/-- The distances of the levels grow with the time. -/
lemma knotRadius_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    knotRadius a ≤ knotRadius b :=
  mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos])
    (by nlinarith [pi_pos]) (mul_le_mul_of_nonneg_left hab pi_pos.le)) (by norm_num)

/-- The bottom level of the shears is on the side of the bottom arc. -/
lemma knotRadius_bottom : knotRadius (9 / 20) ∈ Ico (9 / 10 : ℝ) (19 / 20) := by
  have h : 9 / 10 ≤ knotRadius (9 / 20) := by
    have hb := (abs_le.1 (cos_bound (x := π / 20)
      (by rw [abs_of_pos (by positivity)]; linarith [pi_lt_d2]))).1
    rw [abs_of_pos (by positivity : (0 : ℝ) < π / 20)] at hb
    have e : sin (π * (9 / 20)) = cos (π / 20) := by
      rw [← cos_pi_div_two_sub]; congr 1; ring
    have h6 : (π / 20) ^ 4 ≤ (16 / 100 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 4
    have h5 : (π / 20) ^ 2 ≤ (16 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 2
    rw [knotRadius, e]
    linarith
  refine ⟨h, ?_⟩
  have hlt : sin (π * (9 / 20)) < 1 := sin_pi_div_two ▸ sin_lt_sin_of_lt_of_le_pi_div_two
    (by nlinarith [pi_pos]) le_rfl (by linarith [pi_pos])
  rw [knotRadius]
  linarith

/-- The top level of the shears is outside the inner half. -/
lemma half_lt_knotRadius : 1 / 2 < knotRadius (22 / 100) := by
  have h := sin_gt_sub_cube (x := π * (22 / 100)) (by positivity)
  have h3 := pi_gt_d2
  have h4 : (π * (22 / 100)) ^ 3 ≤ (70 / 100 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_d2]) 3
  rw [knotRadius]
  linarith

end Canon.PretzelTwoThree

end
