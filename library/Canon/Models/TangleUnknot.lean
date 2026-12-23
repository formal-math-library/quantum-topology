import Canon.Topology.Knot.Tangle.Category

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace TangleUnknotModel

open Set Function
open scoped ContDiff

/-- `expNegInvGlue` has derivative `exp (-1/x) / x²` at a point `x > 0`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem hasDerivAt_expNegInvGlue {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h := ((hasDerivAt_inv hx.ne').neg).exp
  rw [neg_neg] at h
  exact h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => if_neg (not_le.2 hy))

/-- The ramp `s ↦ smoothTransition (2 s - 1/2)` of the model arcs has a positive derivative at
`s = 1/2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem exists_hasDerivAt_ramp_half : ∃ c : ℝ, 0 < c ∧
    HasDerivAt (fun s : ℝ => Real.smoothTransition (2 * s - 1 / 2)) c (1 / 2) := by
  have hx : (0 : ℝ) < 1 / 2 := by norm_num
  have hE := hasDerivAt_expNegInvGlue hx
  have e1 : (fun y : ℝ => 1 - y) (1 / 2) = 1 / 2 := by norm_num
  have hE' : HasDerivAt expNegInvGlue (Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹)
      ((fun y : ℝ => 1 - y) (1 / 2)) := by
    rw [e1]
    exact hE
  have hE1 := hE'.comp (1 / 2) ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1)
  have hpos := Real.smoothTransition.pos_denom (1 / 2)
  have hS : HasDerivAt Real.smoothTransition _ (1 / 2) := hE.div (hE.add hE1) hpos.ne'
  have hd : 0 < Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹ := by positivity
  have hc : ∀ a D : ℝ, 0 < a → 0 < D → ∀ b, 0 < (a * D - b * (a + a * -1)) / D ^ 2 := by
    intro a D ha hD b
    rw [show a + a * -1 = 0 by ring, mul_zero, sub_zero]
    positivity
  have e2 : (fun s : ℝ => 2 * s - 1 / 2) (1 / 2) = 1 / 2 := by norm_num
  have key : ∀ v : ℝ, HasDerivAt Real.smoothTransition v (1 / 2) → 0 < v → ∃ c : ℝ, 0 < c ∧
      HasDerivAt (fun s : ℝ => Real.smoothTransition (2 * s - 1 / 2)) c (1 / 2) := by
    intro v hv hv0
    have hS' : HasDerivAt Real.smoothTransition v ((fun s : ℝ => 2 * s - 1 / 2) (1 / 2)) := by
      rw [e2]
      exact hv
    have hlin := ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const (1 / 2)
    rw [mul_one] at hlin
    exact ⟨_, mul_pos hv0 two_pos,
      HasDerivAt.comp (h := fun s : ℝ => 2 * s - 1 / 2) (1 / 2) hS' hlin⟩
  exact key _ hS (hc _ _ hd hpos _)

/-- A curve `s ↦ (u s, v s, w s)` in `ℝ³` has the velocity `(u', v', w')`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem hasDerivAt_triple {u v w : ℝ → ℝ} {u' v' w' x : ℝ} (hu : HasDerivAt u u' x)
    (hv : HasDerivAt v v' x) (hw : HasDerivAt w w' x) :
    HasDerivAt (fun s => (!₂[u s, v s, w s] : ℝ³)) !₂[u', v', w'] x := by
  have h : (fun s => (!₂[u s, v s, w s] : ℝ³)) =
      fun s => u s • !₂[1, 0, 0] + v s • !₂[0, 1, 0] + w s • !₂[0, 0, 1] := by
    funext s
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, PiLp.add_apply, Fin.isValue, PiLp.smul_apply,
        smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
  have h' : (!₂[u', v', w'] : ℝ³) = u' • !₂[1, 0, 0] + v' • !₂[0, 1, 0] + w' • !₂[0, 0, 1] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, PiLp.add_apply, Fin.isValue, PiLp.smul_apply,
        smul_eq_mul, mul_zero, add_zero, mul_one, zero_add]
  rw [h, h']
  exact ((hu.smul_const _).add (hv.smul_const _)).add (hw.smul_const _)

/-- A vector `(a, 0, b)` with `a ≠ 0` or `b ≠ 0` is not zero.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem vec_ne_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : (!₂[a, 0, b] : ℝ³) ≠ 0 := by
  intro h0
  rcases h with h | h
  · exact h (by simpa using congrArg (· 0) h0)
  · exact h (by simpa using congrArg (· 2) h0)

/-- A convex combination `(1 - l) A + l B` of two positive numbers is positive.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem convex_pos {l A B : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hA : 0 < A) (hB : 0 < B) :
    0 < (1 - l) * A + l * B := by
  rcases eq_or_lt_of_le hl.1 with h | h
  · rw [← h]; simpa using hA
  · have h1 := mul_pos h hB
    have h2 := mul_nonneg (sub_nonneg.2 hl.2) hA.le
    linarith

/-- `smoothTransition y = smoothTransition (1 - y)` only at `y = 1/2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem eq_half_of_smoothTransition_eq {y : ℝ}
    (h : Real.smoothTransition y = Real.smoothTransition (1 - y)) : y = 1 / 2 := by
  have hD := Real.smoothTransition.pos_denom y
  have he : expNegInvGlue y = expNegInvGlue (1 - y) := by
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - y)) (expNegInvGlue y)] at h
    exact (div_left_inj' hD.ne').1 h
  rcases le_or_gt y 0 with hy | hy
  · rw [expNegInvGlue.zero_of_nonpos hy] at he
    have := expNegInvGlue.pos_of_pos (by linarith : (0 : ℝ) < 1 - y)
    linarith
  rcases le_or_gt 1 y with hy1 | hy1
  · rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - y ≤ 0)] at he
    have := expNegInvGlue.pos_of_pos hy
    linarith
  have e1 : expNegInvGlue y = Real.exp (-y⁻¹) := if_neg (not_le.2 hy)
  have e2 : expNegInvGlue (1 - y) = Real.exp (-(1 - y)⁻¹) :=
    if_neg (not_le.2 (by linarith))
  rw [e1, e2] at he
  have h3 : y⁻¹ = (1 - y)⁻¹ := neg_injective (Real.exp_injective he)
  have h4 : y = 1 - y := inv_injective h3
  linarith

/-- The abscissa of the cap of parameter `l` at `s`: `(1 - l)` times that of the model cap
`1/2 + smoothTransition (2 s - 1/2)` plus `l` times that of the half-ellipse `1 - cos (π s) / 2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capX (l s : ℝ) : ℝ :=
  (1 - l) * (1 / 2 + Real.smoothTransition (2 * s - 1 / 2)) +
    l * (1 - Real.cos (Real.pi * s) / 2)

/-- The height of the cap of parameter `l` at `s`: `(1 - l)` times that of the model cap
`2 s (1 - s)` plus `l` times that of the half-ellipse `sin (π s) / 2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capZ (l s : ℝ) : ℝ :=
  (1 - l) * (2 * s * (1 - s)) + l * (Real.sin (Real.pi * s) / 2)

/-- The derivative of `capZ l` at `s`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capZDeriv (l s : ℝ) : ℝ :=
  (1 - l) * (2 - 4 * s) + l * (Real.cos (Real.pi * s) * Real.pi / 2)

/-- The arc of the cap of parameter `l`: `s ↦ (capX l s, 0, capZ l s)`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capArc (l s : ℝ) : ℝ³ := !₂[capX l s, 0, capZ l s]

/-- The arc of the cup of parameter `l`: the cap turned upside down (`z ↦ 1 - z`) and run
backwards, `s ↦ (capX l (1 - s), 0, 1 - capZ l (1 - s))`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def cupArc (l s : ℝ) : ℝ³ := !₂[capX l (1 - s), 0, 1 - capZ l (1 - s)]

/-- The cap starts at abscissa `1/2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capX_zero_right (l : ℝ) : capX l 0 = 1 / 2 := by
  rw [capX, Real.smoothTransition.zero_of_nonpos (by norm_num : 2 * (0 : ℝ) - 1 / 2 ≤ 0),
    mul_zero, Real.cos_zero]
  ring

/-- The cap ends at abscissa `3/2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capX_one_right (l : ℝ) : capX l 1 = 3 / 2 := by
  rw [capX, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1 / 2),
    mul_one, Real.cos_pi]
  ring

/-- The cap starts at height `0`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capZ_zero_right (l : ℝ) : capZ l 0 = 0 := by
  simp [capZ]

/-- The cap ends at height `0`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capZ_one_right (l : ℝ) : capZ l 1 = 0 := by
  simp [capZ, Real.sin_pi]

/-- `capX l` is smooth.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capX_contDiff (l : ℝ) : ContDiff ℝ ∞ (capX l) := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold capX
  exact (contDiff_const.mul (contDiff_const.add
    (hτ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))).add
    (contDiff_const.mul (contDiff_const.sub
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _)))

/-- `capZ l` is smooth.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capZ_contDiff (l : ℝ) : ContDiff ℝ ∞ (capZ l) := by
  unfold capZ
  fun_prop

/-- The cap arcs are smooth in the parameter and the point together, the parameter moved by
`smoothTransition`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capXZ_contDiff_family :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => capX (Real.smoothTransition p.1) p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => capZ (Real.smoothTransition p.1) p.2) := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 := hτ.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.2 - 1 / 2) :=
    hτ.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi * p.2) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi * p.2) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
  refine ⟨?_, ?_⟩
  · unfold capX
    exact ((contDiff_const.sub h1).mul (contDiff_const.add h2)).add
      (h1.mul (contDiff_const.sub (h3.div_const _)))
  · unfold capZ
    exact ((contDiff_const.sub h1).mul ((contDiff_const.mul contDiff_snd).mul
      (contDiff_const.sub contDiff_snd))).add (h1.mul (h4.div_const _))

/-- `capZ l` has derivative `capZDeriv l s` at `s`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem hasDerivAt_capZ (l s : ℝ) : HasDerivAt (capZ l) (capZDeriv l s) s := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 * 1 * (1 - s) + 2 * s * -1) s :=
    ((hasDerivAt_id' s).const_mul 2).mul ((hasDerivAt_id' s).const_sub 1)
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x))
      (Real.cos (Real.pi * s) * (Real.pi * 1)) s :=
    ((hasDerivAt_id' s).const_mul Real.pi).sin
  unfold capZ
  exact ((h1.const_mul (1 - l)).add ((h2.div_const 2).const_mul l)).congr_deriv
    (by unfold capZDeriv; ring)

/-- At `s = 1/2` the abscissa of every cap of the family has a positive derivative.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem exists_hasDerivAt_capX_half {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (capX l) a (1 / 2) := by
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_ramp_half
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x))
      (-Real.sin (Real.pi * (1 / 2)) * (Real.pi * 1)) (1 / 2) :=
    ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul Real.pi).cos
  have h := ((hd.const_add (1 / 2)).const_mul (1 - l)).add
    (((hcos.div_const 2).const_sub 1).const_mul l)
  refine ⟨_, ?_, h⟩
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hB : 0 < -(-1 * (Real.pi * 1) / 2) := by
    have := Real.pi_pos
    linarith
  exact convex_pos hl hc hB

/-- Away from `s = 1/2` the height of every cap of the family has a nonzero derivative.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capZDeriv_ne_zero {l s : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs2 : s ≠ 1 / 2) : capZDeriv l s ≠ 0 := by
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hs2 with h | h
  · have hA : 0 < 2 - 4 * s := by linarith
    have hc : 0 < Real.cos (Real.pi * s) := by
      apply Real.cos_pos_of_mem_Ioo
      have h1 := mul_nonneg hpi.le hs.1
      have h2 := mul_lt_mul_of_pos_left h hpi
      constructor <;> linarith
    have hB : 0 < Real.cos (Real.pi * s) * Real.pi / 2 := by positivity
    exact (convex_pos hl hA hB).ne'
  · have hA : 0 < -(2 - 4 * s) := by linarith
    have hc : Real.cos (Real.pi * s) < 0 := by
      have h1 := mul_lt_mul_of_pos_left h hpi
      have h2 := mul_le_mul_of_nonneg_left hs.2 hpi.le
      apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> linarith
    have hB : 0 < -(Real.cos (Real.pi * s) * Real.pi / 2) := by
      have := mul_neg_of_neg_of_pos hc hpi
      linarith
    have key := convex_pos hl hA hB
    intro h0
    unfold capZDeriv at h0
    linarith

/-- The velocity of a cap of the family on `[0, 1]` is never zero: `capX l` has a nonzero
derivative or `capZ l` has.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem cap_velocity_ne {l s a : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (ha : HasDerivAt (capX l) a s) : a ≠ 0 ∨ capZDeriv l s ≠ 0 := by
  by_cases h2 : s = 1 / 2
  · subst h2
    obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_capX_half hl
    left
    rw [ha.unique hbd]
    exact hb.ne'
  · exact Or.inr (capZDeriv_ne_zero hl hs h2)

/-- For `l > 0` the abscissa of the cap is strictly increasing on `[0, 1]`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capX_lt {l s s' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hpos : 0 < l) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : s < s') : capX l s < capX l s' := by
  have hpi := Real.pi_pos
  have h1 : Real.smoothTransition (2 * s - 1 / 2) ≤ Real.smoothTransition (2 * s' - 1 / 2) :=
    Real.smoothTransition.monotone (by linarith)
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, Real.pi * t ∈ Icc 0 Real.pi := fun t ht =>
    ⟨mul_nonneg hpi.le ht.1, by nlinarith [ht.2]⟩
  have h2 : Real.cos (Real.pi * s') < Real.cos (Real.pi * s) :=
    Real.strictAntiOn_cos (hm s hs) (hm s' hs') (mul_lt_mul_of_pos_left h hpi)
  unfold capX
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hl.2), mul_lt_mul_of_pos_left h2 hpos]

/-- A cap of the family meets no point twice on `[0, 1]`: equal abscissae and heights force equal
parameters.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem cap_coords_inj {l s s' : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (hx : capX l s = capX l s') (hz : capZ l s = capZ l s') :
    s = s' := by
  rcases eq_or_lt_of_le hl.1 with h0 | hpos
  · subst h0
    simp only [capX, capZ, sub_zero, one_mul, zero_mul, add_zero] at hx hz
    have hprod : (s - s') * (1 - s - s') = 0 := by linear_combination hz / 2
    rcases mul_eq_zero.1 hprod with h | h
    · linarith
    · have hs'' : s' = 1 - s := by linarith
      subst hs''
      have hτ : Real.smoothTransition (2 * s - 1 / 2) =
          Real.smoothTransition (1 - (2 * s - 1 / 2)) := by
        rw [show 1 - (2 * s - 1 / 2) = 2 * (1 - s) - 1 / 2 by ring]
        linarith
      have := eq_half_of_smoothTransition_eq hτ
      linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := capX_lt hl hpos hs hs' h
      linarith
    · have := capX_lt hl hpos hs' hs h
      linarith

/-- The abscissa of a cap of the family lies in `[1/2, 3/2]`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capX_mem {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (s : ℝ) : capX l s ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  have h1 := Real.smoothTransition.nonneg (2 * s - 1 / 2)
  have h2 := Real.smoothTransition.le_one (2 * s - 1 / 2)
  have h3 := Real.cos_le_one (Real.pi * s)
  have h4 := Real.neg_one_le_cos (Real.pi * s)
  have hl' := sub_nonneg.2 hl.2
  have h5 : 0 ≤ Real.cos (Real.pi * s) + 1 := by linarith
  unfold capX
  constructor <;> nlinarith [mul_nonneg hl' h1, mul_nonneg hl' (sub_nonneg.2 h2),
    mul_nonneg hl.1 (sub_nonneg.2 h3), mul_nonneg hl.1 h5]

/-- Inside `(0, 1)` the height of a cap of the family lies in `(0, 1)`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capZ_mem {l s : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    capZ l s ∈ Ioo (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  have hA : 0 < 2 * s * (1 - s) := mul_pos (mul_pos two_pos hs.1) (sub_pos.2 hs.2)
  have hsin : 0 < Real.sin (Real.pi * s) := by
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hs.1)
    have := mul_lt_mul_of_pos_left hs.2 hpi
    linarith
  have hB : 0 < Real.sin (Real.pi * s) / 2 := by positivity
  have hA' : 2 * s * (1 - s) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * s - 1)]
  have hB' : Real.sin (Real.pi * s) / 2 ≤ 1 / 2 := by
    have := Real.sin_le_one (Real.pi * s)
    linarith
  refine ⟨convex_pos hl hA hB, ?_⟩
  unfold capZ
  nlinarith [mul_le_mul_of_nonneg_left hA' (sub_nonneg.2 hl.2),
    mul_le_mul_of_nonneg_left hB' hl.1]

/-- The cap arc has the velocity `(a, 0, capZDeriv l s)` where `a` is the derivative of `capX l`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem hasDerivAt_capArc (l s : ℝ) {a : ℝ} (ha : HasDerivAt (capX l) a s) :
    HasDerivAt (capArc l) !₂[a, 0, capZDeriv l s] s :=
  hasDerivAt_triple ha (hasDerivAt_const s 0) (hasDerivAt_capZ l s)

/-- The cup arc has the velocity `(-a, 0, capZDeriv l (1 - s))` where `a` is the derivative of
`capX l` at `1 - s`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem hasDerivAt_cupArc (l s : ℝ) {a : ℝ} (ha : HasDerivAt (capX l) a (1 - s)) :
    HasDerivAt (cupArc l) !₂[a * -1, 0, -(capZDeriv l (1 - s) * -1)] s :=
  hasDerivAt_triple (ha.comp s ((hasDerivAt_id' s).const_sub 1)) (hasDerivAt_const s 0)
    (((hasDerivAt_capZ l (1 - s)).comp s ((hasDerivAt_id' s).const_sub 1)).const_sub 1)

/-- The skeleton of a cap: one arc from the bottom point `0` to the bottom point `1`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
abbrev capSkel : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends := (Equiv.uniqueProd Bool (Fin 1)).trans
    (finTwoEquiv.symm.trans (Equiv.emptySum (Fin 0) (Fin 2)).symm)

/-- The skeleton of a cup run from right to left: one arc from the top point `1` to the top
point `0`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
abbrev cupSkel : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 2
  bottom := 0
  ends := (Equiv.uniqueProd Bool (Fin 1)).trans
    ((finTwoEquiv.symm.trans Fin.revPerm).trans (Equiv.sumEmpty (Fin 2) (Fin 0)).symm)

/-- The skeleton of a knot: one circle, no arcs, no ends.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
abbrev circleSkel : TangleSkeleton where
  circles := 1
  arcs := 0
  top := 0
  bottom := 0
  ends := Equiv.equivOfIsEmpty _ _

/-- The cap of parameter `l ∈ [0, 1]` in the box of width `2` and height `1`, its ends at the
bottom points `x = 1/2, 3/2`: at `l = 0` the model cap, at `l = 1` the half-ellipse.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capFamily (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : Tangle capSkel where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ i := i.elim0
  arc _ := capArc l
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact capX_contDiff l
    · exact contDiff_const
    · exact capZ_contDiff l
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s hs := by
    have ha := ((capX_contDiff l).differentiable (by simp) s).hasDerivAt
    show deriv (capArc l) s ≠ 0
    rw [(hasDerivAt_capArc l s ha).deriv]
    exact vec_ne_zero (cap_velocity_ne hl hs ha)
  injective := by
    rintro (⟨i, _⟩ | ⟨k, s, hs⟩) (⟨i', _⟩ | ⟨k', s', hs'⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    have hx : capX l s = capX l s' := congrArg (· 0) h
    have hz : capZ l s = capZ l s' := congrArg (· 2) h
    obtain rfl : s = s' := cap_coords_inj hl hs hs' hx hz
    obtain rfl : k = k' := Subsingleton.elim _ _
    rfl
  topX k := k.elim0
  bottomX k := k.val + 1 / 2
  topX_strictMono a := a.elim0
  bottomX_strictMono a b hab := by simpa using hab
  topX_mem k := k.elim0
  bottomX_mem k := ⟨by positivity, by
    have hk : k.val ≤ 1 := by have : k.val < 2 := k.isLt; omega
    have : (k.val : ℝ) ≤ 1 := by exact_mod_cast hk
    show (k.val : ℝ) + 1 / 2 < 2
    linarith⟩
  arc_end _ b := by
    cases b
    · show capArc l 0 = !₂[(((0 : Fin 2) : ℕ) : ℝ) + 1 / 2, 0, 0]
      rw [capArc, capX_zero_right, capZ_zero_right]
      norm_num
    · show capArc l 1 = !₂[(((1 : Fin 2) : ℕ) : ℝ) + 1 / 2, 0, 0]
      rw [capArc, capX_one_right, capZ_one_right]
      norm_num
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    have hx := capX_mem hl s
    have hz := capZ_mem hl hs
    show capX l s ∈ Ioo (0 : ℝ) 2 ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧ capZ l s ∈ Ioo (0 : ℝ) 1
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by norm_num, by norm_num⟩, hz⟩

/-- The cup of parameter `l ∈ [0, 1]` in the box of width `2` and height `1`, run from the top
point `x = 3/2` to the top point `x = 1/2`: at `l = 0` the model `∪*`, at `l = 1` the lower
half-ellipse.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def cupFamily (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) : Tangle cupSkel where
  width := 2
  height := 1
  width_pos := two_pos
  height_pos := one_pos
  circ i := i.elim0
  arc _ := cupArc l
  circ_contDiff i := i.elim0
  arc_contDiff _ := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (capX_contDiff l).comp (contDiff_const.sub contDiff_id)
    · exact contDiff_const
    · exact contDiff_const.sub ((capZ_contDiff l).comp (contDiff_const.sub contDiff_id))
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero _ s hs := by
    have ha := ((capX_contDiff l).differentiable (by simp) (1 - s)).hasDerivAt
    show deriv (cupArc l) s ≠ 0
    rw [(hasDerivAt_cupArc l s ha).deriv]
    apply vec_ne_zero
    rcases cap_velocity_ne hl ⟨by linarith [hs.2], by linarith [hs.1]⟩ ha with h | h
    · exact Or.inl (mul_ne_zero h (by norm_num))
    · exact Or.inr (neg_ne_zero.2 (mul_ne_zero h (by norm_num)))
  injective := by
    rintro (⟨i, _⟩ | ⟨k, s, hs⟩) (⟨i', _⟩ | ⟨k', s', hs'⟩) h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    have hx : capX l (1 - s) = capX l (1 - s') := congrArg (· 0) h
    have hz : 1 - capZ l (1 - s) = 1 - capZ l (1 - s') := congrArg (· 2) h
    have e := cap_coords_inj hl ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ hx (by linarith)
    obtain rfl : s = s' := by linarith
    obtain rfl : k = k' := Subsingleton.elim _ _
    rfl
  topX k := k.val + 1 / 2
  bottomX k := k.elim0
  topX_strictMono a b hab := by simpa using hab
  bottomX_strictMono a := a.elim0
  topX_mem k := ⟨by positivity, by
    have hk : k.val ≤ 1 := by have : k.val < 2 := k.isLt; omega
    have : (k.val : ℝ) ≤ 1 := by exact_mod_cast hk
    show (k.val : ℝ) + 1 / 2 < 2
    linarith⟩
  bottomX_mem k := k.elim0
  arc_end _ b := by
    cases b
    · show cupArc l 0 = !₂[(((1 : Fin 2) : ℕ) : ℝ) + 1 / 2, 0, 1]
      rw [cupArc, sub_zero, capX_one_right, capZ_one_right]
      norm_num
    · show cupArc l 1 = !₂[(((0 : Fin 2) : ℕ) : ℝ) + 1 / 2, 0, 1]
      rw [cupArc, sub_self, capX_zero_right, capZ_zero_right]
      norm_num
  circ_mem i := i.elim0
  arc_mem _ s hs := by
    have hs1 : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hx := capX_mem hl (1 - s)
    have hz := capZ_mem hl hs1
    show capX l (1 - s) ∈ Ioo (0 : ℝ) 2 ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧
      1 - capZ l (1 - s) ∈ Ioo (0 : ℝ) 1
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩

/-- Caps of equal parameters are equal.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capFamily_congr {l l' : ℝ} (h : l = l') (hl : l ∈ Icc (0 : ℝ) 1)
    (hl' : l' ∈ Icc (0 : ℝ) 1) : capFamily l hl = capFamily l' hl' := by
  subst h
  rfl

/-- Cups of equal parameters are equal.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem cupFamily_congr {l l' : ℝ} (h : l = l') (hl : l ∈ Icc (0 : ℝ) 1)
    (hl' : l' ∈ Icc (0 : ℝ) 1) : cupFamily l hl = cupFamily l' hl' := by
  subst h
  rfl

/-- The model cap: the simple tangle of the word `[(max, false)]`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.5, prose.
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capModel : Tangle capSkel := capFamily 0 (left_mem_Icc.2 zero_le_one)

/-- The half-ellipse cap `s ↦ (1 - cos (π s) / 2, 0, sin (π s) / 2)`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def capTangle : Tangle capSkel := capFamily 1 (right_mem_Icc.2 zero_le_one)

/-- The model cup `∪*`: the simple tangle of the word `[(min, true)]`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.5, prose.
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def cupModel : Tangle cupSkel := cupFamily 0 (left_mem_Icc.2 zero_le_one)

/-- The half-ellipse cup `s ↦ (1 + cos (π s) / 2, 0, 1 - sin (π s) / 2)`, run from right to
left.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def cupTangle : Tangle cupSkel := cupFamily 1 (right_mem_Icc.2 zero_le_one)

/-- The oriented image of a cap of the family is that of its one arc on `[0, 1]`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem orientedImage_capFamily (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    (capFamily l hl).orientedImage = Tangle.unitTangent (capArc l) '' Icc 0 1 := by
  unfold Tangle.orientedImage
  rw [iUnion_of_empty, empty_union]
  show (⋃ _j : Fin 1, Tangle.unitTangent (capArc l) '' Icc 0 1) = _
  exact iUnion_const _

/-- The oriented image of a cup of the family is that of its one arc on `[0, 1]`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem orientedImage_cupFamily (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    (cupFamily l hl).orientedImage = Tangle.unitTangent (cupArc l) '' Icc 0 1 := by
  unfold Tangle.orientedImage
  rw [iUnion_of_empty, empty_union]
  show (⋃ _j : Fin 1, Tangle.unitTangent (cupArc l) '' Icc 0 1) = _
  exact iUnion_const _

/-- The model cap is the simple tangle of the word `[(max, false)]`: height `1`, width `2`, and
the oriented image of the model arc of `max`.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.5, prose.
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capModel_isSimple : capModel.IsSimpleModel [(TangleGenerator.max, false)] := by
  refine ⟨rfl, fun _ => ?_, ?_⟩
  · show (2 : ℝ) = _
    simp [TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top]
  · have e : capArc 0 = fun s : ℝ =>
        !₂[1 / 2 + Real.smoothTransition (2 * s - 1 / 2), 0, 2 * s * (1 - s)] := by
      funext s
      simp only [capArc, capX, capZ, sub_zero, one_mul, zero_mul, add_zero]
    rw [capModel, orientedImage_capFamily, e]
    simp [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs]

/-- The model cup is the simple tangle of the word `[(min, true)]`: height `1`, width `2`, and
the oriented image of the model arc of `min` run backwards.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.5, prose.
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem cupModel_isSimple : cupModel.IsSimpleModel [(TangleGenerator.min, true)] := by
  refine ⟨rfl, fun _ => ?_, ?_⟩
  · show (2 : ℝ) = _
    simp [TangleGenerator.width, TangleGenerator.bottom, TangleGenerator.top]
  · have e : cupArc 0 = fun s : ℝ => !₂[1 / 2 + Real.smoothTransition (2 * (1 - s) - 1 / 2), 0,
        1 - 2 * (1 - s) * (1 - (1 - s))] := by
      funext s
      simp only [cupArc, capX, capZ, sub_zero, one_mul, zero_mul, add_zero]
    rw [cupModel, orientedImage_cupFamily, e]
    simp [TangleGenerator.tensorImage, TangleGenerator.orientedArcs, TangleGenerator.arcs]

/-- The model cap is equivalent to the half-ellipse cap: the caps of parameter
`smoothTransition u` are a smooth family of tangles.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.5, prose.
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capModel_equivalent : capModel.Equivalent capTangle := by
  refine ⟨fun u => capFamily (Real.smoothTransition u)
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
    capFamily_congr Real.smoothTransition.zero _ _, capFamily_congr Real.smoothTransition.one _ _,
    fun i => i.elim0, fun _ => ?_⟩
  show ContDiff ℝ ∞ fun p : ℝ × ℝ => capArc (Real.smoothTransition p.1) p.2
  exact contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact capXZ_contDiff_family.1
    · exact contDiff_const
    · exact capXZ_contDiff_family.2

/-- The model cup is equivalent to the half-ellipse cup: the cups of parameter
`smoothTransition u` are a smooth family of tangles.

See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.7.5, prose.
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem cupModel_equivalent : cupModel.Equivalent cupTangle := by
  refine ⟨fun u => cupFamily (Real.smoothTransition u)
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩,
    cupFamily_congr Real.smoothTransition.zero _ _, cupFamily_congr Real.smoothTransition.one _ _,
    fun i => i.elim0, fun _ => ?_⟩
  show ContDiff ℝ ∞ fun p : ℝ × ℝ => cupArc (Real.smoothTransition p.1) p.2
  have hm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 1 - p.2) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  exact contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact capXZ_contDiff_family.1.comp hm
    · exact contDiff_const
    · exact contDiff_const.sub (capXZ_contDiff_family.2.comp hm)

/-- The ellipse `t ↦ (1 - cos t / 2, 0, 1 + sin t / 2)`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def unknotCurve (t : ℝ) : ℝ³ := !₂[1 - Real.cos t / 2, 0, 1 + Real.sin t / 2]

/-- The ellipse as a map of the circle: `z ↦ (1 - Re z / 2, 0, 1 + Im z / 2)`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def unknotCirc (z : Circle) : ℝ³ :=
  !₂[1 - (z : ℂ).re / 2, 0, 1 + (z : ℂ).im / 2]

/-- The map of the circle read through `Circle.exp` is the ellipse.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem unknotCirc_exp : (fun t => unknotCirc (Circle.exp t)) = unknotCurve := by
  funext t
  simp only [unknotCirc, unknotCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The ellipse has the velocity `(sin t / 2, 0, cos t / 2)`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem hasDerivAt_unknotCurve (t : ℝ) :
    HasDerivAt unknotCurve !₂[Real.sin t / 2, 0, Real.cos t / 2] t :=
  hasDerivAt_triple ((((Real.hasDerivAt_cos t).div_const 2).const_sub 1).congr_deriv (by ring))
    (hasDerivAt_const t 0) (((Real.hasDerivAt_sin t).div_const 2).const_add 1)

/-- The ellipse is smooth.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem unknotCurve_contDiff : ContDiff ℝ ∞ unknotCurve :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact contDiff_const.sub (Real.contDiff_cos.div_const _)
    · exact contDiff_const
    · exact contDiff_const.add (Real.contDiff_sin.div_const _)

/-- The unknot: the ellipse `unknotCirc` in the box of width `2` and height `2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def unknotTangle : Tangle circleSkel where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  circ _ := unknotCirc
  arc j := j.elim0
  circ_contDiff _ := by
    show ContDiff ℝ ∞ fun t => unknotCirc (Circle.exp t)
    rw [unknotCirc_exp]
    exact unknotCurve_contDiff
  arc_contDiff j := j.elim0
  circ_deriv_ne_zero _ t := by
    show deriv (fun t => unknotCirc (Circle.exp t)) t ≠ 0
    rw [unknotCirc_exp, (hasDerivAt_unknotCurve t).deriv]
    refine vec_ne_zero (not_and_or.1 fun hc => ?_)
    have h1 : Real.sin t = 0 := by linarith [hc.1]
    have h2 : Real.cos t = 0 := by linarith [hc.2]
    have := Real.sin_sq_add_cos_sq t
    rw [h1, h2] at this
    norm_num at this
  arc_deriv_ne_zero j := j.elim0
  injective := by
    rintro (⟨i, z⟩ | ⟨j, _⟩) (⟨i', z'⟩ | ⟨j', _⟩) h
    · have hx : 1 - (z : ℂ).re / 2 = 1 - (z' : ℂ).re / 2 := congrArg (· 0) h
      have hy : 1 + (z : ℂ).im / 2 = 1 + (z' : ℂ).im / 2 := congrArg (· 2) h
      obtain rfl : i = i' := Subsingleton.elim _ _
      obtain rfl : z = z' := Circle.ext (Complex.ext (by linarith) (by linarith))
      rfl
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  topX k := k.elim0
  bottomX k := k.elim0
  topX_strictMono a := a.elim0
  bottomX_strictMono a := a.elim0
  topX_mem k := k.elim0
  bottomX_mem k := k.elim0
  arc_end j := j.elim0
  circ_mem _ z := by
    have h1 := Complex.abs_re_le_norm (z : ℂ)
    have h2 := Complex.abs_im_le_norm (z : ℂ)
    rw [Circle.norm_coe] at h1 h2
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    show 1 - (z : ℂ).re / 2 ∈ Ioo (0 : ℝ) 2 ∧ (0 : ℝ) ∈ Ioo (-1) 1 ∧
      1 + (z : ℂ).im / 2 ∈ Ioo (0 : ℝ) 2
    exact ⟨⟨by linarith [h3.2], by linarith [h3.1]⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by linarith [h4.1], by linarith [h4.2]⟩⟩
  arc_mem j := j.elim0

/-- The oriented image of the unknot is that of the ellipse over all of `ℝ`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem orientedImage_unknotTangle :
    unknotTangle.orientedImage = range (Tangle.unitTangent unknotCurve) := by
  unfold Tangle.orientedImage
  rw [show (⋃ j : Fin circleSkel.arcs, Tangle.unitTangent (unknotTangle.arc j) '' Icc 0 1) = ∅
    from iUnion_of_empty _, union_empty]
  show (⋃ _i : Fin 1, range (Tangle.unitTangent fun t => unknotCirc (Circle.exp t))) = _
  rw [iUnion_const, unknotCirc_exp]

/-- Moving a curve by a vector `v` moves its points by `v` and keeps its unit tangents.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem unitTangent_add_const (f : ℝ → ℝ³) (v : ℝ³) (s : ℝ) :
    ((Tangle.unitTangent f s).1 + v, (Tangle.unitTangent f s).2) =
      Tangle.unitTangent (fun s => f s + v) s := by
  simp only [Tangle.unitTangent, deriv_add_const]

/-- Reparametrizing a differentiable curve by an increasing affine map keeps its unit tangents.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem unitTangent_affine (γ : ℝ → ℝ³) (hγ : Differentiable ℝ γ) {b : ℝ} (a : ℝ) (hb : 0 < b)
    (s : ℝ) : Tangle.unitTangent (fun s => γ (a + b * s)) s = Tangle.unitTangent γ (a + b * s) := by
  have h1 : HasDerivAt (fun s : ℝ => a + b * s) b s :=
    (((hasDerivAt_id' s).const_mul b).const_add a).congr_deriv (mul_one b)
  have h : HasDerivAt (fun s => γ (a + b * s)) (b • deriv γ (a + b * s)) s :=
    (hγ (a + b * s)).hasDerivAt.scomp s h1
  rw [Tangle.unitTangent, Tangle.unitTangent, h.deriv, norm_smul, Real.norm_eq_abs,
    abs_of_pos hb, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]

/-- The unit tangents of the ellipse are `2π`-periodic.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem unitTangent_unknotCurve_periodic (t : ℝ) (n : ℤ) :
    Tangle.unitTangent unknotCurve (t + n * (2 * Real.pi)) = Tangle.unitTangent unknotCurve t := by
  rw [Tangle.unitTangent, Tangle.unitTangent, (hasDerivAt_unknotCurve _).deriv,
    (hasDerivAt_unknotCurve t).deriv]
  simp only [unknotCurve, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The oriented image of the ellipse is that of its two halves, `t = π s` and `t = π + π s`
for `s ∈ [0, 1]`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem range_unitTangent_unknotCurve :
    range (Tangle.unitTangent unknotCurve) =
      (fun s => Tangle.unitTangent unknotCurve (0 + Real.pi * s)) '' Icc 0 1 ∪
        (fun s => Tangle.unitTangent unknotCurve (Real.pi + Real.pi * s)) '' Icc 0 1 := by
  have hpi := Real.pi_pos
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    have hr := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    have ht := self_sub_toIcoMod Real.two_pi_pos 0 t
    rw [zsmul_eq_mul] at ht
    set r := toIcoMod Real.two_pi_pos 0 t
    have e : t = r + (toIcoDiv Real.two_pi_pos 0 t : ℝ) * (2 * Real.pi) := by linarith
    rw [e, unitTangent_unknotCurve_periodic]
    rcases le_or_gt r Real.pi with h | h
    · refine Or.inl ⟨r / Real.pi, ⟨div_nonneg hr.1 hpi.le, (div_le_one hpi).2 h⟩, ?_⟩
      simp only
      rw [zero_add, mul_div_cancel₀ _ hpi.ne']
    · refine Or.inr ⟨r / Real.pi - 1, ⟨?_, ?_⟩, ?_⟩
      · rw [sub_nonneg, le_div_iff₀ hpi]
        linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hpi]
        linarith [hr.2]
      · simp only
        rw [mul_sub, mul_div_cancel₀ _ hpi.ne', mul_one, add_sub_cancel]
  · rintro _ (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) <;> exact mem_range_self _

/-- The half-ellipse cap raised by `1` is the first half of the ellipse.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capArc_one_add : (fun s => capArc 1 s + !₂[0, 0, 1]) =
    fun s => unknotCurve (0 + Real.pi * s) := by
  funext s
  ext i
  fin_cases i <;> simp [capArc, capX, capZ, unknotCurve]
  ring

/-- The half-ellipse cup is the second half of the ellipse.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem cupArc_one : cupArc 1 = fun s => unknotCurve (Real.pi + Real.pi * s) := by
  funext s
  have e1 : Real.cos (Real.pi * (1 - s)) = -Real.cos (Real.pi * s) := by
    rw [mul_sub, mul_one, Real.cos_pi_sub]
  have e2 : Real.sin (Real.pi * (1 - s)) = Real.sin (Real.pi * s) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  have e3 : Real.cos (Real.pi + Real.pi * s) = -Real.cos (Real.pi * s) := by
    rw [add_comm, Real.cos_add_pi]
  have e4 : Real.sin (Real.pi + Real.pi * s) = -Real.sin (Real.pi * s) := by
    rw [add_comm, Real.sin_add_pi]
  ext i
  fin_cases i <;> simp [cupArc, capX, capZ, unknotCurve, e1, e2, e3, e4]
  ring

/-- The half-ellipse cap stacked on the half-ellipse cup is the unknot: same width `2`, heights
`1 + 1 = 2`, and the oriented image of the ellipse is that of the cup together with that of the
cap raised by the height `1` of the cup.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem capTangle_isStack : capTangle.IsStack cupTangle unknotTangle := by
  have hd : Differentiable ℝ unknotCurve := unknotCurve_contDiff.differentiable (by simp)
  refine ⟨rfl, rfl, by show (2 : ℝ) = 1 + 1; norm_num, ?_⟩
  rw [orientedImage_unknotTangle, range_unitTangent_unknotCurve, capTangle, cupTangle,
    orientedImage_capFamily, orientedImage_cupFamily, image_image]
  congr 1
  · apply image_congr
    intro s _
    show _ =
      ((Tangle.unitTangent (capArc 1) s).1 + !₂[0, 0, 1], (Tangle.unitTangent (capArc 1) s).2)
    rw [unitTangent_add_const, capArc_one_add, unitTangent_affine _ hd _ Real.pi_pos]
  · apply image_congr
    intro s _
    rw [cupArc_one, unitTangent_affine _ hd _ Real.pi_pos]

/-- The unknot as a morphism `[] → []` of `OTAN`: the class of `unknotTangle`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
noncomputable def unknotLink : OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ :=
  Quot.mk _ ⟨⟨circleSkel, unknotTangle⟩, List.ofFn_zero, List.ofFn_zero,
    funext fun k => k.elim0, funext fun k => k.elim0, 1, one_pos, fun j => j.elim0⟩

/-- A tangle has empty oriented image iff its skeleton has no circles and no arcs.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem orientedImage_eq_empty_iff {X : TangleSkeleton} (T : Tangle X) :
    T.orientedImage = ∅ ↔ X.circles = 0 ∧ X.arcs = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hc
      have hm : Tangle.unitTangent (fun t => T.circ ⟨0, Nat.pos_of_ne_zero hc⟩ (Circle.exp t)) 0 ∈
          T.orientedImage := Or.inl (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hc⟩, ⟨0, rfl⟩⟩)
      rw [h] at hm
      simp only [mem_empty_iff_false] at hm
    · by_contra ha
      have hm : Tangle.unitTangent (T.arc ⟨0, Nat.pos_of_ne_zero ha⟩) 0 ∈ T.orientedImage :=
        Or.inr (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero ha⟩,
          mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩)
      rw [h] at hm
      simp only [mem_empty_iff_false] at hm
  · rintro ⟨hc, ha⟩
    refine subset_empty_iff.1 fun q hq => ?_
    rcases hq with hq | hq
    · obtain ⟨i, -⟩ := mem_iUnion.1 hq
      exact absurd i.isLt (by omega)
    · obtain ⟨j, -⟩ := mem_iUnion.1 hq
      exact absurd j.isLt (by omega)

/-- No representative of the unknot class has empty oriented image: the class of the ellipse is
not the class of a tangle with no components.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem orientedImage_ne_empty_of_mk_eq_unknotLink {p} (h : Quot.mk _ p = unknotLink) :
    p.1.2.orientedImage ≠ ∅ := by
  have e : (p.1.2.orientedImage = ∅) = (unknotTangle.orientedImage = ∅) :=
    congrArg (Quot.lift (fun q => q.1.2.orientedImage = ∅) (by
      rintro a b ⟨T, hT, -⟩
      show (a.1.2.orientedImage = ∅) = (b.1.2.orientedImage = ∅)
      rw [← hT]
      exact propext ((orientedImage_eq_empty_iff T).trans
        (orientedImage_eq_empty_iff b.1.2).symm)) :
      OrientedTangleHom ⟨[], Even.zero⟩ ⟨[], Even.zero⟩ → Prop) h
  intro h0
  have h1 := (orientedImage_eq_empty_iff unknotTangle).1 (cast e h0)
  exact absurd h1.1 (by decide)

/-- The model ramp `smoothTransition (2 s - 1/2)` is `1/2` at the middle `s = 1/2`.

See more: Murakami, An introduction to the volume conjecture, prose at Figure 4 (pdf p. 3).
Catalogue: none; auxiliary to qt-con-closure-of-a-braid-as-an-oriented-0-0-tangle. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_eq_iff (by positivity)]
  ring

end TangleUnknotModel
