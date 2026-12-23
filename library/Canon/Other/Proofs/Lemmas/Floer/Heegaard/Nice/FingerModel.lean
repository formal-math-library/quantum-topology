import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.AxisChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The model finger in the plane

In the plane the beta line `y = 0` is pushed across the alpha line `y = 1` to the graph of
`fingerProfile`, which meets it exactly over `x = -1` and `x = 1`, transversely.

## Main results

* `Canon.Floer.Heegaard.exists_fingerPush`: the push is the end of a compactly supported family of
  diffeomorphisms of the plane;
* `Canon.Floer.Heegaard.exists_fingerCorner`: charts at the two new crossings.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard

open Examples (E2)

/-- The height of the finger over the point `x`. -/
def fingerProfile (x : ℝ) : ℝ :=
  (2 - x ^ 2) * Real.smoothTransition ((49 / 25 - x ^ 2) / (13 / 25))

theorem contDiff_fingerProfile : ContDiff ℝ ∞ fingerProfile :=
  (contDiff_const.sub (contDiff_id.pow 2)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

theorem fingerProfile_eq {x : ℝ} (h : x ^ 2 ≤ 36 / 25) : fingerProfile x = 2 - x ^ 2 := by
  rw [fingerProfile, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem fingerProfile_eq_zero {x : ℝ} (h : 49 / 25 ≤ x ^ 2) : fingerProfile x = 0 := by
  rw [fingerProfile, Real.smoothTransition.zero_of_nonpos, mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)

theorem fingerProfile_mem_Icc (x : ℝ) : fingerProfile x ∈ Icc 0 (max 0 (2 - x ^ 2)) := by
  rcases le_or_gt (49 / 25) (x ^ 2) with h | h
  · simp [fingerProfile_eq_zero h]
  · have h0 : 0 ≤ 2 - x ^ 2 := by linarith
    exact ⟨mul_nonneg h0 (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_right h0 (Real.smoothTransition.le_one _)).trans (le_max_right _ _)⟩

theorem fingerProfile_le_two (x : ℝ) : fingerProfile x ≤ 2 :=
  (fingerProfile_mem_Icc x).2.trans (max_le (by norm_num) (by nlinarith [sq_nonneg x]))

theorem one_lt_fingerProfile_iff {x : ℝ} : 1 < fingerProfile x ↔ x ^ 2 < 1 := by
  constructor
  · intro h
    rcases le_max_iff.1 (fingerProfile_mem_Icc x).2 with h' | h' <;> linarith
  · intro h
    rw [fingerProfile_eq (by linarith)]
    linarith

theorem fingerProfile_lt_one_iff {x : ℝ} : fingerProfile x < 1 ↔ 1 < x ^ 2 := by
  constructor
  · intro h
    by_contra hx
    push Not at hx
    rw [fingerProfile_eq (by linarith)] at h
    linarith
  · intro h
    exact (fingerProfile_mem_Icc x).2.trans_lt (max_lt one_pos (by linarith))

theorem fingerProfile_eq_one_iff {x : ℝ} : fingerProfile x = 1 ↔ x = 1 ∨ x = -1 := by
  rw [← sq_eq_one_iff]
  constructor
  · intro h
    rcases lt_trichotomy (x ^ 2) 1 with hx | hx | hx
    · exact absurd h (one_lt_fingerProfile_iff.2 hx).ne'
    · exact hx
    · exact absurd h (fingerProfile_lt_one_iff.2 hx).ne
  · intro h
    rw [fingerProfile_eq (by linarith), h]
    norm_num

/-- The push of the line `y = 0` onto the graph of the finger is the end of a smooth family of
diffeomorphisms of the plane which starts at the identity and has compact support. -/
theorem exists_fingerPush : ∃ (Φ : ℝ → E2 → E2) (C : Set E2), IsCompact C ∧
    ContDiff ℝ ∞ (fun p : ℝ × E2 => Φ p.1 p.2) ∧ (∀ t, Bijective (Φ t)) ∧
    (∀ t v, Bijective (fderiv ℝ (Φ t) v)) ∧ (∀ t v, v ∉ C → Φ t v = v) ∧ Φ 0 = id ∧
    ∀ x, Φ 1 !₂[x, 0] = !₂[x, fingerProfile x] := by
  obtain ⟨f, hfs, hfc, hf1, hf0⟩ : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      f 0 = 1 ∧ ∀ y, 2 ≤ |y| → f y = 0 :=
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    ⟨b, b.contDiff, b.hasCompactSupport, b.one_of_mem_closedBall (by simp [b]),
      fun y hy => b.zero_of_le_dist (by simpa [b] using hy)⟩
  have hfd : Continuous (deriv f) := hfs.continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := hfc.deriv.exists_bound_of_continuous hfd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set c : ℝ := 4 * B + 1 with hc
  have hcpos : 0 < c := by linarith
  set η : ℝ → ℝ := fun y => f (y / c) with hη
  have hηs : ContDiff ℝ ∞ η := hfs.comp (contDiff_id.div_const c)
  have hηd : ∀ y, HasDerivAt η (deriv f (y / c) * (1 / c)) y := fun y => by
    have h1 : HasDerivAt f (deriv f (y / c)) (y / c) :=
      (hfs.differentiable (by simp) _).hasDerivAt
    exact h1.comp y ((hasDerivAt_id y).div_const c)
  set a : ℝ → ℝ → ℝ := fun t x => Real.smoothTransition t * fingerProfile x with ha
  have habs : ∀ t x, |a t x| ≤ 2 := fun t x => by
    rw [ha, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t),
      abs_of_nonneg (fingerProfile_mem_Icc x).1]
    exact (mul_le_of_le_one_left (fingerProfile_mem_Icc x).1
      (Real.smoothTransition.le_one t)).trans (fingerProfile_le_two x)
  have hpos : ∀ t x y, 0 < 1 + a t x * (deriv f (y / c) * (1 / c)) := fun t x y => by
    have h1 : |a t x * (deriv f (y / c) * (1 / c))| ≤ 2 * (B * (1 / c)) := by
      rw [abs_mul, abs_mul (deriv f (y / c)), abs_of_pos (show 0 < 1 / c by positivity)]
      gcongr
      · exact habs t x
      · simpa using hB (y / c)
    have h2 : 2 * (B * (1 / c)) < 1 := by
      rw [mul_one_div, mul_div, div_lt_one hcpos]
      linarith
    linarith [abs_le.1 h1]
  set Φ : ℝ → E2 → E2 := fun t v => !₂[v 0, v 1 + a t (v 0) * η (v 1)] with hΦ
  have hsm : ContDiff ℝ ∞ fun p : ℝ × E2 => Φ p.1 p.2 := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    have h0 : ContDiff ℝ ∞ fun p : ℝ × E2 => p.2 0 :=
      (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).comp contDiff_snd
    have h1 : ContDiff ℝ ∞ fun p : ℝ × E2 => p.2 1 :=
      (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).comp contDiff_snd
    fin_cases i
    · simpa [hΦ] using h0
    · simpa [hΦ, ha] using h1.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_fingerProfile.comp h0)).mul (hηs.comp h1))
  have hline : ∀ t x y, HasDerivAt (fun y => y + a t x * η y)
      (1 + a t x * (deriv f (y / c) * (1 / c))) y := fun t x y =>
    (hasDerivAt_id y).add ((hηd y).const_mul (a t x))
  have hηz : ∀ y, 2 * c ≤ |y| → η y = 0 := fun y hy => by
    refine hf0 _ ?_
    rwa [abs_div, abs_of_pos hcpos, le_div_iff₀ hcpos]
  refine ⟨Φ, {v | |v 0| ≤ 2 ∧ |v 1| ≤ 2 * c}, ?_, hsm, fun t => ⟨fun v w h => ?_, fun w => ?_⟩,
    fun t v => ?_, fun t v hv => ?_, ?_, fun x => ?_⟩
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
        (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := 2 + 2 * c)).subset fun v hv => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by linarith), Real.norm_eq_abs, Real.norm_eq_abs]
      obtain ⟨h1, h2⟩ := hv
      nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  · have e0 : v 0 = w 0 := by simpa [hΦ] using congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [hΦ, e0] at e1
    have := (strictMono_of_deriv_pos fun y => ((hline t (w 0) y).deriv).symm ▸
      hpos t (w 0) y).injective e1
    ext i; fin_cases i
    · simpa using e0
    · simpa using this
  · obtain ⟨y, hy⟩ := Continuous.surjective (f := fun y => y + a t (w 0) * η y)
      (continuous_id.add (continuous_const.mul hηs.continuous))
      (tendsto_id.congr' ((eventually_ge_atTop (2 * c)).mono fun y hy => by
        simp [hηz y (hy.trans (le_abs_self y))]))
      (tendsto_id.congr' ((eventually_le_atBot (-(2 * c))).mono fun y hy => by
        simp [hηz y ((le_neg.1 hy).trans (neg_le_abs y))])) (w 1)
    exact ⟨!₂[w 0, y], by ext i; fin_cases i <;> simp [hΦ]; simpa using hy⟩
  · set D := fderiv ℝ (Φ t) v
    have hd : HasFDerivAt (Φ t) D v :=
      ((hsm.comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable (by simp)
        v).hasFDerivAt
    have hi : Injective D := (injective_iff_map_eq_zero D.toLinearMap).2 fun u hu => by
      replace hu : D u = 0 := hu
      have hl : ∀ i : Fin 2, HasDerivAt (fun s : ℝ => Φ t (v + s • u) i) 0 0 := fun i => by
        have h := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (Φ t v) i).comp v hd
        have h' := h.hasLineDerivAt u
        simpa [HasLineDerivAt, hu, Function.comp_def] using h'
      have h0 : u 0 = 0 := by
        have h : HasDerivAt (fun s : ℝ => Φ t (v + s • u) 0) (1 * u 0) 0 := by
          simpa [hΦ] using ((hasDerivAt_id (0 : ℝ)).mul_const (u 0)).const_add (v 0)
        simpa using h.unique (hl 0)
      have h : HasDerivAt (fun s : ℝ => Φ t (v + s • u) 1)
          ((1 + a t (v 0) * (deriv f (v 1 / c) * (1 / c))) * (1 * u 1)) 0 := by
        have := (hline t (v 0) (v 1)).comp_of_eq (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).mul_const (u 1)).const_add (v 1)) (by simp)
        simpa [hΦ, h0, Function.comp_def] using this
      have h1 : u 1 = 0 := by
        simpa using (mul_eq_zero.1 (h.unique (hl 1))).resolve_left (hpos t (v 0) (v 1)).ne'
      ext i; fin_cases i <;> simp [h0, h1]
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  · have : a t (v 0) * η (v 1) = 0 := by
      by_cases h : |v 0| ≤ 2
      · rw [hηz _ (not_le.1 fun h' => hv ⟨h, h'⟩).le, mul_zero]
      · rw [ha]
        have : (49 : ℝ) / 25 ≤ v 0 ^ 2 := by
          rw [← sq_abs]; nlinarith
        simp [fingerProfile_eq_zero this]
    ext i; fin_cases i <;> simp [hΦ, this]
  · funext v
    ext i; fin_cases i <;> simp [hΦ, ha, Real.smoothTransition.zero]
  · have : η 0 = 1 := by simp [hη, hf1]
    simp [hΦ, ha, this, Real.smoothTransition.one]

/-- Near the new crossing over `x = s` the alpha line and the finger are the axes of a positive
chart. -/
theorem exists_fingerCorner {s : ℝ} (hs : s ^ 2 = 1) : ∃ e : OpenPartialHomeomorph E2 E2,
    IsPositiveChart (standardOrientation 2) e ∧ !₂[s, 1] ∈ e.source ∧ e !₂[s, 1] = 0 ∧
      ∀ v ∈ e.source, (e v 1 = 0 ↔ v 1 = 1) ∧ (e v 0 = 0 ↔ v 1 = fingerProfile (v 0)) := by
  have hss : ∀ r : ℝ, s * (s * r) = r := fun r => by rw [← mul_assoc, ← sq, hs, one_mul]
  let e : OpenPartialHomeomorph E2 E2 :=
    { toFun := fun v => !₂[s * (v 1 - 2 + v 0 ^ 2), v 1 - 1]
      invFun := fun w => !₂[s * √(s * w 0 - w 1 + 1), w 1 + 1]
      source := {v | s * v 0 ∈ Ioo (4 / 5) (6 / 5)}
      target := {w | s * w 0 - w 1 + 1 ∈ Ioo (16 / 25) (36 / 25)}
      map_source' := fun v hv => by
        obtain ⟨h1, h2⟩ := hv
        have : (s * v 0) ^ 2 = v 0 ^ 2 := by rw [mul_pow, hs, one_mul]
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hss]
        constructor <;> nlinarith
      map_target' := fun w hw => by
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, hss]
        obtain ⟨h1, h2⟩ := hw
        constructor
        · rw [Real.lt_sqrt (by norm_num)]; linarith
        · rw [Real.sqrt_lt' (by norm_num)]; linarith
      left_inv' := fun v hv => by
        obtain ⟨h1, h2⟩ := hv
        have : (s * v 0) ^ 2 = v 0 ^ 2 := by rw [mul_pow, hs, one_mul]
        have e : √(v 1 - 2 + v 0 ^ 2 - (v 1 - 1) + 1) = s * v 0 := by
          rw [show v 1 - 2 + v 0 ^ 2 - (v 1 - 1) + 1 = (s * v 0) ^ 2 by rw [this]; ring,
            Real.sqrt_sq (by linarith)]
        ext i; fin_cases i <;> simp [hss, e]
      right_inv' := fun w hw => by
        have : (s * √(s * w 0 - w 1 + 1)) ^ 2 = s * w 0 - w 1 + 1 := by
          rw [mul_pow, hs, one_mul, Real.sq_sqrt (by linarith [hw.1])]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, this]
          rw [show w 1 + 1 - 2 + (s * w 0 - w 1 + 1) = s * w 0 by ring, hss]
        · simp
      open_source := isOpen_Ioo.preimage (continuous_const.mul (PiLp.continuous_apply 2 _ 0))
      open_target := isOpen_Ioo.preimage (((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
        (PiLp.continuous_apply 2 _ 1)).add continuous_const)
      continuousOn_toFun := by fun_prop
      continuousOn_invFun := by fun_prop }
  have hfwd : ContDiff ℝ ∞ e := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    have h0 := contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
      (i := (0 : Fin 2))
    have h1 := contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
      (i := (1 : Fin 2))
    fin_cases i
    · exact contDiff_const.mul ((h1.sub contDiff_const).add (h0.pow 2))
    · exact h1.sub contDiff_const
  refine ⟨e, isPositiveChart_of_det_pos hfwd.contDiffOn ?_ fun v hv => ?_, ?_, ?_, fun v hv => ?_⟩
  · refine (contDiffOn_piLp (p := 2)).2 fun i => ?_
    have h0 := contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
      (i := (0 : Fin 2))
    have h1 := contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
      (i := (1 : Fin 2))
    fin_cases i
    · exact contDiffOn_const.mul ((((contDiff_const.mul h0).sub h1).add
        contDiff_const).contDiffOn.sqrt fun w hw => (show (0 : ℝ) < _ by
          have := hw.1
          linarith).ne')
    · exact (h1.add contDiff_const).contDiffOn
  · have hp0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (0 : Fin 2)
    have hp1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 v (1 : Fin 2)
    have hd := (hfwd.differentiable (by simp) v).hasFDerivAt
    set D := fderiv ℝ e v
    have hD0 : ∀ u, D u 0 = s * (u 1 + 2 * v 0 * u 0) := fun u => by
      have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (e v) (0 : Fin 2)).comp v hd).unique
        (((hp1.sub_const (2 : ℝ)).add (hp0.pow 2)).const_mul s)
      simpa [nsmul_eq_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using DFunLike.congr_fun h u
    have hD1 : ∀ u, D u 1 = u 1 := fun u => by
      have h := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (e v) (1 : Fin 2)).comp v hd).unique
        (hp1.sub_const (1 : ℝ))
      simpa using DFunLike.congr_fun h u
    have : D.det = 2 * (s * v 0) := by
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hD0, hD1]
      ring
    rw [this]
    linarith [hv.1]
  · show s * (!₂[s, (1 : ℝ)] 0) ∈ Ioo (4 / 5 : ℝ) (6 / 5)
    rw [show (!₂[s, (1 : ℝ)] : E2) 0 = s by simp, ← sq, hs]
    norm_num
  · ext i; fin_cases i <;> simp [e, hs]
    norm_num
  · obtain ⟨h1, h2⟩ := hv
    have hv0 : v 0 ^ 2 ≤ 36 / 25 := by
      have : (s * v 0) ^ 2 = v 0 ^ 2 := by rw [mul_pow, hs, one_mul]
      nlinarith
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    rw [fingerProfile_eq hv0]
    simp only [e, OpenPartialHomeomorph.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_eq_zero, mul_eq_zero, hs0, false_or]
    exact ⟨trivial, by constructor <;> intro h <;> linarith⟩

end Canon.Floer.Heegaard

end
