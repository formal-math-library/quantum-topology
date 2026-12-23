/-
The zeros of the first coordinate along the middle leg of the passage of a curl through the wall.
-/
import Canon.Lemmas.Skein.Wall.TwistCurl
import Canon.Lemmas.Skein.Wall.CupDefs

/-!
# The middle leg of the passage of a curl through the wall

A curl (`Skein.KRel.IsCurl`) is passed through the wall by two needles: one pushed through the
wall from the left at its first turning point, and one pushed from the right at its second
turning point.  In the middle leg of the passage the first coordinate along the band is a convex
combination `P` of the first coordinates `XE`, `XW` of the two needle configurations.  This file
proves that the zeros of `P`, the parameters at which the band meets the wall, are simple, lie in
the interval where the height increases, and have heights more than `2 w` apart.

* `Skein.KRel.IsCurl.fst_le`, `Skein.KRel.IsCurl.le_fst`: the first coordinate along a curl
  compared with its values at the two turning points.
* `Skein.KRel.deriv_hill_nonneg`, `Skein.KRel.deriv_hill_nonpos`: the sign of the slope of the
  hill.
* `Skein.KRel.IsCurl.middleLeg_zeros`: the zeros along the middle leg.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.KRel

/-! ## The slope of the hill -/

/-- The slope of the hill in terms of the slope of the smooth transition. -/
theorem deriv_hill (x : ℝ) :
    deriv hill x = deriv Real.smoothTransition (1 - x * x) * (-(2 * x)) := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x * x) (-(1 * x + x * 1)) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_sub 1
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 - x * x))
      (1 - x * x) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h3 : HasDerivAt hill (deriv Real.smoothTransition (1 - x * x) * -(1 * x + x * 1)) x :=
    h2.comp x h1
  rw [h3.deriv]
  ring

/-- On the left of its top the hill does not descend. -/
theorem deriv_hill_nonneg {x : ℝ} (hx : x ≤ 0) : 0 ≤ deriv hill x := by
  rw [deriv_hill]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by linarith)

/-- On the right of its top the hill does not ascend. -/
theorem deriv_hill_nonpos {x : ℝ} (hx : 0 ≤ x) : deriv hill x ≤ 0 := by
  rw [deriv_hill]
  exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg (by linarith)

/-- Where the hill vanishes it is flat. -/
theorem deriv_hill_of_eq_zero {x : ℝ} (hx : hill x = 0) : deriv hill x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by rw [hx]; exact hill_nonneg y)

/-- Where the hill has the value `1/2` its slope is `-4 x`. -/
theorem deriv_hill_of_eq_half {x : ℝ} (hx : hill x = 1 / 2) : deriv hill x = -4 * x :=
  (hasDerivAt_hill_of_sq_eq_half (hill_eq_half_iff.1 hx)).deriv

/-! ## The first coordinate along a curl -/

/-- Up to the second turning point the first coordinate along a curl is at most its value at
the first turning point. -/
theorem IsCurl.fst_le {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ) {s : ℝ}
    (hs : s ≤ sW) : X s ≤ X sE := by
  have hX := hc.contDiff_fst
  have hlt : sE < sW := by
    have h1 := hc.zones
    have h2 := hc.radius_pos
    linarith
  rcases le_total s sE with h | h
  · have m1 : MonotoneOn X (Iic sE) :=
      monotoneOn_of_deriv_nonneg (convex_Iic sE) hX.continuous.continuousOn
        (hX.differentiable (by simp)).differentiableOn
        (fun x hx => by rw [interior_Iic] at hx; exact (hc.deriv_pos_left x hx).le)
    exact m1 (mem_Iic.2 h) (mem_Iic.2 le_rfl) h
  · have m2 : AntitoneOn X (Icc sE sW) :=
      antitoneOn_of_deriv_nonpos (convex_Icc sE sW) hX.continuous.continuousOn
        (hX.differentiable (by simp)).differentiableOn
        (fun x hx => by rw [interior_Icc] at hx; exact (hc.deriv_neg_mid x hx.1 hx.2).le)
    exact m2 (left_mem_Icc.2 hlt.le) ⟨h, hs⟩ h

/-- From the first turning point on the first coordinate along a curl is at least its value at
the second turning point. -/
theorem IsCurl.le_fst {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ) {s : ℝ}
    (hs : sE ≤ s) : X sW ≤ X s := by
  have hX := hc.contDiff_fst
  have hlt : sE < sW := by
    have h1 := hc.zones
    have h2 := hc.radius_pos
    linarith
  rcases le_total s sW with h | h
  · have m2 : AntitoneOn X (Icc sE sW) :=
      antitoneOn_of_deriv_nonpos (convex_Icc sE sW) hX.continuous.continuousOn
        (hX.differentiable (by simp)).differentiableOn
        (fun x hx => by rw [interior_Icc] at hx; exact (hc.deriv_neg_mid x hx.1 hx.2).le)
    exact m2 ⟨hs, h⟩ (right_mem_Icc.2 hlt.le) h
  · have m3 : MonotoneOn X (Ici sW) :=
      monotoneOn_of_deriv_nonneg (convex_Ici sW) hX.continuous.continuousOn
        (hX.differentiable (by simp)).differentiableOn
        (fun x hx => by rw [interior_Ici] at hx; exact (hc.deriv_pos_right x hx).le)
    exact m3 (mem_Ici.2 le_rfl) (mem_Ici.2 h) h

/-- A function which vanishes on an interval has no other derivative than `0` at the left end
of the interval. -/
theorem eq_zero_of_hasDerivAt_of_forall_mem_Icc {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (h0 : ∀ t ∈ Icc a b, f t = 0) (hd : HasDerivAt f d a) : d = 0 := by
  have h1 : HasDerivWithinAt f 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr h0 (h0 a (left_mem_Icc.2 hab.le))
  exact (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le)).eq_deriv _ hd.hasDerivWithinAt h1

/-! ## The zeros along the middle leg -/

/-- The zeros of a convex combination `P` of the first coordinates of the two needle
configurations of a curl: they lie in `(sa, sb)`, they are simple, and two zeros whose heights
differ by at most `2 w` coincide.  Here the slopes `mE`, `mW` of the height near the turning
points are given as numbers, and `P` as a function. -/
theorem IsCurl.middleLeg_zeros_of_eq {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ)
    {sa sb δf δ₁ rf w mE mW : ℝ} (hsa : sa < sE - 2 * rf) (hsb : sW + 2 * rf < sb)
    (hZ : StrictMonoOn Z (Icc sa sb)) (hδf : 0 < δf) (hδ : δf < δ₁)
    (hδa : δ₁ < X sW - X sa) (hδb : δ₁ < X sb - X sE) (hrf : 0 < rf) (hrρ : 2 * rf ≤ ρ)
    (hXE : ∀ s, |s - sE| ≤ 2 * rf → X sW < X s) (hXW : ∀ s, |s - sW| ≤ 2 * rf → X s < X sE)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hlam01 : ∀ σ, lam σ ∈ Icc (0 : ℝ) 1)
    (hlam1 : ∀ σ, |σ| ≤ rf → lam σ = 1) (hlam0 : ∀ σ, 2 * rf ≤ |σ| → lam σ = 0)
    (hlamL : ∀ σ, σ ≤ 0 → 0 ≤ deriv lam σ) (hlamR : ∀ σ, 0 ≤ σ → deriv lam σ ≤ 0)
    (hmE : 0 < mE) (hmW : 0 < mW)
    (hZE : ∀ s, |s - sE| ≤ ρ → Z s = Z sE + mE * (s - sE))
    (hZW : ∀ s, |s - sW| ≤ ρ → Z s = Z sW + mW * (s - sW))
    (hw : 0 < w) (hwE : 2 * w ≤ mE * rf) (hwW : 2 * w ≤ mW * rf)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {P : ℝ → ℝ}
    (hP : ∀ s, P s = (1 - u) * ((1 - lam (s - sE)) * (X s - X sE - δ₁) + lam (s - sE) * (-δf) +
          2 * δf * hill (mE * (s - sE) / (2 * w))) +
        u * ((1 - lam (s - sW)) * (X s - X sW + δ₁) + lam (s - sW) * δf -
          2 * δf * hill (mW * (s - sW) / (2 * w)))) :
    (∀ s, P s = 0 → sa < s ∧ s < sb ∧ deriv P s ≠ 0) ∧
      ∀ s s', P s = 0 → P s' = 0 → |Z s - Z s'| ≤ 2 * w → s = s' := by
  have hz := hc.zones
  have hρ := hc.radius_pos
  have hX := hc.contDiff_fst
  have hXle : ∀ s, s ≤ sW → X s ≤ X sE := fun s hs => hc.fst_le hs
  have hXge : ∀ s, sE ≤ s → X sW ≤ X s := fun s hs => hc.le_fst hs
  -- the two legs
  obtain ⟨fE, hfE⟩ : ∃ fE : ℝ → ℝ, ∀ s, fE s = (1 - lam (s - sE)) * (X s - X sE - δ₁) +
      lam (s - sE) * (-δf) + 2 * δf * hill (mE * (s - sE) / (2 * w)) := ⟨_, fun _ => rfl⟩
  obtain ⟨fW, hfW⟩ : ∃ fW : ℝ → ℝ, ∀ s, fW s = (1 - lam (s - sW)) * (X s - X sW + δ₁) +
      lam (s - sW) * δf - 2 * δf * hill (mW * (s - sW) / (2 * w)) := ⟨_, fun _ => rfl⟩
  have hP' : ∀ s, P s = (1 - u) * fE s + u * fW s := fun s => by rw [hP s, hfE s, hfW s]
  -- the needles are narrower than the flat parts
  have hhillE : ∀ s, rf ≤ |s - sE| → hill (mE * (s - sE) / (2 * w)) = 0 := by
    intro s hs
    apply hill_of_one_le_abs
    rw [abs_div, abs_mul, abs_of_pos hmE, abs_of_pos (by positivity : (0 : ℝ) < 2 * w),
      le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hs hmE.le
    linarith
  have hhillW : ∀ s, rf ≤ |s - sW| → hill (mW * (s - sW) / (2 * w)) = 0 := by
    intro s hs
    apply hill_of_one_le_abs
    rw [abs_div, abs_mul, abs_of_pos hmW, abs_of_pos (by positivity : (0 : ℝ) < 2 * w),
      le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hs hmW.le
    linarith
  have hfarW : ∀ s, s ≤ sE → 2 * rf ≤ |s - sW| := fun s hs => by
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hfarE : ∀ s, sW ≤ s → 2 * rf ≤ |s - sE| := fun s hs =>
    le_trans (by linarith) (le_abs_self _)
  -- the values of the legs
  have fE_out : ∀ s, 2 * rf ≤ |s - sE| → fE s = X s - X sE - δ₁ := by
    intro s hs
    rw [hfE, hlam0 _ hs, hhillE s (by linarith)]
    ring
  have fW_out : ∀ s, 2 * rf ≤ |s - sW| → fW s = X s - X sW + δ₁ := by
    intro s hs
    rw [hfW, hlam0 _ hs, hhillW s (by linarith)]
    ring
  have fE_in : ∀ s, lam (s - sE) = 1 →
      fE s = δf * (2 * hill (mE * (s - sE) / (2 * w)) - 1) := by
    intro s hs
    rw [hfE, hs]
    ring
  have fW_in : ∀ s, lam (s - sW) = 1 →
      fW s = δf * (1 - 2 * hill (mW * (s - sW) / (2 * w))) := by
    intro s hs
    rw [hfW, hs]
    ring
  have fE_le : ∀ s, s ≤ sW → fE s ≤ δf := by
    intro s hs
    have h1 := hXle s hs
    have h2 := hlam01 (s - sE)
    have h3 := hill_le_one (mE * (s - sE) / (2 * w))
    have h4 := mul_nonneg (sub_nonneg.2 h2.2) (by linarith : (0 : ℝ) ≤ X sE + δ₁ - δf - X s)
    have h5 := mul_nonneg hδf.le (sub_nonneg.2 h3)
    rw [hfE]
    linarith
  have fW_ge : ∀ s, sE ≤ s → -δf ≤ fW s := by
    intro s hs
    have h1 := hXge s hs
    have h2 := hlam01 (s - sW)
    have h3 := hill_le_one (mW * (s - sW) / (2 * w))
    have h4 := mul_nonneg (sub_nonneg.2 h2.2) (by linarith : (0 : ℝ) ≤ X s - X sW + δ₁ - δf)
    have h5 := mul_nonneg hδf.le (sub_nonneg.2 h3)
    rw [hfW]
    linarith
  -- the left leg is below the right leg, and `P` is between them
  have hle : ∀ s, fE s ≤ fW s := by
    intro s
    by_cases h1 : |s - sE| ≤ 2 * rf
    · have h2 := (abs_le.1 h1).2
      have h3 : 2 * rf ≤ |s - sW| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      rw [fW_out s h3]
      have h4 := fE_le s (by linarith)
      have h5 := hXE s h1
      linarith
    · by_cases h2 : |s - sW| ≤ 2 * rf
      · have h3 := (abs_le.1 h2).1
        rw [fE_out s (not_le.1 h1).le]
        have h4 := fW_ge s (by linarith)
        have h5 := hXW s h2
        linarith
      · rw [fE_out s (not_le.1 h1).le, fW_out s (not_le.1 h2).le]
        have h3 := hXle sW le_rfl
        linarith
  have hPge : ∀ s, fE s ≤ P s := fun s => by
    have h1 := mul_nonneg hu.1 (sub_nonneg.2 (hle s))
    rw [hP' s]
    linarith
  have hPle : ∀ s, P s ≤ fW s := fun s => by
    have h1 := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 (hle s))
    rw [hP' s]
    linarith
  -- no zero in the needles
  have hκE : ∀ s, P s = 0 →
      1 / 2 ≤ mE * (s - sE) / (2 * w) * (mE * (s - sE) / (2 * w)) := by
    intro s hs
    by_contra hcon
    have h1 := half_lt_hill_iff.2 (not_le.1 hcon)
    have h2 : |s - sE| < rf := by
      by_contra h3
      rw [hhillE s (not_lt.1 h3)] at h1
      norm_num at h1
    have h4 := fE_in s (hlam1 _ h2.le)
    have h5 := hPge s
    have h6 := mul_pos hδf (by linarith : (0 : ℝ) < 2 * hill (mE * (s - sE) / (2 * w)) - 1)
    linarith
  have hκW : ∀ s, P s = 0 →
      1 / 2 ≤ mW * (s - sW) / (2 * w) * (mW * (s - sW) / (2 * w)) := by
    intro s hs
    by_contra hcon
    have h1 := half_lt_hill_iff.2 (not_le.1 hcon)
    have h2 : |s - sW| < rf := by
      by_contra h3
      rw [hhillW s (not_lt.1 h3)] at h1
      norm_num at h1
    have h4 := fW_in s (hlam1 _ h2.le)
    have h5 := hPle s
    have h6 := mul_pos hδf (by linarith : (0 : ℝ) < 2 * hill (mW * (s - sW) / (2 * w)) - 1)
    linarith
  have hne : ∀ s, P s = 0 → s ≠ sE ∧ s ≠ sW := by
    intro s hs
    constructor
    · intro h
      have h1 := hκE s hs
      rw [h, sub_self, mul_zero, zero_div, mul_zero] at h1
      norm_num at h1
    · intro h
      have h1 := hκW s hs
      rw [h, sub_self, mul_zero, zero_div, mul_zero] at h1
      norm_num at h1
  -- the derivative of `P`
  obtain ⟨AE, hAE⟩ : ∃ AE : ℝ → ℝ, ∀ s, AE s =
      deriv lam (s - sE) * (X sE - X s + δ₁ - δf) := ⟨_, fun _ => rfl⟩
  obtain ⟨BE, hBE⟩ : ∃ BE : ℝ → ℝ, ∀ s, BE s = (1 - lam (s - sE)) * deriv X s :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ → ℝ, ∀ s, CE s =
      δf * mE / w * deriv hill (mE * (s - sE) / (2 * w)) := ⟨_, fun _ => rfl⟩
  obtain ⟨AW, hAW⟩ : ∃ AW : ℝ → ℝ, ∀ s, AW s =
      deriv lam (s - sW) * (X sW - X s - δ₁ + δf) := ⟨_, fun _ => rfl⟩
  obtain ⟨BW, hBW⟩ : ∃ BW : ℝ → ℝ, ∀ s, BW s = (1 - lam (s - sW)) * deriv X s :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨CW, hCW⟩ : ∃ CW : ℝ → ℝ, ∀ s, CW s =
      δf * mW / w * deriv hill (mW * (s - sW) / (2 * w)) := ⟨_, fun _ => rfl⟩
  have hD : ∀ s, HasDerivAt P
      ((1 - u) * (AE s + BE s + CE s) + u * (AW s + BW s - CW s)) s := by
    intro s
    have hXd : HasDerivAt X (deriv X s) s := (hX.differentiable (by simp) s).hasDerivAt
    have hlamd : ∀ s₀ : ℝ, HasDerivAt (fun t => lam (t - s₀)) (deriv lam (s - s₀)) s :=
      fun s₀ => HasDerivAt.comp_sub_const s s₀ (hlam.differentiable (by simp) _).hasDerivAt
    have hhilld : ∀ m s₀ : ℝ, HasDerivAt (fun t => hill (m * (t - s₀) / (2 * w)))
        (deriv hill (m * (s - s₀) / (2 * w)) * (m / (2 * w))) s := by
      intro m s₀
      have h1 : HasDerivAt (fun t : ℝ => m * (t - s₀) / (2 * w)) (m / (2 * w)) s :=
        ((((hasDerivAt_id' s).sub_const s₀).const_mul m).div_const (2 * w)).congr_deriv
          (by ring)
      exact ((contDiff_hill.differentiable (by simp) _).hasDerivAt).comp s h1
    have hE := ((((hlamd sE).const_sub 1).mul ((hXd.sub_const (X sE)).sub_const δ₁)).add
      ((hlamd sE).mul_const (-δf))).add ((hhilld mE sE).const_mul (2 * δf))
    have hW := ((((hlamd sW).const_sub 1).mul ((hXd.sub_const (X sW)).add_const δ₁)).add
      ((hlamd sW).mul_const δf)).sub ((hhilld mW sW).const_mul (2 * δf))
    have hPD := ((hE.const_mul (1 - u)).add (hW.const_mul u)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => hP t)
    refine hPD.congr_deriv ?_
    rw [hAE, hBE, hCE, hAW, hBW, hCW]
    ring
  -- the signs of the terms of the derivative
  have hlam'0 : ∀ σ, lam σ = 0 → deriv lam σ = 0 := fun σ h =>
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
      rw [h]
      exact (hlam01 y).1)
  have hCweak : ∀ m s₀ s : ℝ, 0 < m →
      (s ≤ s₀ → 0 ≤ δf * m / w * deriv hill (m * (s - s₀) / (2 * w))) ∧
        (s₀ ≤ s → δf * m / w * deriv hill (m * (s - s₀) / (2 * w)) ≤ 0) := by
    intro m s₀ s hm
    have hpos : 0 < δf * m / w := by positivity
    constructor
    · intro h
      exact mul_nonneg hpos.le (deriv_hill_nonneg (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith)) (by positivity)))
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (deriv_hill_nonpos (div_nonneg
        (mul_nonneg hm.le (by linarith)) (by positivity)))
  have hCstrict : ∀ m s₀ s : ℝ, 0 < m → hill (m * (s - s₀) / (2 * w)) = 1 / 2 →
      (s < s₀ → 0 < δf * m / w * deriv hill (m * (s - s₀) / (2 * w))) ∧
        (s₀ < s → δf * m / w * deriv hill (m * (s - s₀) / (2 * w)) < 0) := by
    intro m s₀ s hm hh
    have hpos : 0 < δf * m / w := by positivity
    rw [deriv_hill_of_eq_half hh]
    constructor
    · intro h
      have h1 : m * (s - s₀) / (2 * w) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm (by linarith)) (by positivity)
      exact mul_pos hpos (by linarith)
    · intro h
      have h1 : 0 < m * (s - s₀) / (2 * w) :=
        div_pos (mul_pos hm (by linarith)) (by positivity)
      exact mul_neg_of_pos_of_neg hpos (by linarith)
  have hI : ∀ s, s < sE → 0 < deriv X s ∧ 0 ≤ AE s ∧ 0 ≤ BE s ∧ 0 ≤ CE s ∧ AW s = 0 ∧
      BW s = deriv X s ∧ CW s = 0 := by
    intro s hs
    have hX' := hc.deriv_pos_left s hs
    have hl := hlam01 (s - sE)
    have hfar := hfarW s hs.le
    refine ⟨hX', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAE]
      exact mul_nonneg (hlamL _ (by linarith)) (by linarith [hXle s (by linarith)])
    · rw [hBE]
      exact mul_nonneg (by linarith [hl.2]) hX'.le
    · rw [hCE]
      exact (hCweak mE sE s hmE).1 hs.le
    · rw [hAW, hlam'0 _ (hlam0 _ hfar), zero_mul]
    · rw [hBW, hlam0 _ hfar, sub_zero, one_mul]
    · rw [hCW, deriv_hill_of_eq_zero (hhillW s (by linarith)), mul_zero]
  have hII : ∀ s, sE < s → s < sW → deriv X s < 0 ∧ AE s ≤ 0 ∧ BE s ≤ 0 ∧ CE s ≤ 0 ∧
      AW s ≤ 0 ∧ BW s ≤ 0 ∧ 0 ≤ CW s := by
    intro s h1 h2
    have hX' := hc.deriv_neg_mid s h1 h2
    have hl := hlam01 (s - sE)
    have hl' := hlam01 (s - sW)
    refine ⟨hX', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAE]
      exact mul_nonpos_of_nonpos_of_nonneg (hlamR _ (by linarith))
        (by linarith [hXle s h2.le])
    · rw [hBE]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hl.2]) hX'.le
    · rw [hCE]
      exact (hCweak mE sE s hmE).2 h1.le
    · rw [hAW]
      exact mul_nonpos_of_nonneg_of_nonpos (hlamL _ (by linarith))
        (by linarith [hXge s h1.le])
    · rw [hBW]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hl'.2]) hX'.le
    · rw [hCW]
      exact (hCweak mW sW s hmW).1 h2.le
  have hIII : ∀ s, sW < s → 0 < deriv X s ∧ AE s = 0 ∧ BE s = deriv X s ∧ CE s = 0 ∧
      0 ≤ AW s ∧ 0 ≤ BW s ∧ CW s ≤ 0 := by
    intro s hs
    have hX' := hc.deriv_pos_right s hs
    have hl' := hlam01 (s - sW)
    have hfar := hfarE s hs.le
    refine ⟨hX', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hAE, hlam'0 _ (hlam0 _ hfar), zero_mul]
    · rw [hBE, hlam0 _ hfar, sub_zero, one_mul]
    · rw [hCE, deriv_hill_of_eq_zero (hhillE s (by linarith)), mul_zero]
    · rw [hAW]
      exact mul_nonneg_of_nonpos_of_nonpos (hlamR _ (by linarith))
        (by linarith [hXge s (by linarith)])
    · rw [hBW]
      exact mul_nonneg (by linarith [hl'.2]) hX'.le
    · rw [hCW]
      exact (hCweak mW sW s hmW).2 hs.le
  -- the derivative of a single leg at a zero
  have hhalfE : ∀ s, fE s = 0 → lam (s - sE) = 1 →
      hill (mE * (s - sE) / (2 * w)) = 1 / 2 := by
    intro s hfs hl
    have h := fE_in s hl
    rw [hfs] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' hδf.ne'
    · linarith
  have hhalfW : ∀ s, fW s = 0 → lam (s - sW) = 1 →
      hill (mW * (s - sW) / (2 * w)) = 1 / 2 := by
    intro s hfs hl
    have h := fW_in s hl
    rw [hfs] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' hδf.ne'
    · linarith
  have hEstrict : ∀ s, fE s = 0 → (s < sE → 0 < AE s + BE s + CE s) ∧
      (sE < s → s < sW → AE s + BE s + CE s < 0) := by
    intro s hfs
    constructor
    · intro hs
      obtain ⟨hX', h1, h2, h3, -⟩ := hI s hs
      by_cases hl : lam (s - sE) = 1
      · have h4 := (hCstrict mE sE s hmE (hhalfE s hfs hl)).1 hs
        rw [← hCE] at h4
        linarith
      · have h4 : 0 < BE s := by
          rw [hBE]
          exact mul_pos (sub_pos.2 (lt_of_le_of_ne (hlam01 _).2 hl)) hX'
        linarith
    · intro hs1 hs2
      obtain ⟨hX', h1, h2, h3, -⟩ := hII s hs1 hs2
      by_cases hl : lam (s - sE) = 1
      · have h4 := (hCstrict mE sE s hmE (hhalfE s hfs hl)).2 hs1
        rw [← hCE] at h4
        linarith
      · have h4 : BE s < 0 := by
          rw [hBE]
          exact mul_neg_of_pos_of_neg (sub_pos.2 (lt_of_le_of_ne (hlam01 _).2 hl)) hX'
        linarith
  have hWstrict : ∀ s, fW s = 0 → (sE < s → s < sW → AW s + BW s - CW s < 0) ∧
      (sW < s → 0 < AW s + BW s - CW s) := by
    intro s hfs
    constructor
    · intro hs1 hs2
      obtain ⟨hX', -, -, -, h4, h5, h6⟩ := hII s hs1 hs2
      by_cases hl : lam (s - sW) = 1
      · have h7 := (hCstrict mW sW s hmW (hhalfW s hfs hl)).1 hs2
        rw [← hCW] at h7
        linarith
      · have h7 : BW s < 0 := by
          rw [hBW]
          exact mul_neg_of_pos_of_neg (sub_pos.2 (lt_of_le_of_ne (hlam01 _).2 hl)) hX'
        linarith
    · intro hs
      obtain ⟨hX', -, -, -, h4, h5, h6⟩ := hIII s hs
      by_cases hl : lam (s - sW) = 1
      · have h7 := (hCstrict mW sW s hmW (hhalfW s hfs hl)).2 hs
        rw [← hCW] at h7
        linarith
      · have h7 : 0 < BW s := by
          rw [hBW]
          exact mul_pos (sub_pos.2 (lt_of_le_of_ne (hlam01 _).2 hl)) hX'
        linarith
  -- the zeros are simple
  have hDne : ∀ s, P s = 0 →
      (1 - u) * (AE s + BE s + CE s) + u * (AW s + BW s - CW s) ≠ 0 := by
    intro s hPs
    obtain ⟨hsE, hsW⟩ := hne s hPs
    have hPs' := hP' s
    rw [hPs] at hPs'
    rcases lt_or_gt_of_ne hsE with h1 | h1
    · obtain ⟨hX', a1, a2, a3, a4, a5, a6⟩ := hI s h1
      rw [a4, a5, a6]
      apply ne_of_gt
      rcases hu.1.eq_or_lt with hu0 | hu0
      · rw [← hu0] at hPs'
        have h3 := (hEstrict s (by linarith)).1 h1
        rw [← hu0]
        linarith
      · have h3 := mul_nonneg (sub_nonneg.2 hu.2) (add_nonneg (add_nonneg a1 a2) a3)
        have h4 := mul_pos hu0 hX'
        linarith
    · rcases lt_or_gt_of_ne hsW with h2 | h2
      · obtain ⟨hX', a1, a2, a3, a4, a5, a6⟩ := hII s h1 h2
        apply ne_of_lt
        have hzone : 2 * rf ≤ |s - sE| ∨ 2 * rf ≤ |s - sW| := by
          by_contra hcon
          rw [not_or, not_le, not_le] at hcon
          have h3 := (abs_lt.1 hcon.1).2
          have h4 := (abs_lt.1 hcon.2).1
          linarith
        rcases hzone with hz1 | hz1
        · have hBE' : BE s = deriv X s := by rw [hBE, hlam0 _ hz1, sub_zero, one_mul]
          rcases hu.2.eq_or_lt with hu1 | hu1
          · rw [hu1] at hPs'
            have h3 := (hWstrict s (by linarith)).1 h1 h2
            rw [hu1]
            linarith
          · have e1 := mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 a1)
            have e2 := mul_pos (sub_pos.2 hu1) (neg_pos.2 hX')
            have e3 := mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 a3)
            have e4 := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ -(AW s + BW s - CW s))
            rw [hBE']
            linarith
        · have hBW' : BW s = deriv X s := by rw [hBW, hlam0 _ hz1, sub_zero, one_mul]
          rcases hu.1.eq_or_lt with hu0 | hu0
          · rw [← hu0] at hPs'
            have h3 := (hEstrict s (by linarith)).2 h1 h2
            rw [← hu0]
            linarith
          · have e1 := mul_nonneg (sub_nonneg.2 hu.2)
              (by linarith : (0 : ℝ) ≤ -(AE s + BE s + CE s))
            have e2 := mul_pos hu0 (neg_pos.2 hX')
            have e3 := mul_nonneg hu.1 (neg_nonneg.2 a4)
            have e4 := mul_nonneg hu.1 a6
            rw [hBW']
            linarith
      · obtain ⟨hX', a1, a2, a3, a4, a5, a6⟩ := hIII s h2
        rw [a1, a2, a3]
        apply ne_of_gt
        rcases hu.2.eq_or_lt with hu1 | hu1
        · rw [hu1] at hPs'
          have h3 := (hWstrict s (by linarith)).2 h2
          rw [hu1]
          linarith
        · have h3 := mul_pos (sub_pos.2 hu1) hX'
          have h4 := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ AW s + BW s - CW s)
          linarith
  -- `P` is monotone on each of the three parts of the line
  have hPdiff : Differentiable ℝ P := fun s => (hD s).differentiableAt
  have monoI : MonotoneOn P (Iic sE) :=
    monotoneOn_of_deriv_nonneg (convex_Iic sE) hPdiff.continuous.continuousOn
      hPdiff.differentiableOn (fun s hs => by
        rw [interior_Iic] at hs
        obtain ⟨hX', a1, a2, a3, a4, a5, a6⟩ := hI s hs
        have h3 := mul_nonneg (sub_nonneg.2 hu.2) (add_nonneg (add_nonneg a1 a2) a3)
        have h4 := mul_nonneg hu.1 hX'.le
        rw [(hD s).deriv, a4, a5, a6]
        linarith)
  have antiII : AntitoneOn P (Icc sE sW) :=
    antitoneOn_of_deriv_nonpos (convex_Icc sE sW) hPdiff.continuous.continuousOn
      hPdiff.differentiableOn (fun s hs => by
        rw [interior_Icc] at hs
        obtain ⟨hX', a1, a2, a3, a4, a5, a6⟩ := hII s hs.1 hs.2
        have h3 := mul_nonneg (sub_nonneg.2 hu.2)
          (by linarith : (0 : ℝ) ≤ -(AE s + BE s + CE s))
        have h4 := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ -(AW s + BW s - CW s))
        rw [(hD s).deriv]
        linarith)
  have monoIII : MonotoneOn P (Ici sW) :=
    monotoneOn_of_deriv_nonneg (convex_Ici sW) hPdiff.continuous.continuousOn
      hPdiff.differentiableOn (fun s hs => by
        rw [interior_Ici] at hs
        obtain ⟨hX', a1, a2, a3, a4, a5, a6⟩ := hIII s hs
        have h3 := mul_nonneg (sub_nonneg.2 hu.2) hX'.le
        have h4 := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ AW s + BW s - CW s)
        rw [(hD s).deriv, a1, a2, a3]
        linarith)
  -- the zeros lie in `(sa, sb)`
  have hmem : ∀ s, P s = 0 → sa < s ∧ s < sb := by
    intro s hs
    constructor
    · by_contra hcon
      have h1 := monoI (mem_Iic.2 (by linarith : s ≤ sE)) (mem_Iic.2 (by linarith : sa ≤ sE))
        (not_lt.1 hcon)
      have h2 := hPle sa
      rw [fW_out sa (hfarW sa (by linarith))] at h2
      linarith
    · by_contra hcon
      have h1 := monoIII (mem_Ici.2 (by linarith : sW ≤ sb)) (mem_Ici.2 (by linarith : sW ≤ s))
        (not_lt.1 hcon)
      have h2 := hPge sb
      rw [fE_out sb (hfarE sb (by linarith))] at h2
      linarith
  -- the heights of the zeros
  have hsq : ∀ m x : ℝ, 0 < m → 1 / 2 ≤ m * x / (2 * w) * (m * x / (2 * w)) → 0 < x →
      w < m * x := by
    intro m x hm hk hx
    have e : m * x / (2 * w) * (m * x / (2 * w)) = (m * x) ^ 2 / (4 * w ^ 2) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)] at hk
    by_contra hcon
    have h3 := not_lt.1 hcon
    have h4 : 0 < m * x := mul_pos hm hx
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (by linarith : (0 : ℝ) ≤ w + m * x), mul_pos hw hw]
  have hHE : ∀ s, P s = 0 → (s < sE → Z s < Z sE - w) ∧ (sE < s → Z sE + w < Z s) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    have hk := hκE s hs
    constructor
    · intro hlt
      by_cases hr : sE - s ≤ rf
      · have ha := hZE s (by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith)
        have hx := hsq mE (sE - s) hmE (by
          rw [show mE * (sE - s) / (2 * w) = -(mE * (s - sE) / (2 * w)) by ring, neg_mul_neg]
          exact hk) (by linarith)
        rw [ha]
        linarith
      · have h3 : s < sE - rf := by linarith [not_le.1 hr]
        have h4 := hZ ⟨h1.le, h2.le⟩ ⟨by linarith, by linarith⟩ h3
        have ha := hZE (sE - rf) (by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith)
        rw [ha] at h4
        linarith
    · intro hlt
      by_cases hr : s - sE ≤ rf
      · have ha := hZE s (by
          rw [abs_of_pos (by linarith)]
          linarith)
        have hx := hsq mE (s - sE) hmE hk (by linarith)
        rw [ha]
        linarith
      · have h3 : sE + rf < s := by linarith [not_le.1 hr]
        have h4 := hZ ⟨by linarith, by linarith⟩ ⟨h1.le, h2.le⟩ h3
        have ha := hZE (sE + rf) (by
          rw [abs_of_pos (by linarith)]
          linarith)
        rw [ha] at h4
        linarith
  have hHW : ∀ s, P s = 0 → (s < sW → Z s < Z sW - w) ∧ (sW < s → Z sW + w < Z s) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    have hk := hκW s hs
    constructor
    · intro hlt
      by_cases hr : sW - s ≤ rf
      · have ha := hZW s (by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith)
        have hx := hsq mW (sW - s) hmW (by
          rw [show mW * (sW - s) / (2 * w) = -(mW * (s - sW) / (2 * w)) by ring, neg_mul_neg]
          exact hk) (by linarith)
        rw [ha]
        linarith
      · have h3 : s < sW - rf := by linarith [not_le.1 hr]
        have h4 := hZ ⟨h1.le, h2.le⟩ ⟨by linarith, by linarith⟩ h3
        have ha := hZW (sW - rf) (by
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith)
        rw [ha] at h4
        linarith
    · intro hlt
      by_cases hr : s - sW ≤ rf
      · have ha := hZW s (by
          rw [abs_of_pos (by linarith)]
          linarith)
        have hx := hsq mW (s - sW) hmW hk (by linarith)
        rw [ha]
        linarith
      · have h3 : sW + rf < s := by linarith [not_le.1 hr]
        have h4 := hZ ⟨by linarith, by linarith⟩ ⟨h1.le, h2.le⟩ h3
        have ha := hZW (sW + rf) (by
          rw [abs_of_pos (by linarith)]
          linarith)
        rw [ha] at h4
        linarith
  -- conclusion
  refine ⟨fun s hs => ⟨(hmem s hs).1, (hmem s hs).2, by
    rw [(hD s).deriv]
    exact hDne s hs⟩, ?_⟩
  have main : ∀ s s', P s = 0 → P s' = 0 → |Z s - Z s'| ≤ 2 * w → s < s' → False := by
    intro s s' hs hs' hZZ hlt
    obtain ⟨hsE, hsW⟩ := hne s hs
    obtain ⟨hs'E, hs'W⟩ := hne s' hs'
    have same : (∀ t ∈ Icc s s', P t = 0) → False := fun h0 =>
      hDne s hs (eq_zero_of_hasDerivAt_of_forall_mem_Icc hlt h0 (hD s))
    have hab := abs_le.1 hZZ
    rcases lt_or_gt_of_ne hsE with h1 | h1
    · rcases lt_or_gt_of_ne hs'E with h2 | h2
      · apply same
        intro t ht
        have ht1 := monoI (mem_Iic.2 h1.le) (mem_Iic.2 (by linarith [ht.2])) ht.1
        have ht2 := monoI (mem_Iic.2 (by linarith [ht.2])) (mem_Iic.2 h2.le) ht.2
        linarith
      · have h3 := (hHE s hs).1 h1
        have h4 := (hHE s' hs').2 h2
        linarith
    · rcases lt_or_gt_of_ne hs'W with h2 | h2
      · apply same
        intro t ht
        have ht1 := antiII ⟨h1.le, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1
        have ht2 := antiII ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by linarith, h2.le⟩ ht.2
        linarith
      · rcases lt_or_gt_of_ne hsW with h3 | h3
        · have h4 := (hHW s hs).1 h3
          have h5 := (hHW s' hs').2 h2
          linarith
        · apply same
          intro t ht
          have ht1 := monoIII (mem_Ici.2 h3.le) (mem_Ici.2 (by linarith [ht.1])) ht.1
          have ht2 := monoIII (mem_Ici.2 (by linarith [ht.1])) (mem_Ici.2 h2.le) ht.2
          linarith
  intro s s' hs hs' hZZ
  rcases lt_trichotomy s s' with h | h | h
  · exact (main s s' hs hs' hZZ h).elim
  · exact h
  · exact (main s' s hs' hs (by rwa [abs_sub_comm]) h).elim

/-- **The zeros along the middle leg of the passage of a curl through the wall.**  `XE` is the
first coordinate along the curl placed with its first turning point at the distance `δ₁` on the
left of the wall, flattened to the plane `x = -δf` near the turning point (cut-off `lam`, `1`
for `|σ| ≤ rf`, `0` for `|σ| ≥ 2 rf`) and with the needle of size `4 w` pushed through the wall
there; `XW` is the same at the second turning point, from the right.  For every `u ∈ [0, 1]`
the zeros of the function `(1 - u) XE + u XW` lie in `(sa, sb)` and are simple, and two zeros
whose heights differ by at most `2 w` coincide. -/
theorem IsCurl.middleLeg_zeros {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ} (hc : IsCurl X Y Z sE sW ρ)
    {sa sb δf δ₁ rf w : ℝ} (hsa : sa < sE - 2 * rf) (hsb : sW + 2 * rf < sb)
    (hZ : StrictMonoOn Z (Icc sa sb)) (hδf : 0 < δf) (hδ : δf < δ₁)
    (hδa : δ₁ < X sW - X sa) (hδb : δ₁ < X sb - X sE) (hrf : 0 < rf) (hrρ : 2 * rf ≤ ρ)
    (hXE : ∀ s, |s - sE| ≤ 2 * rf → X sW < X s) (hXW : ∀ s, |s - sW| ≤ 2 * rf → X s < X sE)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hlam01 : ∀ σ, lam σ ∈ Icc (0 : ℝ) 1)
    (hlam1 : ∀ σ, |σ| ≤ rf → lam σ = 1) (hlam0 : ∀ σ, 2 * rf ≤ |σ| → lam σ = 0)
    (hlamL : ∀ σ, σ ≤ 0 → 0 ≤ deriv lam σ) (hlamR : ∀ σ, 0 ≤ σ → deriv lam σ ≤ 0)
    (hw : 0 < w) (hwE : 2 * w ≤ deriv Z sE * rf) (hwW : 2 * w ≤ deriv Z sW * rf)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ s, (1 - u) * ((1 - lam (s - sE)) * (X s - X sE - δ₁) + lam (s - sE) * (-δf) +
          2 * δf * hill (deriv Z sE * (s - sE) / (2 * w))) +
        u * ((1 - lam (s - sW)) * (X s - X sW + δ₁) + lam (s - sW) * δf -
          2 * δf * hill (deriv Z sW * (s - sW) / (2 * w))) = 0 →
      sa < s ∧ s < sb ∧
      deriv (fun s => (1 - u) * ((1 - lam (s - sE)) * (X s - X sE - δ₁) + lam (s - sE) * (-δf) +
          2 * δf * hill (deriv Z sE * (s - sE) / (2 * w))) +
        u * ((1 - lam (s - sW)) * (X s - X sW + δ₁) + lam (s - sW) * δf -
          2 * δf * hill (deriv Z sW * (s - sW) / (2 * w)))) s ≠ 0) ∧
    ∀ s s', (1 - u) * ((1 - lam (s - sE)) * (X s - X sE - δ₁) + lam (s - sE) * (-δf) +
          2 * δf * hill (deriv Z sE * (s - sE) / (2 * w))) +
        u * ((1 - lam (s - sW)) * (X s - X sW + δ₁) + lam (s - sW) * δf -
          2 * δf * hill (deriv Z sW * (s - sW) / (2 * w))) = 0 →
      (1 - u) * ((1 - lam (s' - sE)) * (X s' - X sE - δ₁) + lam (s' - sE) * (-δf) +
          2 * δf * hill (deriv Z sE * (s' - sE) / (2 * w))) +
        u * ((1 - lam (s' - sW)) * (X s' - X sW + δ₁) + lam (s' - sW) * δf -
          2 * δf * hill (deriv Z sW * (s' - sW) / (2 * w))) = 0 →
      |Z s - Z s'| ≤ 2 * w → s = s' :=
  hc.middleLeg_zeros_of_eq hsa hsb hZ hδf hδ hδa hδb hrf hrρ hXE hXW hlam hlam01 hlam1 hlam0
    hlamL hlamR hc.deriv_height_pos.1 hc.deriv_height_pos.2 (fun s hs => (hc.affine_fst s hs).2)
    (fun s hs => (hc.affine_snd s hs).2) hw hwE hwW hu
    (P := fun s => (1 - u) * ((1 - lam (s - sE)) * (X s - X sE - δ₁) + lam (s - sE) * (-δf) +
          2 * δf * hill (deriv Z sE * (s - sE) / (2 * w))) +
        u * ((1 - lam (s - sW)) * (X s - X sW + δ₁) + lam (s - sW) * δf -
          2 * δf * hill (deriv Z sW * (s - sW) / (2 * w)))) (fun _ => rfl)

end Skein.KRel

end
