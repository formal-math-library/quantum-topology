/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.TwistCurl

/-!
# The fields which turn a twist into a curl

A full turn of a straight band is turned into a curl through four families of bands
`(x, t) ↦ K u x + t • F u x` given in a wall chart: the heights of the curl are put on the
straight core; the twisted field is replaced by the field of the curl, the blackboard field
`cos ϖ e_z + sin ϖ (-Y', X', 0)` turned by an angle `ϖ`; the core is unfolded into the curl;
and the angle is brought to zero.  This file proves the pointwise facts which make these
families families of germs, for any curl: the field is never parallel to the velocity of the
core, and the cores of the unfolding are injective.

## Main results

* `Skein.KRel.injective_fderiv_add_smul`: the band `(x, t) ↦ K x + t • F x` is an immersion
  along its core where the field is not parallel to the velocity.
* `Skein.KRel.IsCurl.eq_of_unfold_eq`: the cores of the unfolding are injective.
* `Skein.KRel.IsCurl.straight_mix_ne_zero`: on the straight core, no vector of the segment from
  the twisted field to the field of the curl is parallel to the velocity.
* `Skein.KRel.IsCurl.linearIndependent_unfold`: along the unfolding the field of the curl is
  never parallel to the velocity.
* `Skein.KRel.IsCurl.linearIndependent_turn`: on the curl the blackboard field turned by any
  angle is never parallel to the velocity.
-/

open scoped ContDiff Topology
open Set Function Real

namespace Skein.KRel

/-! ### Bands given by a core and a field -/

/-- The band `(x, t) ↦ K x + t • F x` is an immersion at the point `(x, 0)` of its core if the
field `F x` is not parallel to the velocity of the core. -/
theorem injective_fderiv_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K F : ℝ → V} {x : ℝ} (hK : DifferentiableAt ℝ K x) (hF : DifferentiableAt ℝ F x)
    (h : LinearIndependent ℝ ![deriv K x, F x]) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => K p.1 + p.2 • F p.1) (x, 0)) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => K p.1)
      ((fderiv ℝ K x).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (x, 0) :=
    hK.hasFDerivAt.comp (x, 0) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => F p.1)
      ((fderiv ℝ F x).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (x, 0) :=
    hF.hasFDerivAt.comp (x, 0) hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => K p.1 + p.2 • F p.1) _ (x, 0) :=
    h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, 0))).smul h2)
  rw [h3.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have hp' : p.1 • deriv K x + p.2 • F x = 0 := by
    simpa using hp
  obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h _ _ hp'
  exact Prod.ext ha hb

/-- Two vectors of space are linearly independent as soon as one of the coordinates of their
vector product does not vanish. -/
theorem linearIndependent_pair_of_cross_ne {T V : EuclideanSpace ℝ (Fin 3)}
    (h : T 1 * V 2 - T 2 * V 1 ≠ 0 ∨ T 2 * V 0 - T 0 * V 2 ≠ 0 ∨ T 0 * V 1 - T 1 * V 0 ≠ 0) :
    LinearIndependent ℝ ![T, V] := by
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h0 : x * T 0 + y * V 0 = 0 := by simpa using congrArg (fun w => w 0) hxy
  have h1 : x * T 1 + y * V 1 = 0 := by simpa using congrArg (fun w => w 1) hxy
  have h2 : x * T 2 + y * V 2 = 0 := by simpa using congrArg (fun w => w 2) hxy
  have hx0 : x * (T 1 * V 2 - T 2 * V 1) = 0 := by linear_combination V 2 * h1 - V 1 * h2
  have hx1 : x * (T 2 * V 0 - T 0 * V 2) = 0 := by linear_combination V 0 * h2 - V 2 * h0
  have hx2 : x * (T 0 * V 1 - T 1 * V 0) = 0 := by linear_combination V 1 * h0 - V 0 * h1
  have hy0 : y * (T 1 * V 2 - T 2 * V 1) = 0 := by linear_combination T 1 * h2 - T 2 * h1
  have hy1 : y * (T 2 * V 0 - T 0 * V 2) = 0 := by linear_combination T 2 * h0 - T 0 * h2
  have hy2 : y * (T 0 * V 1 - T 1 * V 0) = 0 := by linear_combination T 0 * h1 - T 1 * h0
  rcases h with h | h | h
  · exact ⟨(mul_eq_zero.1 hx0).resolve_right h, (mul_eq_zero.1 hy0).resolve_right h⟩
  · exact ⟨(mul_eq_zero.1 hx1).resolve_right h, (mul_eq_zero.1 hy1).resolve_right h⟩
  · exact ⟨(mul_eq_zero.1 hx2).resolve_right h, (mul_eq_zero.1 hy2).resolve_right h⟩

namespace IsCurl

variable {X Y Z : ℝ → ℝ} {sE sW ρ : ℝ}

/-! ### The shadow of a curl -/

/-- The first coordinate of a curl is stationary at the first turning point. -/
theorem deriv_fst_sE (h : IsCurl X Y Z sE sW ρ) : deriv X sE = 0 := by
  refine IsLocalMax.deriv_eq_zero ?_
  filter_upwards [Iic_mem_nhds h.sE_lt_sW] with s hs
  exact h.fst_le_fst_sE hs

/-- The first coordinate of a curl is stationary at the second turning point. -/
theorem deriv_fst_sW (h : IsCurl X Y Z sE sW ρ) : deriv X sW = 0 := by
  refine IsLocalMin.deriv_eq_zero ?_
  filter_upwards [Ici_mem_nhds h.sE_lt_sW] with s hs
  exact h.fst_sW_le_fst hs

/-- The shadow of a curl is immersed. -/
theorem deriv_fst_ne_zero_or (h : IsCurl X Y Z sE sW ρ) (s : ℝ) :
    deriv X s ≠ 0 ∨ deriv Y s ≠ 0 := by
  rcases lt_trichotomy s sE with h1 | h1 | h1
  · exact Or.inl (h.deriv_pos_left s h1).ne'
  · rw [h1]
    exact Or.inr h.deriv_snd_ne.1
  rcases lt_trichotomy s sW with h2 | h2 | h2
  · exact Or.inl (h.deriv_neg_mid s h1 h2).ne
  · rw [h2]
    exact Or.inr h.deriv_snd_ne.2
  · exact Or.inl (h.deriv_pos_right s h2).ne'

/-! ### The four families -/

/-- **The unfolding has injective cores.**  At every time `u` of `[0, 1]` the first coordinate
`(1 - u) s + u X s` and the height `Z s` together determine the parameter. -/
theorem eq_of_unfold_eq (h : IsCurl X Y Z sE sW ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {s s' : ℝ} (hX : (1 - u) * s + u * X s = (1 - u) * s' + u * X s') (hZ : Z s = Z s') :
    s = s' := by
  obtain ⟨sa, sb, hsa, hsb, hXa, hXb, hmono⟩ := h.height
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  -- a convex combination of two strict inequalities
  have combo : ∀ {p q A B : ℝ}, p < q → A < B →
      (1 - u) * p + u * A < (1 - u) * q + u * B := by
    intro p q A B hpq hAB
    rcases le_total u (1 / 2) with hu2 | hu2
    · have h1 : 0 < (1 - u) * (q - p) := mul_pos (by linarith) (sub_pos.2 hpq)
      have h2 : 0 ≤ u * (B - A) := mul_nonneg hu.1 (sub_pos.2 hAB).le
      linarith
    · have h1 : 0 ≤ (1 - u) * (q - p) := mul_nonneg hu1 (sub_pos.2 hpq).le
      have h2 : 0 < u * (B - A) := mul_pos (by linarith) (sub_pos.2 hAB)
      linarith
  have key : ∀ {a b : ℝ}, a < b → (1 - u) * a + u * X a = (1 - u) * b + u * X b →
      Z a = Z b → False := by
    intro a b hab hXab hZab
    by_cases ha : a < sa
    · by_cases hb : b ≤ sE
      · exact (combo hab (h.strictMonoOn_Iic (hab.le.trans hb) hb hab)).ne hXab
      · have hb' : sE ≤ b := (not_le.1 hb).le
        have h1 := combo ha (h.strictMonoOn_Iic (ha.le.trans hsa.le) hsa.le ha)
        have h2 := combo hsa hXa
        have h3 : (1 - u) * sE + u * X sW ≤ (1 - u) * b + u * X b :=
          add_le_add (mul_le_mul_of_nonneg_left hb' hu1)
            (mul_le_mul_of_nonneg_left (h.fst_sW_le_fst hb') hu.1)
        linarith
    · have ha' : sa ≤ a := not_lt.1 ha
      by_cases hb : b ≤ sb
      · exact (hmono ⟨ha', hab.le.trans hb⟩ ⟨ha'.trans hab.le, hb⟩ hab).ne hZab
      · have hb' : sb < b := not_le.1 hb
        by_cases haW : sW ≤ a
        · exact (combo hab (h.strictMonoOn_Ici haW (haW.trans hab.le) hab)).ne hXab
        · have haW' : a ≤ sW := (not_le.1 haW).le
          have h1 : (1 - u) * a + u * X a ≤ (1 - u) * sW + u * X sE :=
            add_le_add (mul_le_mul_of_nonneg_left haW' hu1)
              (mul_le_mul_of_nonneg_left (h.fst_le_fst_sE haW') hu.1)
          have h2 := combo hsb hXb
          have h3 := combo hb' (h.strictMonoOn_Ici hsb.le (hsb.le.trans hb'.le) hb')
          linarith
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exact (key hlt hX hZ).elim
  · exact heq
  · exact (key hgt hX.symm hZ.symm).elim

/-- **The mix on the straight core.**  On the straight core with the heights of the curl,
velocity `(1, 0, Z')`, no vector of the segment from the field `(0, sin β, cos β)` to the field
`cos ϖ e_z + sin ϖ (-Y', X', 0)` is a multiple of the velocity: its class modulo the velocity,
read in the last two coordinates, is not zero.  Here the second coordinate of the curl
decreases at the first turning point and increases at the second one, the angle `ϖ` lies in
`[0, π / 2]` and is `π / 2` between the turning points, and the angle `β` lies in `[0, π)`
before the first turning point, is `π` there, lies in `(π, 2 π)` between the turning points
and is `2 π` from the second one on. -/
theorem straight_mix_ne_zero (h : IsCurl X Y Z sE sW ρ) (hE : deriv Y sE < 0)
    (hW : 0 < deriv Y sW) {ϖ β : ℝ → ℝ} (hϖ : ∀ s, ϖ s ∈ Icc 0 (π / 2))
    (hϖm : ∀ s ∈ Icc sE sW, ϖ s = π / 2) (hβL : ∀ s, s < sE → β s ∈ Ico 0 π) (hβE : β sE = π)
    (hβM : ∀ s ∈ Ioo sE sW, β s ∈ Ioo π (2 * π)) (hβR : ∀ s, sW ≤ s → β s = 2 * π)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (1 - u) * sin (β s) + u * (sin (ϖ s) * deriv X s) ≠ 0 ∨
      (1 - u) * cos (β s) + u * (cos (ϖ s) + sin (ϖ s) * deriv Y s * deriv Z s) ≠ 0 := by
  have hpi := Real.pi_pos
  have hu1 : 0 ≤ 1 - u := by linarith [hu.2]
  have hsϖ : 0 ≤ sin (ϖ s) :=
    sin_nonneg_of_nonneg_of_le_pi (hϖ s).1 (by linarith [(hϖ s).2])
  have hcϖ : sin (ϖ s) = 0 → cos (ϖ s) = 1 := by
    intro h0
    have : ϖ s = 0 := by
      by_contra hne
      have hpos : 0 < ϖ s := lt_of_le_of_ne (hϖ s).1 (Ne.symm hne)
      exact (sin_pos_of_pos_of_lt_pi hpos (by linarith [(hϖ s).2])).ne' h0
    rw [this, cos_zero]
  -- where the first coordinate increases and the first field points to the positive side
  have outer : 0 < deriv X s → 0 ≤ sin (β s) → (sin (β s) = 0 → cos (β s) = 1) →
      ((1 - u) * sin (β s) + u * (sin (ϖ s) * deriv X s) ≠ 0 ∨
        (1 - u) * cos (β s) + u * (cos (ϖ s) + sin (ϖ s) * deriv Y s * deriv Z s) ≠ 0) := by
    intro hX hsβ hcβ
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    have t1 : 0 ≤ (1 - u) * sin (β s) := mul_nonneg hu1 hsβ
    have t2 : 0 ≤ u * (sin (ϖ s) * deriv X s) := mul_nonneg hu.1 (mul_nonneg hsϖ hX.le)
    have z1 : (1 - u) * sin (β s) = 0 := by linarith
    have z2 : u * sin (ϖ s) * deriv X s = 0 := by
      rw [mul_assoc]
      linarith
    have z2' : u * sin (ϖ s) = 0 := (mul_eq_zero.1 z2).resolve_right hX.ne'
    have e1 : (1 - u) * cos (β s) = 1 - u := by
      rcases mul_eq_zero.1 z1 with h0 | h0
      · rw [h0, zero_mul]
      · rw [hcβ h0, mul_one]
    have e2 : u * cos (ϖ s) = u := by
      rcases mul_eq_zero.1 z2' with h0 | h0
      · rw [h0, zero_mul]
      · rw [hcϖ h0, mul_one]
    have e3 : (1 - u) * cos (β s) + u * (cos (ϖ s) + sin (ϖ s) * deriv Y s * deriv Z s) = 1 := by
      linear_combination e1 + e2 + deriv Y s * deriv Z s * z2'
    rw [e3] at c2
    exact one_ne_zero c2
  rcases lt_trichotomy s sE with h1 | h1 | h1
  · -- before the first turning point
    obtain ⟨b0, b1⟩ := hβL s h1
    refine outer (h.deriv_pos_left s h1) (sin_nonneg_of_nonneg_of_le_pi b0 b1.le) fun h0 => ?_
    have : β s = 0 := by
      by_contra hne
      exact (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne b0 (Ne.symm hne)) b1).ne' h0
    rw [this, cos_zero]
  · -- at the first turning point both fields point down
    right
    rw [h1, hβE, cos_pi, hϖm sE (left_mem_Icc.2 h.sE_lt_sW.le), cos_pi_div_two, sin_pi_div_two]
    have hYZ : deriv Y sE * deriv Z sE < 0 := mul_neg_of_neg_of_pos hE h.deriv_height_pos.1
    have hlt : (1 - u) * -1 + u * (0 + 1 * deriv Y sE * deriv Z sE) < 0 := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]
        norm_num
      · nlinarith [mul_neg_of_pos_of_neg h0 hYZ]
    exact hlt.ne
  rcases lt_trichotomy s sW with h2 | h2 | h2
  · -- between the turning points both fields point to the negative side
    left
    obtain ⟨b0, b1⟩ := hβM s ⟨h1, h2⟩
    have hsβ : sin (β s) < 0 := by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    rw [hϖm s ⟨h1.le, h2.le⟩, sin_pi_div_two, one_mul]
    have hX := h.deriv_neg_mid s h1 h2
    have hlt : (1 - u) * sin (β s) + u * deriv X s < 0 := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]
        simpa using hsβ
      · nlinarith [mul_neg_of_pos_of_neg h0 hX, mul_nonneg hu1 (neg_nonneg.2 hsβ.le)]
    exact hlt.ne
  · -- at the second turning point both fields point up
    right
    rw [h2, hβR sW le_rfl, cos_two_pi, hϖm sW (right_mem_Icc.2 h.sE_lt_sW.le), cos_pi_div_two,
      sin_pi_div_two]
    have hYZ : 0 < deriv Y sW * deriv Z sW := mul_pos hW h.deriv_height_pos.2
    have hlt : 0 < (1 - u) * 1 + u * (0 + 1 * deriv Y sW * deriv Z sW) := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]
        norm_num
      · nlinarith [mul_pos h0 hYZ]
    exact hlt.ne'
  · -- after the second turning point
    refine outer (h.deriv_pos_right s h2) ?_ fun _ => ?_
    · rw [hβR s h2.le, sin_two_pi]
    · rw [hβR s h2.le, cos_two_pi]

/-- **The unfolding.**  Along the unfolding of the curl, velocity
`((1 - u) + u X', u Y', Z')`, the field `cos ϖ e_z + sin ϖ (-Y', X', 0)` is never a multiple
of the velocity, if the angle `ϖ` is `π / 2` between the turning points and the height
increases there. -/
theorem linearIndependent_unfold (h : IsCurl X Y Z sE sW ρ)
    (hZ : ∀ s ∈ Icc sE sW, 0 < deriv Z s) {ϖ : ℝ → ℝ} (hϖm : ∀ s ∈ Icc sE sW, ϖ s = π / 2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    LinearIndependent ℝ
      ![(!₂[1 - u + u * deriv X s, u * deriv Y s, deriv Z s] : EuclideanSpace ℝ (Fin 3)),
        !₂[-(sin (ϖ s) * deriv Y s), sin (ϖ s) * deriv X s, cos (ϖ s)]] := by
  refine linearIndependent_pair_of_cross_ne ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  by_cases hs : s ∈ Icc sE sW
  · -- on the fold the field is horizontal and the height increases
    rw [hϖm s hs, sin_pi_div_two, cos_pi_div_two]
    have hz := hZ s hs
    rcases h.deriv_fst_ne_zero_or s with hx | hy
    · left
      rw [mul_zero, zero_sub, one_mul, neg_ne_zero]
      exact mul_ne_zero hz.ne' hx
    · right; left
      rw [mul_zero, sub_zero, one_mul, mul_neg, neg_ne_zero]
      exact mul_ne_zero hz.ne' hy
  · -- off the fold the first coordinate increases
    have hX : 0 < deriv X s := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · exact h.deriv_pos_left s hs
      · exact h.deriv_pos_right s hs
    have hT : 0 < 1 - u + u * deriv X s := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · rw [← h0]
        norm_num
      · nlinarith [mul_pos h0 hX, hu.2]
    by_cases hsin : sin (ϖ s) = 0
    · right; left
      have hc : cos (ϖ s) ≠ 0 := fun hc => by
        have hsc := sin_sq_add_cos_sq (ϖ s)
        rw [hsin, hc] at hsc
        norm_num at hsc
      rw [hsin, zero_mul, neg_zero, mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero hT.ne' hc
    · right; right
      have e : (1 - u + u * deriv X s) * (sin (ϖ s) * deriv X s) -
          u * deriv Y s * -(sin (ϖ s) * deriv Y s) =
          sin (ϖ s) * ((1 - u + u * deriv X s) * deriv X s + u * deriv Y s ^ 2) := by ring
      rw [e]
      refine mul_ne_zero hsin (ne_of_gt ?_)
      have h1 := mul_pos hT hX
      have h2 := mul_nonneg hu.1 (sq_nonneg (deriv Y s))
      linarith

/-- **The turn on the curl.**  On the curl the blackboard field turned by any angle `r`, the
vector `cos r e_z + sin r (-Y', X', 0)`, is never a multiple of the velocity: the shadow of the
curl is immersed. -/
theorem linearIndependent_turn (h : IsCurl X Y Z sE sW ρ) (r s : ℝ) :
    LinearIndependent ℝ
      ![(!₂[deriv X s, deriv Y s, deriv Z s] : EuclideanSpace ℝ (Fin 3)),
        !₂[-(sin r * deriv Y s), sin r * deriv X s, cos r]] := by
  have hsc := sin_sq_add_cos_sq r
  refine linearIndependent_pair_of_cross_ne ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  by_cases hsin : sin r = 0
  · have hc : cos r ≠ 0 := fun hc => by
      rw [hsin, hc] at hsc
      norm_num at hsc
    rcases h.deriv_fst_ne_zero_or s with hx | hy
    · right; left
      rw [hsin, zero_mul, neg_zero, mul_zero, zero_sub, neg_ne_zero]
      exact mul_ne_zero hx hc
    · left
      rw [hsin, zero_mul, mul_zero, sub_zero]
      exact mul_ne_zero hy hc
  · right; right
    have e : deriv X s * (sin r * deriv X s) - deriv Y s * -(sin r * deriv Y s) =
        sin r * (deriv X s ^ 2 + deriv Y s ^ 2) := by ring
    rw [e]
    refine mul_ne_zero hsin (ne_of_gt ?_)
    rcases h.deriv_fst_ne_zero_or s with hx | hy
    · have := pow_pos (abs_pos.2 hx) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 hy) 2
      rw [sq_abs] at this
      positivity

end IsCurl

end Skein.KRel
