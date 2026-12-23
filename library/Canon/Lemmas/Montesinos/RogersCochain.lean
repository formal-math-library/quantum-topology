import Canon.Lemmas.ExtendedBloch.CrossRatioCocycle
import Canon.Lemmas.ExtendedBloch.RealFiveTerm
import Mathlib.GroupTheory.Perm.Sign

/-!
# The Rogers cochain of four points of the real projective line

The centred Rogers dilogarithm `L(x) - π² / 12` on `(0, 1)` is odd under `x ↦ 1 - x` and
satisfies the five-term equation up to the constant `π² / 12`.  Extended to all cross ratios so
that it changes sign under a transposition of the points, it gives an alternating function of four
points of the real projective line, whose coboundary at five points is `π² / 12` times the product
of the signs of their ten determinants.

## Main results

* `RogersCochain.centred_fiveTerm`: the five-term equation on `(0, 1)`.
* `RogersCochain.sum_value_face`: the coboundary of the cochain.
-/

noncomputable section

open Filter Topology Set Real
open CrossRatioCocycle (area ratio)

namespace RogersCochain

/-- The Rogers dilogarithm on `(0, 1)`, less `π² / 12`. -/
def centred (x : ℝ) : ℝ :=
  (RogersSheets.principal x).re + π ^ 2 / 12

/-- The centred dilogarithm is odd under `x ↦ 1 - x`. -/
theorem centred_one_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    centred (1 - x) = -centred x := by
  have h := RogersSheets.principal_add_principal_one_sub
    (z := (x : ℂ)) (Complex.ofReal_mem_slitPlane.2 hx.1) (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.2 (sub_pos.2 hx.2))
  have h' := congrArg Complex.re h
  have e : (-((π : ℂ) ^ 2 / 6)).re = -(π ^ 2 / 6) := by
    rw [← Complex.ofReal_re (-(π ^ 2 / 6))]; push_cast; rfl
  rw [Complex.add_re, e, show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; rfl] at h'
  simp only [centred]
  linarith

/-- **The five-term equation** of the centred Rogers dilogarithm on `(0, 1)`. -/
theorem centred_fiveTerm {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    centred x + centred y - centred (x * y) - centred (x * (1 - y) / (1 - x * y)) -
      centred (y * (1 - x) / (1 - x * y)) = π ^ 2 / 12 := by
  have h := congrArg Complex.re (RogersSheets.principal_five_term hx hy)
  have e : ((π : ℂ) ^ 2 / 6).re = π ^ 2 / 6 := by
    rw [← Complex.ofReal_re (π ^ 2 / 6)]; push_cast; rfl
  simp only [Complex.add_re, e] at h
  simp only [centred]
  linarith

/-- The centred dilogarithm on all cross ratios, continued by the sign changes under `z ↦ z⁻¹`
and `z ↦ z / (z - 1)`. -/
def ofRatio (r : ℝ) : ℝ :=
  if r < 0 then -centred (r / (r - 1)) else if r < 1 then centred r else -centred r⁻¹

/-- `z ↦ z⁻¹` changes the sign. -/
theorem ofRatio_inv {r : ℝ} (h0 : r ≠ 0) (h1 : r ≠ 1) : ofRatio r⁻¹ = -ofRatio r := by
  rcases lt_trichotomy r 0 with h | h | h
  · have h' : r - 1 < 0 := by linarith
    have hm : r / (r - 1) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos_of_neg_of_neg h h', (div_lt_one_of_neg h').2 (by linarith)⟩
    rw [ofRatio, if_pos (inv_lt_zero.2 h), ofRatio, if_pos h, neg_neg,
      show r⁻¹ / (r⁻¹ - 1) = 1 - r / (r - 1) by field_simp; ring, centred_one_sub hm, neg_neg]
  · exact absurd h h0
  · rcases lt_or_gt_of_ne h1 with hl | hg
    · rw [ofRatio, if_neg (inv_pos.2 h).not_gt, if_neg (one_lt_inv₀ h |>.2 hl).not_gt, inv_inv,
        ofRatio, if_neg h.not_gt, if_pos hl]
    · rw [ofRatio, if_neg (inv_pos.2 h).not_gt, if_pos (inv_lt_one_of_one_lt₀ hg), ofRatio,
        if_neg h.not_gt, if_neg hg.not_gt, neg_neg]

/-- `z ↦ z / (z - 1)` changes the sign. -/
theorem ofRatio_div_sub_one {r : ℝ} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ofRatio (r / (r - 1)) = -ofRatio r := by
  rcases lt_trichotomy r 0 with h | h | h
  · have h' : r - 1 < 0 := by linarith
    rw [ofRatio, if_neg (div_pos_of_neg_of_neg h h').not_gt,
      if_pos ((div_lt_one_of_neg h').2 (by linarith)), ofRatio, if_pos h, neg_neg]
  · exact absurd h h0
  · rcases lt_or_gt_of_ne h1 with hl | hg
    · have h' : r - 1 < 0 := by linarith
      rw [ofRatio, if_pos (div_neg_of_pos_of_neg h h'),
        show r / (r - 1) / (r / (r - 1) - 1) = r by field_simp; ring, ofRatio, if_neg h.not_gt,
        if_pos hl]
    · have h' : 0 < r - 1 := by linarith
      rw [ofRatio, if_neg (div_pos h h').not_gt,
        if_neg ((one_lt_div h').2 (by linarith)).not_gt, inv_div,
        show (r - 1) / r = 1 - r⁻¹ by field_simp, centred_one_sub ⟨inv_pos.2 h,
          inv_lt_one_of_one_lt₀ hg⟩, ofRatio, if_neg h.not_gt, if_neg hg.not_gt]

/-- The product of the signs of the determinants of five vectors. -/
def orientation (v : Fin 5 → ℝ × ℝ) : SignType :=
  SignType.sign (area (v 0) (v 1)) * SignType.sign (area (v 0) (v 2)) *
    SignType.sign (area (v 0) (v 3)) * SignType.sign (area (v 0) (v 4)) *
    SignType.sign (area (v 1) (v 2)) * SignType.sign (area (v 1) (v 3)) *
    SignType.sign (area (v 1) (v 4)) * SignType.sign (area (v 2) (v 3)) *
    SignType.sign (area (v 2) (v 4)) * SignType.sign (area (v 3) (v 4))

open Classical in
/-- The Rogers cochain: the continued centred dilogarithm of the cross ratio of four vectors, zero
when two of them are proportional. -/
def value (a b c d : ℝ × ℝ) : ℝ :=
  if CrossRatioCocycle.Distinct a b c d then ofRatio (ratio a b c d) else 0

/-- Exchanging the first two points changes the sign. -/
theorem value_swap01 (a b c d : ℝ × ℝ) : value b a c d = -value a b c d := by
  have hiff : CrossRatioCocycle.Distinct b a c d ↔ CrossRatioCocycle.Distinct a b c d := by
    simp only [CrossRatioCocycle.Distinct, ne_eq, CrossRatioCocycle.area_swap b a, neg_eq_zero]
    tauto
  by_cases h : CrossRatioCocycle.Distinct a b c d
  · rw [value, if_pos (hiff.2 h), value, if_pos h, CrossRatioCocycle.ratio_swap01,
      ofRatio_inv (CrossRatioCocycle.ratio_ne_zero h) (CrossRatioCocycle.ratio_ne_one h)]
  · rw [value, if_neg (mt hiff.1 h), value, if_neg h, neg_zero]

/-- Exchanging the middle points changes the sign. -/
theorem value_swap12 (a b c d : ℝ × ℝ) : value a c b d = -value a b c d := by
  have hiff : CrossRatioCocycle.Distinct a c b d ↔ CrossRatioCocycle.Distinct a b c d := by
    simp only [CrossRatioCocycle.Distinct, ne_eq, CrossRatioCocycle.area_swap c b, neg_eq_zero]
    tauto
  by_cases h : CrossRatioCocycle.Distinct a b c d
  · rw [value, if_pos (hiff.2 h), value, if_pos h, CrossRatioCocycle.ratio_swap12 h,
      ofRatio_div_sub_one (CrossRatioCocycle.ratio_ne_zero h) (CrossRatioCocycle.ratio_ne_one h)]
  · rw [value, if_neg (mt hiff.1 h), value, if_neg h, neg_zero]

/-- Exchanging the last two points changes the sign. -/
theorem value_swap23 (a b c d : ℝ × ℝ) : value a b d c = -value a b c d := by
  have hiff : CrossRatioCocycle.Distinct a b d c ↔ CrossRatioCocycle.Distinct a b c d := by
    simp only [CrossRatioCocycle.Distinct, ne_eq, CrossRatioCocycle.area_swap d c, neg_eq_zero]
    tauto
  by_cases h : CrossRatioCocycle.Distinct a b c d
  · rw [value, if_pos (hiff.2 h), value, if_pos h, CrossRatioCocycle.ratio_swap23,
      ofRatio_inv (CrossRatioCocycle.ratio_ne_zero h) (CrossRatioCocycle.ratio_ne_one h)]
  · rw [value, if_neg (mt hiff.1 h), value, if_neg h, neg_zero]

/-- The alternating sum of the cochain over the faces of five points, less `π² / 12` times the
orientation. -/
def defect (v : Fin 5 → ℝ × ℝ) : ℝ :=
  value (v 1) (v 2) (v 3) (v 4) - value (v 0) (v 2) (v 3) (v 4) + value (v 0) (v 1) (v 3) (v 4) -
    value (v 0) (v 1) (v 2) (v 4) + value (v 0) (v 1) (v 2) (v 3) -
    π ^ 2 / 12 * (orientation v : ℝ)

/-- The defect changes sign when two neighbouring points are exchanged. -/
theorem defect_swap (v : Fin 5 → ℝ × ℝ) (i : Fin 4) :
    defect (v ∘ Equiv.swap i.castSucc i.succ) = -defect v := by
  have neg : ∀ a b : ℝ × ℝ,
      (SignType.sign (area b a) : SignType) = -SignType.sign (area a b) := fun a b => by
    rw [CrossRatioCocycle.area_swap b a, Left.sign_neg]
  fin_cases i
  · have e : v ∘ Equiv.swap (Fin.castSucc (0 : Fin 4)) (Fin.succ (0 : Fin 4)) =
        ![v 1, v 0, v 2, v 3, v 4] := by
      funext m; fin_cases m <;> rfl
    refine (congrArg defect e).trans ?_
    simp only [defect, orientation, Matrix.cons_val, SignType.coe_mul]
    rw [value_swap01 (v 0) (v 1) (v 3), value_swap01 (v 0) (v 1) (v 2) (v 4), value_swap01 (v 0) (v 1) (v 2) (v 3), neg (v 0) (v 1), SignType.coe_neg]
    ring
  · have e : v ∘ Equiv.swap (Fin.castSucc (1 : Fin 4)) (Fin.succ (1 : Fin 4)) =
        ![v 0, v 2, v 1, v 3, v 4] := by
      funext m; fin_cases m <;> rfl
    refine (congrArg defect e).trans ?_
    simp only [defect, orientation, Matrix.cons_val, SignType.coe_mul]
    rw [value_swap01 (v 1) (v 2), value_swap12 (v 0) (v 1) (v 2) (v 4), value_swap12 (v 0) (v 1) (v 2) (v 3), neg (v 1) (v 2), SignType.coe_neg]
    ring
  · have e : v ∘ Equiv.swap (Fin.castSucc (2 : Fin 4)) (Fin.succ (2 : Fin 4)) =
        ![v 0, v 1, v 3, v 2, v 4] := by
      funext m; fin_cases m <;> rfl
    refine (congrArg defect e).trans ?_
    simp only [defect, orientation, Matrix.cons_val, SignType.coe_mul]
    rw [value_swap12 (v 1) (v 2), value_swap12 (v 0) (v 2), value_swap23 (v 0) (v 1) (v 2) (v 3), neg (v 2) (v 3), SignType.coe_neg]
    ring
  · have e : v ∘ Equiv.swap (Fin.castSucc (3 : Fin 4)) (Fin.succ (3 : Fin 4)) =
        ![v 0, v 1, v 2, v 4, v 3] := by
      funext m; fin_cases m <;> rfl
    refine (congrArg defect e).trans ?_
    simp only [defect, orientation, Matrix.cons_val, SignType.coe_mul]
    rw [value_swap23 (v 1) (v 2), value_swap23 (v 0) (v 2), value_swap23 (v 0) (v 1) (v 3) (v 4), neg (v 3) (v 4), SignType.coe_neg]
    ring

/-- If the defect vanishes at a permutation of the points, it vanishes at the points. -/
theorem defect_eq_zero_of_perm (v : Fin 5 → ℝ × ℝ) (σ : Equiv.Perm (Fin 5))
    (h : defect (v ∘ σ) = 0) : defect v = 0 := by
  induction σ using Submonoid.induction_of_closure_eq_top_right
      (Equiv.Perm.mclosure_swap_castSucc_succ 4) generalizing v with
  | one => simpa using h
  | mul_right x s hs ih =>
    obtain ⟨i, rfl⟩ := hs
    apply ih
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, defect_swap, neg_eq_zero] at h
    exact h

/-- Adding a multiple of the first coordinate to the second does not change determinants. -/
theorem area_shear (t : ℝ) (a b : ℝ × ℝ) :
    area (a.1, a.2 + t * a.1) (b.1, b.2 + t * b.1) = area a b := by
  simp only [area]; ring

/-- Five distinct points in decreasing position: the defect vanishes. -/
theorem defect_ordered {a b c d e : ℝ} (hab : b < a) (hbc : c < b) (hcd : d < c) (hde : e < d) :
    defect ![(a, 1), (b, 1), (c, 1), (d, 1), (e, 1)] = 0 := by
  have hA : ∀ x y : ℝ, area (x, (1 : ℝ)) (y, 1) = x - y := fun x y => by simp [area]
  have hval : ∀ {p q r s : ℝ}, q < p → r < q → s < r →
      (p - s) * (q - r) / ((q - s) * (p - r)) ∈ Ioo (0 : ℝ) 1 ∧
      value (p, 1) (q, 1) (r, 1) (s, 1) = centred ((p - s) * (q - r) / ((q - s) * (p - r))) := by
    intro p q r s h1 h2 h3
    have hpos : 0 < (q - s) * (p - r) := mul_pos (by linarith) (by linarith)
    have hm : (p - s) * (q - r) / ((q - s) * (p - r)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (mul_pos (by linarith) (by linarith)) hpos,
        (div_lt_one hpos).2 (by nlinarith)⟩
    refine ⟨hm, ?_⟩
    have hd : CrossRatioCocycle.Distinct (p, (1 : ℝ)) (q, 1) (r, 1) (s, 1) := by
      simp only [CrossRatioCocycle.Distinct, hA, sub_ne_zero]
      exact ⟨h1.ne', (h2.trans h1).ne', (h3.trans (h2.trans h1)).ne', h2.ne', (h3.trans h2).ne',
        h3.ne'⟩
    rw [value, if_pos hd]
    simp only [ratio, hA, ofRatio, if_neg hm.1.not_gt, if_pos hm.2]
  obtain ⟨m0, e0⟩ := hval hbc hcd hde
  obtain ⟨m1, e1⟩ := hval (hbc.trans hab) hcd hde
  obtain ⟨m2, e2⟩ := hval hab (hcd.trans hbc) hde
  obtain ⟨m3, e3⟩ := hval hab hbc (hde.trans hcd)
  obtain ⟨m4, e4⟩ := hval hab hbc hcd
  have hor : orientation ![(a, 1), (b, 1), (c, 1), (d, 1), (e, 1)] = 1 := by
    simp only [orientation, Matrix.cons_val, hA]
    repeat rw [sign_pos (by linarith)]
    simp
  simp only [defect, hor, Matrix.cons_val, e0, e1, e2, e3, e4, SignType.coe_one, mul_one]
  have h5 := centred_fiveTerm m0 m2
  have hac : a - c ≠ 0 := by linarith
  have had : a - d ≠ 0 := by linarith
  have hbd : b - d ≠ 0 := by linarith
  have hbe : b - e ≠ 0 := by linarith
  have hce : c - e ≠ 0 := by linarith
  set r0 := (b - e) * (c - d) / ((c - e) * (b - d)) with hr0
  set r2 := (a - e) * (b - d) / ((b - e) * (a - d)) with hr2
  have i1 : (a - e) * (c - d) / ((c - e) * (a - d)) = r0 * r2 := by
    rw [hr0, hr2]; field_simp
  have hd1 : 1 - r0 * r2 ≠ 0 := by nlinarith [m0.1, m0.2, m2.1, m2.2]
  have i3 : (a - e) * (b - c) / ((b - e) * (a - c)) = r2 * (1 - r0) / (1 - r0 * r2) := by
    rw [eq_div_iff hd1, hr0, hr2]; field_simp; ring
  have i4 : r0 * (1 - r2) / (1 - r0 * r2) = 1 - (a - d) * (b - c) / ((b - d) * (a - c)) := by
    rw [div_eq_iff hd1, hr0, hr2]; field_simp; ring
  rw [i1, i3]
  rw [i4, centred_one_sub m4] at h5
  linarith

/-- Rescaling a point does not change the cochain. -/
theorem value_smul (a b c d : ℝ × ℝ) {p q r s : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hs : s ≠ 0) : value (p • a) (q • b) (r • c) (s • d) = value a b c d := by
  have h : ∀ (x y : ℝ) (u w : ℝ × ℝ), area (x • u) (y • w) = x * y * area u w := fun x y u w => by
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hd : CrossRatioCocycle.Distinct (p • a) (q • b) (r • c) (s • d) ↔
      CrossRatioCocycle.Distinct a b c d := by
    simp [CrossRatioCocycle.Distinct, h, hp, hq, hr, hs]
  simp only [value, CrossRatioCocycle.ratio_smul a b c d hp hq hr hs]
  classical exact if_congr hd rfl rfl

/-- A shear does not change the cochain. -/
theorem value_shear (t : ℝ) (a b c d : ℝ × ℝ) :
    value (a.1, a.2 + t * a.1) (b.1, b.2 + t * b.1) (c.1, c.2 + t * c.1) (d.1, d.2 + t * d.1) =
      value a b c d := by
  have hd : CrossRatioCocycle.Distinct (a.1, a.2 + t * a.1) (b.1, b.2 + t * b.1)
      (c.1, c.2 + t * c.1) (d.1, d.2 + t * d.1) ↔ CrossRatioCocycle.Distinct a b c d := by
    simp only [CrossRatioCocycle.Distinct, area_shear]
  simp only [value, ratio, area_shear]
  classical exact if_congr hd rfl rfl

/-- Rescaling the points does not change the defect. -/
theorem defect_smul (v : Fin 5 → ℝ × ℝ) {s : Fin 5 → ℝ} (hs : ∀ i, s i ≠ 0) :
    defect (fun i => s i • v i) = defect v := by
  have h : ∀ i j, area (s i • v i) (s j • v j) = s i * s j * area (v i) (v j) := fun i j => by
    simp only [area, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp only [defect, value_smul _ _ _ _ (hs _) (hs _) (hs _) (hs _), orientation, h, sign_mul]
  have sq : ∀ i, SignType.sign (s i) * SignType.sign (s i) = 1 := fun i => by
    rw [← sign_mul, sign_pos (mul_self_pos.2 (hs i))]
  congr 3
  calc _ = (SignType.sign (s 0) * SignType.sign (s 0)) * (SignType.sign (s 0) *
        SignType.sign (s 0)) * (SignType.sign (s 1) * SignType.sign (s 1)) * (SignType.sign (s 1) *
        SignType.sign (s 1)) * (SignType.sign (s 2) * SignType.sign (s 2)) * (SignType.sign (s 2) *
        SignType.sign (s 2)) * (SignType.sign (s 3) * SignType.sign (s 3)) * (SignType.sign (s 3) *
        SignType.sign (s 3)) * (SignType.sign (s 4) * SignType.sign (s 4)) * (SignType.sign (s 4) *
        SignType.sign (s 4)) * orientation v := by unfold orientation; ac_rfl
    _ = orientation v := by simp only [sq, one_mul]

/-- The defect vanishes when the first two points are proportional. -/
theorem defect_degenerate (v : Fin 5 → ℝ × ℝ) (hv : ∀ i, v i ≠ 0) (h : area (v 0) (v 1) = 0) :
    defect v = 0 := by
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r ≠ 0 ∧ v 1 = r • v 0 := by
    rcases v1 : v 1 with ⟨c, d⟩
    rcases v0 : v 0 with ⟨a, b⟩
    simp only [v0, v1, area] at h
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hv 0 (by simp [v0, ha, hb])
      have hc : c = 0 := by
        subst ha; simpa [hb] using h
      have hd : d ≠ 0 := fun hd => hv 1 (by simp [v1, hc, hd])
      exact ⟨d / b, div_ne_zero hd hb, by simp [ha, hc, hb]⟩
    · have hc : c ≠ 0 := fun hc => hv 1 (by subst hc; simp_all)
      refine ⟨c / a, div_ne_zero hc ha, ?_⟩
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      exact ⟨by field_simp, by field_simp; linarith⟩
  have z : ∀ c d, value (v 0) (v 1) c d = 0 := fun c d => by
    rw [value, if_neg (fun hd => hd.1 h)]
  have s : value (v 1) (v 2) (v 3) (v 4) = value (v 0) (v 2) (v 3) (v 4) := by
    simpa [hr'] using value_smul (v 0) (v 2) (v 3) (v 4) hr one_ne_zero one_ne_zero one_ne_zero
  simp [defect, z, s, orientation, h]

/-- **The coboundary of the Rogers cochain.**  For five nonzero vectors of the plane the
alternating sum over the faces is `π² / 12` times the product of the signs of the determinants. -/
theorem sum_value_face (v : Fin 5 → ℝ × ℝ) (hv : ∀ i, v i ≠ 0) :
    value (v 1) (v 2) (v 3) (v 4) - value (v 0) (v 2) (v 3) (v 4) +
        value (v 0) (v 1) (v 3) (v 4) - value (v 0) (v 1) (v 2) (v 4) +
        value (v 0) (v 1) (v 2) (v 3) = π ^ 2 / 12 * (orientation v : ℝ) := by
  suffices h : defect v = 0 from sub_eq_zero.1 h
  by_cases hdeg : ∃ i j, i ≠ j ∧ area (v i) (v j) = 0
  · obtain ⟨i, j, hij, h⟩ := hdeg
    have hne : i ≠ j := hij
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i j)
    have h1 : (1 : Fin 5) ≠ 0 := by decide
    have hj : Equiv.swap 0 i j ≠ 0 := fun e => hne <| by
      have := congrArg (Equiv.swap 0 i) e
      simpa using this.symm
    have hσ0 : σ 0 = i := by
      simp [σ, Equiv.swap_apply_of_ne_of_ne (a := (1 : Fin 5)) h1.symm hj.symm]
    have hσ1 : σ 1 = j := by simp [σ]
    refine defect_eq_zero_of_perm v σ (defect_degenerate _ (fun k => hv _) ?_)
    simpa [Function.comp, hσ0, hσ1] using h
  · push Not at hdeg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i, (v i).2 + t * (v i).1 ≠ 0 := by
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
        (Finset.univ.image fun i => -(v i).2 / (v i).1)
      refine ⟨t, fun i e => ?_⟩
      by_cases h1 : (v i).1 = 0
      · exact hv i (Prod.ext h1 (by simpa [h1] using e))
      · exact ht (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by
          rw [div_eq_iff h1]; linarith⟩)
    let p : Fin 5 → ℝ := fun i => (v i).1 / ((v i).2 + t * (v i).1)
    have hp : defect v = defect fun i => (p i, 1) := by
      rw [← defect_smul (fun i => (p i, 1)) ht]
      have e : ∀ i, ((v i).2 + t * (v i).1) • (p i, (1 : ℝ)) = ((v i).1, (v i).2 + t * (v i).1) :=
        fun i => by
          simp only [Prod.smul_mk, smul_eq_mul, mul_one, p, Prod.mk.injEq, and_true]
          field_simp [ht i]
      simp only [e, defect, value_shear, orientation, area_shear]
    have hinj : Function.Injective p := fun i j e => by_contra fun hij => hdeg i j hij <| by
      simp only [p] at e
      rw [div_eq_div_iff (ht i) (ht j)] at e
      simp only [area]; linarith
    rw [hp]
    refine defect_eq_zero_of_perm _ (Tuple.sort fun i => -p i) ?_
    have hm : StrictMono ((fun i => -p i) ∘ Tuple.sort fun i => -p i) :=
      (Tuple.monotone_sort _).strictMono_of_injective
        ((neg_injective.comp hinj).comp (Equiv.injective _))
    have hlt : ∀ k : Fin 4, p (Tuple.sort (fun i => -p i) k.succ) <
        p (Tuple.sort (fun i => -p i) k.castSucc) := fun k => by
      simpa using hm (Fin.castSucc_lt_succ (i := k))
    have := defect_ordered (hlt 0) (hlt 1) (hlt 2) (hlt 3)
    convert this using 2
    funext i
    fin_cases i <;> rfl

end RogersCochain

end
