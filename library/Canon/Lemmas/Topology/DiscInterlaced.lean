/-
Paths of the closed disc with interlaced ends on the circle meet.
-/
import Canon.Lemmas.Topology.TriangleCrossing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UnitInterval

/-!
# Paths with interlaced ends in the closed disc

Two paths of the closed unit disc, with their end points on the unit circle, have a common point
when the end points of the second one lie strictly on different sides of the chord through the
end points of the first one.  After a rotation the chord is horizontal, and the two paths are
crossed in the sense of `Skein.Punctured.exists_eq_of_crossing_of_rays`, the rays from the ends
of the second path pointing out of the disc.

## Main results

* `Complex.exists_eq_of_interlaced_closedBall`: the statement.
-/

open Set
open scoped ComplexConjugate

namespace Complex

/-- A point of the circle moved in a direction that makes an angle of at most a right angle with
it leaves the closed disc. -/
private theorem one_lt_sq_add_sq_of_dot_pos {c₁ c₂ w₁ w₂ r : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 = 1)
    (hdot : 0 < c₁ * w₁ + c₂ * w₂) (hr : 0 < r) :
    1 < (c₁ + r * w₁) ^ 2 + (c₂ + r * w₂) ^ 2 := by
  nlinarith [mul_pos hr hdot, sq_nonneg (r * w₁), sq_nonneg (r * w₂)]

/-- A point of the unit circle has squares of coordinates adding to one. -/
private theorem sq_add_sq_eq_one_of_norm {z : ℂ} (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h' := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at h'
  nlinarith

/-- A point of the closed disc has squares of coordinates adding to at most one. -/
private theorem sq_add_sq_le_one_of_norm {z : ℂ} (h : ‖z‖ ≤ 1) : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
  have h' := Complex.sq_norm z
  rw [Complex.normSq_apply] at h'
  nlinarith [norm_nonneg z]

/-- **Interlaced paths of the disc meet.**  Let `γ` and `δ` be paths in the closed unit disc
whose ends are on the circle, the two ends of `δ` strictly on different sides of the chord
through the ends of `γ`.  Then they have a common point. -/
theorem exists_eq_of_interlaced_closedBall {γ δ : unitInterval → ℂ} (hγ : Continuous γ)
    (hδ : Continuous δ) (hγd : ∀ t, ‖γ t‖ ≤ 1) (hδd : ∀ t, ‖δ t‖ ≤ 1) (ha : ‖γ 0‖ = 1)
    (hb : ‖γ 1‖ = 1) (hc : ‖δ 0‖ = 1) (hd : ‖δ 1‖ = 1)
    (hneg : (conj (γ 1 - γ 0) * (δ 0 - γ 0)).im < 0)
    (hpos : 0 < (conj (γ 1 - γ 0) * (δ 1 - γ 0)).im) : ∃ s t, γ s = δ t := by
  have hne : γ 1 - γ 0 ≠ 0 := fun h => by simp [h] at hneg
  have hL : 0 < ‖γ 1 - γ 0‖ := norm_pos_iff.2 hne
  -- the rotation which makes the chord horizontal
  set u : ℂ := conj (γ 1 - γ 0) / (‖γ 1 - γ 0‖ : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL, div_self hL.ne']
  have hunorm : ∀ z : ℂ, ‖u * z‖ = ‖z‖ := fun z => by rw [norm_mul, hu1, one_mul]
  have hchord : u * γ 1 - u * γ 0 = (‖γ 1 - γ 0‖ : ℂ) := by
    rw [← mul_sub, hu, div_mul_eq_mul_div, mul_comm, Complex.mul_conj', sq,
      mul_div_assoc, div_self (by exact_mod_cast hL.ne'), mul_one]
  have him : (u * γ 1).im = (u * γ 0).im := by
    have h := congrArg Complex.im hchord
    simp only [sub_im, ofReal_im] at h
    linarith
  have hre : (u * γ 1).re = (u * γ 0).re + ‖γ 1 - γ 0‖ := by
    have h := congrArg Complex.re hchord
    simp only [sub_re, ofReal_re] at h
    linarith
  have hsa := sq_add_sq_eq_one_of_norm ((hunorm _).trans ha)
  have hsb := sq_add_sq_eq_one_of_norm ((hunorm _).trans hb)
  have hsymm : (u * γ 1).re = -(u * γ 0).re := by
    rw [him] at hsb
    rcases mul_self_eq_mul_self_iff.1 (show (u * γ 1).re * (u * γ 1).re =
      (u * γ 0).re * (u * γ 0).re by linarith [sq (u * γ 1).re, sq (u * γ 0).re]) with h | h
    · linarith
    · exact h
  have hside : ∀ z : ℂ, (u * z).im - (u * γ 0).im =
      (conj (γ 1 - γ 0) * (z - γ 0)).im / ‖γ 1 - γ 0‖ := fun z => by
    rw [← sub_im, ← mul_sub, hu, div_mul_eq_mul_div, Complex.div_ofReal_im]
  have hlow : (u * δ 0).im < (u * γ 0).im := by
    have := hside (δ 0)
    have := div_neg_of_neg_of_pos hneg hL
    linarith
  have hhigh : (u * γ 0).im < (u * δ 1).im := by
    have := hside (δ 1)
    have := div_pos hpos hL
    linarith
  let e : unitInterval → ℝ × ℝ := fun t => ((u * γ t).re, (u * γ t).im)
  let f : unitInterval → ℝ × ℝ := fun t => ((u * δ t).re, (u * δ t).im)
  have hec : Continuous e := by fun_prop
  have hfc : Continuous f := by fun_prop
  have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  -- directions that leave the disc at the ends of `δ`
  set c := u * δ 0 with hcdef
  set d := u * δ 1 with hddef
  have hsc := sq_add_sq_eq_one_of_norm ((hunorm _).trans hc)
  have hsd := sq_add_sq_eq_one_of_norm ((hunorm _).trans hd)
  have hdotc : 0 < c.re * ((|c.im| + 1) / c.re) + c.im * (-1) := by
    rcases eq_or_ne c.re 0 with h | h
    · have : c.im = -1 := by
        have h' : c.im * c.im = 1 := by rw [h] at hsc; linarith [sq c.im]
        rcases mul_self_eq_one_iff.1 h' with h'' | h''
        · linarith [(abs_le.1 ((abs_im_le_norm (u * γ 0)).trans ((hunorm _).trans ha).le)).2]
        · exact h''
      simp [h, this]
    · rw [mul_div_cancel₀ _ h]
      linarith [le_abs_self c.im]
  have hdotd : 0 < d.re * ((|d.im| + 1) / d.re) + d.im * 1 := by
    rcases eq_or_ne d.re 0 with h | h
    · have : d.im = 1 := by
        have h' : d.im * d.im = 1 := by rw [h] at hsd; linarith [sq d.im]
        rcases mul_self_eq_one_iff.1 h' with h'' | h''
        · exact h''
        · linarith [(abs_le.1 ((abs_im_le_norm (u * γ 0)).trans ((hunorm _).trans ha).le)).1]
      simp [h, this]
    · rw [mul_div_cancel₀ _ h]
      linarith [neg_abs_le d.im]
  obtain ⟨s, -, t, -, hst⟩ := Skein.Punctured.exists_eq_of_crossing_of_rays
    (p := fun s => e (projIcc 0 1 zero_le_one s)) (q := fun t => f (projIcc 0 1 zero_le_one t))
    (w := ((|c.im| + 1) / c.re, -1)) (w' := ((|d.im| + 1) / d.re, 1))
    (hec.comp continuous_projIcc).continuousOn (hfc.comp continuous_projIcc).continuousOn
    (by simp only [e, e0, e1, him]) (by simp only [e, f, e0, ← hcdef]; exact hlow)
    (by simp only [e, f, e0, e1, ← hddef]; exact hhigh)
    (fun t _ h => by
      simp only [e, f, e0, e1] at h ⊢
      have hx := sq_add_sq_le_one_of_norm ((hunorm _).trans_le (hδd (projIcc 0 1 zero_le_one t)))
      rw [h] at hx
      rw [hsymm]
      have h' := abs_le_of_sq_le_sq' (b := -(u * γ 0).re)
        (a := (u * δ (projIcc 0 1 zero_le_one t)).re) (by rw [neg_sq]; linarith) (by linarith)
      rwa [neg_neg] at h')
    (by norm_num) (by norm_num)
    (fun s _ r hr h => by
      simp only [e, f, e0, ← hcdef, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at h
      have hx := sq_add_sq_le_one_of_norm ((hunorm _).trans_le (hγd (projIcc 0 1 zero_le_one s)))
      rw [h.1, h.2] at hx
      linarith [one_lt_sq_add_sq_of_dot_pos hsc hdotc hr])
    (fun s _ r hr h => by
      simp only [e, f, e1, ← hddef, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at h
      have hx := sq_add_sq_le_one_of_norm ((hunorm _).trans_le (hγd (projIcc 0 1 zero_le_one s)))
      rw [h.1, h.2] at hx
      linarith [one_lt_sq_add_sq_of_dot_pos hsd hdotd hr])
  refine ⟨projIcc 0 1 zero_le_one s, projIcc 0 1 zero_le_one t, ?_⟩
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hu1]; norm_num) : u ≠ 0)
    (Complex.ext (congrArg Prod.fst hst) (congrArg Prod.snd hst))

end Complex
