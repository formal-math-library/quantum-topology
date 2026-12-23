/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.StraightTurn

/-!
# The cut window of the cap of an exchange

The window of the squeezed cap of the third germ of an exchange, after the chart turn and the
straightening, is cut at four parameters: the two ends of the sub-window on the two legs, at one
level, and the two ends of its turning part.  This file collects what the cuts give: the depths
and the levels of the points of the window, the ruled form of the band where the cut is `1`,
and the reading of a germ which is equal to the given one off an arc of the window.

## Main results

* `Skein.Bigon.capWindow_depths`: the depths of the turn along the cut window.
* `Skein.Bigon.capWindow_levels`: the levels along the cut window.
* `Skein.Bigon.stripChart_straightTurn_ruled`: the ruled form of the straightened turn where
  the cut is `1`.
* `Skein.Bigon.apply_eq_of_eqOffArc_window`: the bands of the window off an arc.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- Two parameters of a component which are the same point and less than a period apart are
equal. -/
theorem eq_of_sameParam_of_abs_sub_lt {n m : ℕ} {k : Fin n ⊕ Fin m} {s s' : ℝ}
    (h : SameParam k k s s') (hlt : |s' - s| < 1) : s = s' := by
  obtain ⟨-, h | ⟨-, z, hz⟩⟩ := h
  · exact h
  · have hz' : (z : ℝ) = s' - s := by linarith
    have hz1 : |(z : ℝ)| < 1 := by rw [hz']; exact hlt
    have hz0 : z = 0 := by
      have h1 : |z| < 1 := by exact_mod_cast hz1
      exact Int.abs_lt_one_iff.1 h1
    rw [hz0] at hz
    simpa using hz.symm

/-- The coordinate between the two lines of the strands, on the two legs of the cap: with the
sign `cond o 1 (-1)` of the direction of the cap parameter, the line of the strand `o` where the
signed parameter is negative, the line of the other strand where it is positive. -/
theorem capCoord_of_leg (o : Bool) {q : ℝ} (h : 1 / 2 ≤ q ^ 2) :
    (cond o 1 (-1) * q < 0 → capCoord q = cond o (-1) 1) ∧
      (0 < cond o 1 (-1) * q → capCoord q = cond (!o) (-1) 1) := by
  cases o
  · refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h0 : 0 < q := by simpa using hq
      simpa using capCoord_eq_one h0 h
    · have h0 : q < 0 := by simpa using hq
      simpa using capCoord_eq_neg_one h0 h
  · refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h0 : q < 0 := by simpa using hq
      simpa using capCoord_eq_neg_one h0 h
    · have h0 : 0 < q := by simpa using hq
      simpa using capCoord_eq_one h0 h

/-- **The depths along the cut window.**  Let the signed cap parameter `cond o 1 (-1) * ρ` be
strictly monotone on the window `[t₀, t₁]`, from `-9/10` to `9/10`, with the values `-p o`,
`-3/4`, `3/4`, `p (!o)` at the cuts `x₁ < z₁ < z₂ < x₂`, where `p bb` is the parameter of the
depth `d bb` of the turn.  Then the depth of the turn is `231/100` at the two ends of the
window, `d o` and `d (!o)` at `x₁` and `x₂`, at least these before `x₁` and after `x₂` (on the
legs), at most these on the legs between the cuts, and at most `2 ξ` on the turning part. -/
theorem capWindow_depths {ξα : ℝ} (hξα : 0 < ξα) (hξα1 : ξα ≤ 1) {ρ : ℝ → ℝ} {o : Bool}
    {t₀ x₁ z₁ z₂ x₂ t₁ : ℝ} {p d : Bool → ℝ} (hp0 : ∀ bb, 0 < p bb)
    (hp2 : ∀ bb, 1 / 2 ≤ p bb ^ 2) (hpd : ∀ bb, turnDepth ξα ξα 1 (p bb) = d bb)
    (hord : t₀ < x₁ ∧ x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ x₂ < t₁)
    (hmono : StrictMonoOn (fun x => cond o 1 (-1) * ρ x) (Icc t₀ t₁))
    (hρt₀ : cond o 1 (-1) * ρ t₀ = -(9 / 10)) (hρx₁ : cond o 1 (-1) * ρ x₁ = -p o)
    (hρz₁ : cond o 1 (-1) * ρ z₁ = -(3 / 4)) (hρz₂ : cond o 1 (-1) * ρ z₂ = 3 / 4)
    (hρx₂ : cond o 1 (-1) * ρ x₂ = p (!o)) (hρt₁ : cond o 1 (-1) * ρ t₁ = 9 / 10) :
    turnDepth ξα ξα 1 (ρ t₀) = 231 / 100 ∧ turnDepth ξα ξα 1 (ρ x₁) = d o ∧
      turnDepth ξα ξα 1 (ρ x₂) = d (!o) ∧ turnDepth ξα ξα 1 (ρ t₁) = 231 / 100 ∧
      (∀ x ∈ Icc t₀ t₁, turnDepth ξα ξα 1 (ρ x) ∈ Icc (0 : ℝ) (231 / 100)) ∧
      (∀ x ∈ Icc t₀ x₁, cond o 1 (-1) * ρ x < 0 ∧ 1 / 2 ≤ ρ x ^ 2 ∧
        d o ≤ turnDepth ξα ξα 1 (ρ x) ∧ (x < x₁ → d o < turnDepth ξα ξα 1 (ρ x))) ∧
      (∀ x ∈ Icc x₁ z₁, cond o 1 (-1) * ρ x < 0 ∧ 9 / 16 ≤ ρ x ^ 2 ∧
        turnDepth ξα ξα 1 (ρ x) ≤ d o) ∧
      (∀ x ∈ Icc z₁ z₂, ρ x ^ 2 ≤ 9 / 16 ∧ turnDepth ξα ξα 1 (ρ x) ≤ 2 * ξα) ∧
      (∀ x ∈ Icc z₂ x₂, 0 < cond o 1 (-1) * ρ x ∧ 9 / 16 ≤ ρ x ^ 2 ∧
        turnDepth ξα ξα 1 (ρ x) ≤ d (!o)) ∧
      ∀ x ∈ Icc x₂ t₁, 0 < cond o 1 (-1) * ρ x ∧ 1 / 2 ≤ ρ x ^ 2 ∧
        d (!o) ≤ turnDepth ξα ξα 1 (ρ x) ∧ (x₂ < x → d (!o) < turnDepth ξα ξα 1 (ρ x)) := by
  obtain ⟨hx₁, hxz₁, hz, hzx₂, hx₂⟩ := hord
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hξα32 : ξα ≤ 3 / 2 := by linarith
  set sg : ℝ := cond o 1 (-1) with hsg
  have hsg2 : sg * sg = 1 := by cases o <;> simp [hsg]
  have hsq : ∀ q : ℝ, (sg * q) ^ 2 = q ^ 2 := fun q => by
    rw [mul_pow, sq sg, hsg2, one_mul]
  have hx₁m : x₁ ∈ Icc t₀ t₁ := ⟨hx₁.le, by linarith⟩
  have hz₁m : z₁ ∈ Icc t₀ t₁ := ⟨by linarith, by linarith⟩
  have hz₂m : z₂ ∈ Icc t₀ t₁ := ⟨by linarith, by linarith⟩
  have hx₂m : x₂ ∈ Icc t₀ t₁ := ⟨by linarith, hx₂.le⟩
  have ht₀m : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, by linarith⟩
  have ht₁m : t₁ ∈ Icc t₀ t₁ := ⟨by linarith, le_rfl⟩
  have hle : ∀ {x x' : ℝ}, x ∈ Icc t₀ t₁ → x' ∈ Icc t₀ t₁ → x ≤ x' → sg * ρ x ≤ sg * ρ x' :=
    fun hx hx' h => hmono.monotoneOn hx hx' h
  have hlt : ∀ {x x' : ℝ}, x ∈ Icc t₀ t₁ → x' ∈ Icc t₀ t₁ → x < x' → sg * ρ x < sg * ρ x' :=
    fun hx hx' h => hmono hx hx' h
  have hTsg : ∀ q : ℝ, turnDepth ξα ξα 1 (sg * q) = turnDepth ξα ξα 1 q := by
    intro q
    cases o
    · simp only [hsg, Bool.cond_false, neg_mul, one_mul, turnDepth_neg]
    · simp only [hsg, Bool.cond_true, one_mul]
  have hTabs : ∀ q : ℝ, turnDepth ξα ξα 1 |q| = turnDepth ξα ξα 1 q := by
    intro q
    rcases abs_choice q with h | h <;> rw [h]
    exact turnDepth_neg ξα ξα 1 q
  have hTle : ∀ q q' : ℝ, |q| ≤ |q'| → turnDepth ξα ξα 1 q ≤ turnDepth ξα ξα 1 q' := by
    intro q q' h
    rw [← hTabs q, ← hTabs q']
    exact (strictMonoOn_turnDepth hu hξα32 hξα hξα1).monotoneOn (abs_nonneg q) (abs_nonneg q') h
  have hTlt : ∀ q q' : ℝ, |q| < |q'| → turnDepth ξα ξα 1 q < turnDepth ξα ξα 1 q' := by
    intro q q' h
    rw [← hTabs q, ← hTabs q']
    exact strictMonoOn_turnDepth hu hξα32 hξα hξα1 (abs_nonneg q) (abs_nonneg q') h
  have hTpos : ∀ q : ℝ, 0 < turnDepth ξα ξα 1 q := turnDepth_pos hu hξα hξα32 hξα hξα1
  have hDp : ∀ bb, ∀ q : ℝ, |q| = p bb → turnDepth ξα ξα 1 q = d bb := by
    intro bb q hq
    rw [← hTabs q, hq, hpd bb]
  have h910 : turnDepth ξα ξα 1 (9 / 10) = 231 / 100 := by
    rw [turnDepth_of_ge ξα ξα 1 (by norm_num)]
    norm_num
  have hsqle : ∀ {u v : ℝ}, 0 ≤ v → v ≤ |u| → v ^ 2 ≤ u ^ 2 := by
    intro u v hv h
    rw [← sq_abs u]
    exact pow_le_pow_left₀ hv h 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hTsg, hρt₀, turnDepth_neg, h910]
  · rw [← hTsg, hρx₁]
    exact hDp o _ (by rw [abs_neg, abs_of_pos (hp0 o)])
  · rw [← hTsg, hρx₂]
    exact hDp (!o) _ (abs_of_pos (hp0 _))
  · rw [← hTsg, hρt₁, h910]
  · intro x hx
    refine ⟨(hTpos _).le, ?_⟩
    rw [← hTsg, ← h910]
    refine hTle _ _ ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10), abs_le]
    exact ⟨by rw [← hρt₀]; exact hle ht₀m hx hx.1, by rw [← hρt₁]; exact hle hx ht₁m hx.2⟩
  · intro x hx
    have hxm : x ∈ Icc t₀ t₁ := ⟨hx.1, by linarith [hx.2]⟩
    have h1 : sg * ρ x ≤ -p o := by rw [← hρx₁]; exact hle hxm hx₁m hx.2
    have h2 := hp0 o
    have h3 : p o ≤ |sg * ρ x| := by rw [abs_of_neg (by linarith)]; linarith
    refine ⟨by linarith, ?_, ?_, fun hxx => ?_⟩
    · rw [← hsq]
      exact (hp2 o).trans (hsqle h2.le h3)
    · rw [← hTsg, ← hDp o (-p o) (by rw [abs_neg, abs_of_pos h2])]
      exact hTle _ _ (by rw [abs_neg, abs_of_pos h2]; exact h3)
    · have h1' : sg * ρ x < -p o := by rw [← hρx₁]; exact hlt hxm hx₁m hxx
      rw [← hTsg, ← hDp o (-p o) (by rw [abs_neg, abs_of_pos h2])]
      exact hTlt _ _ (by rw [abs_neg, abs_of_pos h2, abs_of_neg (by linarith)]; linarith)
  · intro x hx
    have hxm : x ∈ Icc t₀ t₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : -p o ≤ sg * ρ x := by rw [← hρx₁]; exact hle hx₁m hxm hx.1
    have h1' : sg * ρ x ≤ -(3 / 4) := by rw [← hρz₁]; exact hle hxm hz₁m hx.2
    have h2 := hp0 o
    have h3 : (3 / 4 : ℝ) ≤ |sg * ρ x| := by rw [abs_of_neg (by linarith)]; linarith
    refine ⟨by linarith, ?_, ?_⟩
    · rw [← hsq]
      have h4 := hsqle (by norm_num) h3
      norm_num at h4 ⊢
      exact h4
    · rw [← hTsg, ← hDp o (-p o) (by rw [abs_neg, abs_of_pos h2])]
      exact hTle _ _ (by rw [abs_neg, abs_of_pos h2, abs_of_neg (by linarith)]; linarith)
  · intro x hx
    have hxm : x ∈ Icc t₀ t₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : -(3 / 4) ≤ sg * ρ x := by rw [← hρz₁]; exact hle hz₁m hxm hx.1
    have h1' : sg * ρ x ≤ 3 / 4 := by rw [← hρz₂]; exact hle hxm hz₂m hx.2
    have h3 : ρ x ^ 2 ≤ 9 / 16 := by
      rw [← hsq]
      have h4 := sq_le_sq' h1 h1'
      norm_num at h4 ⊢
      exact h4
    refine ⟨h3, ?_⟩
    rw [turnDepth_one_of_le ξα ξα h3]
    nlinarith [mul_le_mul_of_nonneg_left h3 hξα.le]
  · intro x hx
    have hxm : x ∈ Icc t₀ t₁ := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : 3 / 4 ≤ sg * ρ x := by rw [← hρz₂]; exact hle hz₂m hxm hx.1
    have h1' : sg * ρ x ≤ p (!o) := by rw [← hρx₂]; exact hle hxm hx₂m hx.2
    have h2 := hp0 (!o)
    have h3 : (3 / 4 : ℝ) ≤ |sg * ρ x| := by rw [abs_of_pos (by linarith)]; exact h1
    refine ⟨by linarith, ?_, ?_⟩
    · rw [← hsq]
      have h4 := hsqle (by norm_num) h3
      norm_num at h4 ⊢
      exact h4
    · rw [← hTsg, ← hDp (!o) (p (!o)) (abs_of_pos h2)]
      exact hTle _ _ (by rw [abs_of_pos h2, abs_of_pos (by linarith)]; exact h1')
  · intro x hx
    have hxm : x ∈ Icc t₀ t₁ := ⟨by linarith [hx.1], hx.2⟩
    have h1 : p (!o) ≤ sg * ρ x := by rw [← hρx₂]; exact hle hx₂m hxm hx.1
    have h2 := hp0 (!o)
    have h3 : p (!o) ≤ |sg * ρ x| := by rw [abs_of_pos (by linarith)]; exact h1
    refine ⟨by linarith, ?_, ?_, fun hxx => ?_⟩
    · rw [← hsq]
      exact (hp2 (!o)).trans (hsqle h2.le h3)
    · rw [← hTsg, ← hDp (!o) (p (!o)) (abs_of_pos h2)]
      exact hTle _ _ (by rw [abs_of_pos h2]; exact h3)
    · have h1' : p (!o) < sg * ρ x := by rw [← hρx₂]; exact hlt hx₂m hxm hxx
      rw [← hTsg, ← hDp (!o) (p (!o)) (abs_of_pos h2)]
      exact hTlt _ _ (by rw [abs_of_pos h2, abs_of_pos (by linarith)]; exact h1')

/-- The coordinate between the two lines of the strands lies in `[-1, 1]`. -/
theorem capCoord_mem_Icc (q : ℝ) : capCoord q ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (by rw [← sq_le_one_iff_abs_le_one, capCoord_sq]; exact capProfile_le_one _)

/-- **The levels along the cut window.**  In the situation of `capWindow_depths`, let `lg` be
the squeezed level of the points of the depths `d bb` of the two lines of the strands, the
points of these lines at smaller depths and all the points of the chart up to the depth `2 ξ`
lying on the wall side of `lg`, the points of the lines at greater depths strictly on the other
side.  Then the level of the window is `lg` at the two cuts `x₁`, `x₂`, on the wall side of
`lg` between them and strictly on the other side elsewhere. -/
theorem capWindow_levels {r : Bool} {ξα lg : ℝ} (hξα : 0 < ξα) (hξα1 : ξα ≤ 1)
    {ρ : ℝ → ℝ} {o : Bool} {t₀ x₁ z₁ z₂ x₂ t₁ : ℝ} {p d : Bool → ℝ} (hp0 : ∀ bb, 0 < p bb)
    (hp2 : ∀ bb, 1 / 2 ≤ p bb ^ 2) (hpd : ∀ bb, turnDepth ξα ξα 1 (p bb) = d bb)
    (hord : t₀ < x₁ ∧ x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ x₂ < t₁)
    (hmono : StrictMonoOn (fun x => cond o 1 (-1) * ρ x) (Icc t₀ t₁))
    (hρt₀ : cond o 1 (-1) * ρ t₀ = -(9 / 10)) (hρx₁ : cond o 1 (-1) * ρ x₁ = -p o)
    (hρz₁ : cond o 1 (-1) * ρ z₁ = -(3 / 4)) (hρz₂ : cond o 1 (-1) * ρ z₂ = 3 / 4)
    (hρx₂ : cond o 1 (-1) * ρ x₂ = p (!o)) (hρt₁ : cond o 1 (-1) * ρ t₁ = 9 / 10)
    (hd : ∀ bb, (chartLevel ψ (d bb, cond bb (-1) 1) + 1) / 3 = lg)
    (hlevin : ∀ bb, ∀ e ∈ Icc 0 (d bb),
      cond r (lg ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3)
        ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ lg))
    (hlevout : ∀ bb, ∀ e ∈ Ioc (d bb) (231 / 100),
      cond r ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 < lg)
        (lg < (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3))
    (hturn : ∀ q ∈ Icc (0 : ℝ) (2 * ξα) ×ˢ Icc (-1 : ℝ) 1,
      cond r (lg < (chartLevel ψ q + 1) / 3) ((chartLevel ψ q + 1) / 3 < lg)) :
    (chartLevel ψ (turnDepth ξα ξα 1 (ρ x₁), capCoord (ρ x₁)) + 1) / 3 = lg ∧
      (chartLevel ψ (turnDepth ξα ξα 1 (ρ x₂), capCoord (ρ x₂)) + 1) / 3 = lg ∧
      (∀ x ∈ Icc x₁ x₂,
        cond r (lg ≤ (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3)
          ((chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3 ≤ lg)) ∧
      ∀ x ∈ Icc t₀ t₁, x ∉ Icc x₁ x₂ →
        cond r ((chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3 < lg)
          (lg < (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3) := by
  obtain ⟨-, hDx₁, hDx₂, -, hDmem, hA, hB, hC, hF, hE⟩ :=
    capWindow_depths hξα hξα1 hp0 hp2 hpd hord hmono hρt₀ hρx₁ hρz₁ hρz₂ hρx₂ hρt₁
  obtain ⟨hx₁, hxz₁, hz, hzx₂, hx₂⟩ := hord
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hTpos : ∀ q : ℝ, 0 < turnDepth ξα ξα 1 q :=
    turnDepth_pos hu hξα (by linarith) hξα hξα1
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx hxn => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hB x₁ ⟨le_rfl, hxz₁.le⟩
    rw [(capCoord_of_leg o (by linarith)).1 h1, hDx₁, hd o]
  · obtain ⟨h1, h2, -⟩ := hF x₂ ⟨hzx₂.le, le_rfl⟩
    rw [(capCoord_of_leg o (by linarith)).2 h1, hDx₂, hd (!o)]
  · rcases le_total x z₁ with hxz | hxz
    · obtain ⟨h1, h2, h3⟩ := hB x ⟨hx.1, hxz⟩
      rw [(capCoord_of_leg o (by linarith)).1 h1]
      exact hlevin o _ ⟨(hTpos _).le, h3⟩
    · rcases le_total x z₂ with hxz' | hxz'
      · obtain ⟨-, h3⟩ := hC x ⟨hxz, hxz'⟩
        have h := hturn (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x))
          ⟨⟨(hTpos _).le, h3⟩, capCoord_mem_Icc _⟩
        cases r
        · exact le_of_lt h
        · exact le_of_lt h
      · obtain ⟨h1, h2, h3⟩ := hF x ⟨hxz', hx.2⟩
        rw [(capCoord_of_leg o (by linarith)).2 h1]
        exact hlevin (!o) _ ⟨(hTpos _).le, h3⟩
  · rcases lt_or_ge x x₁ with hxx | hxx
    · obtain ⟨h1, h2, -, h4⟩ := hA x ⟨hx.1, hxx.le⟩
      rw [(capCoord_of_leg o h2).1 h1]
      exact hlevout o _ ⟨h4 hxx, (hDmem x hx).2⟩
    · have hxx' : x₂ < x := by
        by_contra hcon
        exact hxn ⟨hxx, not_lt.1 hcon⟩
      obtain ⟨h1, h2, -, h4⟩ := hE x ⟨hxx'.le, hx.2⟩
      rw [(capCoord_of_leg o h2).2 h1]
      exact hlevout (!o) _ ⟨h4 hxx', (hDmem x hx).2⟩

/-- **The ruled form of the straightened turn.**  At a point of the turn at whose level the cut
is `1`, the straightened squeezed turn is the point of the ruled band between the transversals
of the ends of the strand `o` and of the other strand, with the weight of the coordinate of the
point between the two lines, read from the line of the strand `o`. -/
theorem stripChart_straightTurn_ruled (o : Bool) {θ : ℝ → ℝ}
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) (ξ μ : ℝ) {q t : ℝ}
    (hθ : θ ((chartLevel ψ (turnDepth ξ μ 1 q, capCoord q) + 1) / 3) = 1) :
    stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξ μ (q, t)) =
      stripPt ((chartLevel ψ (turnDepth ξ μ 1 q, capCoord q) + 1) / 3)
        ((pictureEnd ψ f o).1 + (1 + cond o 1 (-1) * capCoord q) / 2 *
          ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
        ((1 - (1 + cond o 1 (-1) * capCoord q) / 2) * pictureEndHeight f o t +
          (1 + cond o 1 (-1) * capCoord q) / 2 * pictureEndHeight f (!o) t) := by
  have key : ∀ {x y y' h h' : ℝ}, y = y' → h = h' → stripPt x y h = stripPt x y' h' := by
    rintro x y y' h h' rfl rfl
    rfl
  have hθ' : θ (collarChart ψ f (chartTurn ξ μ 1 (q, t)) 0) = 1 := by
    rw [collarChart_apply_zero]
    exact hθ
  rw [stripChart_straightTurn_of_eq_one (by norm_num) le_rfl ψ f ξ μ (p := (q, t)) hθ',
    collarChart_apply_zero]
  show stripPt ((chartLevel ψ (turnDepth ξ μ 1 q, capCoord q) + 1) / 3) _ _ = _
  cases o
  · refine key ?_ ?_
    · simp only [pictureEnd, Bool.cond_false, Bool.not_false, Bool.cond_true]
      ring
    · simp only [pictureEndHeight, Bool.cond_false, Bool.not_false, Bool.cond_true]
      ring
  · refine key ?_ ?_
    · simp only [pictureEnd, Bool.cond_false, Bool.not_true, Bool.cond_true]
      ring
    · simp only [pictureEndHeight, Bool.cond_false, Bool.not_true, Bool.cond_true]
      ring

/-- The level of a point of the straightened turn, read through the chart of the strip. -/
theorem stripChart_straightTurn_fst (θ : ℝ → ℝ) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ)
    (f : ℝ → ℝ) (ξ μ q t : ℝ) :
    ((stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξ μ (q, t))).1.1 : ℝ) =
      (chartLevel ψ (turnDepth ξ μ 1 q, capCoord q) + 1) / 3 := by
  rw [stripChart_straightTurn (by norm_num) le_rfl, straightenPt_fst, collarPt_halfChart_fst]
  rfl

/-- Off an arc of a window which is shorter than a period, two germs which coincide off the arc
have the same bands at the parameters of the window. -/
theorem apply_eq_of_eqOffArc_window {n m : ℕ} {c c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {k₃ : Fin n ⊕ Fin m} {t₀ t₁ y₁ y₂ x : ℝ}
    (h : EqOffArc c' c a' a k₃ y₁ y₂) (hlt : t₁ - t₀ < 1) (hy₁ : t₀ ≤ y₁) (hy₂ : y₂ ≤ t₁)
    (hmem : Icc t₀ t₁ ⊆ interior (coreDom (n := n) (m := m) k₃)) (hx : x ∈ Icc t₀ t₁)
    (hxy : x ∉ Icc y₁ y₂) (t : ℝ) : Sum.elim c' a' k₃ (x, t) = Sum.elim c a k₃ (x, t) := by
  refine h k₃ x (interior_subset (hmem hx)) (fun ⟨s', hs', hsame⟩ => hxy ?_) t
  have hlt' : |s' - x| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, hx.1, hx.2]
  rw [eq_of_sameParam_of_abs_sub_lt hsame hlt']
  exact hs'

end Skein.Bigon
