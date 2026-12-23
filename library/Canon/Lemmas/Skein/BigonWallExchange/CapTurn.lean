/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnCases
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnChain
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnCuts
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnDeriv
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnFree
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnLeg
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnLevel
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnOccur
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnRead
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnSlab
import Canon.Lemmas.Skein.BigonWallExchange.CapTurnWindow
import Canon.Lemmas.Skein.BigonWallExchange.StrandProfile
import Canon.Lemmas.Skein.BigonWallExchange.StripTurn

/-!
# The cap of an exchange, moved to a turn of the strip

The cap of the collar of the third germ of an exchange at a wall of the strip is a window of the
squeezed standard cap of the picture.  This file moves it, by germs with the same values which
coincide with the given one off the window, to a turn of the strip in the zone of the straight
legs, and lists the bands of the final window: bands of the turn, straight bands of the two
strands below the feet of the turn, and straightened squeezed strand bands.

The cap is first moved to a turn of the chart and straightened together with the strands
(`Skein.Bigon.exists_straightTurn_of_capWindow`); the window is then cut on its two legs at one
level, beyond which the cut of the straightening is `1` (`Skein.Bigon.exists_capTurn_levels`,
`Skein.Bigon.exists_capWindow_cuts`), and the sub-window between the cuts, which is in the ruled
form of the bigon, is moved to the standard turn (`Skein.Bigon.exists_stripTurn_family`).

## Main results

* `Skein.Bigon.exists_capTurn_germ`: the germ of the turn of the strip, with the bands of its
  window inside and outside the sub-window.
* `Skein.Bigon.exists_stripTurn_of_straightTurn`: the list of the bands of the window, from the
  straightened window.
* `Skein.Bigon.exists_stripTurn_of_capWindow`: the cap of the collar of the third germ of an
  exchange is moved to a turn of the strip, and the bands of its window are listed.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R] {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}

/-- **The germ of the turn of the strip.**  In the situation of the main theorem, after the
straightening: the germ given by the turn of the strip on the sub-window `[x₁, x₂]` of the
window, cut on the two legs at the level `lg`, with the bands of its window: the straightened
strands of the two legs outside the sub-window, the ruled form of the turn inside. -/
theorem exists_capTurn_germ {r : Bool} (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ η : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (hbox : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - wallX r| ≤ η →
      (p.1.2, p.2) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    {ρ₀ : ℝ} (hρ₀' : ρ₀ ≤ 1 / 2)
    (hCH1 : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ζ (1, 0))
    (hne : (ψ (halfPlanePt 0 (-1))).2 ≠ (ψ (halfPlanePt 0 1)).2)
    {θ : ℝ → ℝ} {lamb lams : ℝ} (hcut : IsLevelCut r θ lamb lams) {lg ξα : ℝ} {d : Bool → ℝ}
    (hlg : cond r (lams ≤ lg ∧ 2 / 3 - η / 3 ≤ lg ∧ lg < 2 / 3)
      (lg ≤ lams ∧ lg ≤ 1 / 3 + η / 3 ∧ 1 / 3 < lg))
    (hξα : 0 < ξα)
    (hd : ∀ bb, 2 * ξα < d bb ∧ d bb ≤ ρ₀ ∧
      (chartLevel ψ (d bb, cond bb (-1) 1) + 1) / 3 = lg)
    (hlevin : ∀ bb, ∀ e ∈ Icc 0 (d bb),
      cond r (lg ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3)
        ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ lg))
    (hlevout : ∀ bb, ∀ e ∈ Ioc (d bb) (231 / 100),
      cond r ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 < lg)
        (lg < (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3))
    (hturn : ∀ q ∈ Icc (0 : ℝ) (2 * ξα) ×ˢ Icc (-1 : ℝ) 1,
      cond r (lg < (chartLevel ψ q + 1) / 3) ((chartLevel ψ q + 1) / 3 < lg))
    (w : Rˣ) (b : Bool) {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
      {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {k₃ : Fin n ⊕ Fin m} {ρ : ℝ → ℝ} {t₀ t₁ : ℝ} (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0)
    (hends : (Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
      (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10)))
    (hw : IsImplantWindow (stripChart (stripMid (1 / 3))) c a k₃ 0 1 t₀ t₁ (1 / 18)
      (fun p => straightTurn θ ψ f ξα ξα (ρ p.1, p.2))
      (exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁)))
    (hPw : ∀ x ∈ Icc t₀ t₁, stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξα ξα (ρ x, 0)) ∈
      exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁)) :
    ∃ (c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (o : Bool)
      (x₁ x₂ xc wd : ℝ) (X' : ℝ → ℝ),
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a' ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c a s t x → IsGermValue w b c' a' s t x) ∧
      EqOffArc c' c a' a k₃ t₀ t₁ ∧
      (t₀ ≤ x₁ ∧ x₁ < xc - wd ∧ 0 < wd ∧ xc + wd < x₂ ∧ x₂ ≤ t₁) ∧
      turnDepth ξα ξα 1 (ρ t₀) = 231 / 100 ∧ turnDepth ξα ξα 1 (ρ t₁) = 231 / 100 ∧
      turnDepth ξα ξα 1 (ρ x₁) = d o ∧ turnDepth ξα ξα 1 (ρ x₂) = d (!o) ∧
      (∀ x ∈ Icc t₀ t₁, turnDepth ξα ξα 1 (ρ x) ∈ Icc (0 : ℝ) (231 / 100)) ∧
      (∀ x ∈ Icc t₀ x₁, ∀ s, |s| ≤ 1 / 54 → Sum.elim c' a' k₃ (x, s) =
        straightStrand θ ψ f o (turnDepth ξα ξα 1 (ρ x), s)) ∧
      (∀ x ∈ Icc x₂ t₁, ∀ s, |s| ≤ 1 / 54 → Sum.elim c' a' k₃ (x, s) =
        straightStrand θ ψ f (!o) (turnDepth ξα ξα 1 (ρ x), s)) ∧
      (∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ 1 / 54 → Sum.elim c' a' k₃ (x, s) =
        stripPt (X' x)
          ((pictureEnd ψ f o).1 + Real.smoothTransition (((x - xc) / wd + 1) / 2) *
            ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
          ((1 - Real.smoothTransition (((x - xc) / wd + 1) / 2)) * pictureEndHeight f o s +
            Real.smoothTransition (((x - xc) / wd + 1) / 2) * pictureEndHeight f (!o) s)) ∧
      Continuous X' ∧ X' x₁ = lg ∧ X' x₂ = lg ∧
      (∀ x, |x - xc| ≤ wd →
        X' x = cond r (11 / 12) (1 / 12) + cond r (-(1 / 24)) (1 / 24) * ((x - xc) / wd) ^ 2) ∧
      (∀ x ∈ Icc x₁ x₂, wd < |x - xc| →
        cond r (X' x < cond r (11 / 12) (1 / 12) + cond r (-(1 / 24)) (1 / 24))
          (cond r (11 / 12) (1 / 12) + cond r (-(1 / 24)) (1 / 24) < X' x)) ∧
      (∀ x ∈ Icc x₁ x₂, cond r (lg ≤ X' x) (X' x ≤ lg)) ∧
      ∀ x ∈ Icc t₀ t₁, (x ≤ x₁ ∨ x₂ ≤ x) → Sum.elim c' a' k₃ (x, 0) ∈
        exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  classical
  have hlt_x : t₀ < t₁ := hw.lt_x
  have hlt1 : t₁ - t₀ < 1 := by simpa using hw.lt
  have hmem : Icc t₀ t₁ ⊆ interior (coreDom (n := n) (m := m) k₃) := by
    simpa only [zero_add, one_mul] using hw.mem
  have hstd : ∀ x ∈ Icc t₀ t₁, ∀ t, |t| ≤ 1 / 18 → Sum.elim c a k₃ (x, t) =
      stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξα ξα (ρ x, t)) := by
    intro x hx t ht
    simpa only [zero_add, one_mul] using hw.std x hx t ht
  have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hξα1 : ξα ≤ 1 := by linarith [(hd true).1, (hd true).2.1]
  have hξα32 : ξα ≤ 3 / 2 := by linarith
  -- the cap parameters of the ends of the sub-window
  have hp : ∀ bb, ∃ p : ℝ, 0 < p ∧ 1 / 2 ≤ p ^ 2 ∧ p ^ 2 ≤ 81 / 100 ∧
      turnDepth ξα ξα 1 p = d bb := fun bb =>
    exists_turnDepth_one_eq ξα (by linarith [(hd bb).1]) (by linarith [(hd bb).2.1])
  choose p hp0 hp2 hp2' hpd using hp
  have hp34 : ∀ bb, 3 / 4 < p bb ∧ p bb < 9 / 10 := by
    intro bb
    constructor
    · by_contra hcon
      have hle : p bb ^ 2 ≤ 9 / 16 := by nlinarith [hp0 bb]
      have h1 : turnDepth ξα ξα 1 (p bb) = ξα + ξα * p bb ^ 2 := turnDepth_one_of_le ξα ξα hle
      nlinarith [(hd bb).1, hpd bb, mul_le_mul_of_nonneg_left hle hξα.le]
    · by_contra hcon
      have h1 : turnDepth ξα ξα 1 (p bb) = 3 / 2 + p bb ^ 2 :=
        turnDepth_of_ge ξα ξα 1 (by nlinarith)
      nlinarith [(hd bb).2.1, hpd bb]
  obtain ⟨o, x₁, z₁, z₂, x₂, hx₁, hxz₁, hz, hzx₂, hx₂, hmono, hder, hρt₀, hρx₁, hρz₁, hρz₂,
    hρx₂, hρt₁⟩ := exists_capWindow_cuts hρ hlt_x hρ' hends hp34
  have hord : t₀ < x₁ ∧ x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂ ∧ x₂ < t₁ := ⟨hx₁, hxz₁, hz, hzx₂, hx₂⟩
  obtain ⟨hDt₀, hDx₁, hDx₂, hDt₁, hDmem, hA, -, -, -, hE⟩ :=
    capWindow_depths hξα hξα1 hp0 hp2 hpd hord hmono hρt₀ hρx₁ hρz₁ hρz₂ hρx₂ hρt₁
  obtain ⟨hXx₁, hXx₂, hXin, hXout⟩ := capWindow_levels (r := r) (ψ := ψ) hξα hξα1 hp0 hp2 hpd
    hord hmono hρt₀ hρx₁ hρz₁ hρz₂ hρx₂ hρt₁ (fun bb => (hd bb).2.2) hlevin hlevout hturn
  obtain ⟨hSsm, hS₀, hS₁, hSm, hreg, hleg₀, hleg₁⟩ := capWindow_deriv hψ hwall hCH1 hξα hξα1 hρ
    hp0 hp2 hpd hord hmono hρt₀ hρx₁ hρz₁ hρz₂ hρx₂ hρt₁ hder (fun bb => (hd bb).2.1)
    (by linarith [(hd true).1, (hd true).2.1])
  -- the level and the weight along the window
  set X : ℝ → ℝ := fun x => (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3
    with hX
  set Sr : ℝ → ℝ := fun x => (1 + cond o 1 (-1) * capCoord (ρ x)) / 2 with hSr
  have hXsm : ContDiff ℝ ∞ X := contDiff_turnLevel hψ hξα hξα32 hξα hξα1 hρ
  have hXx₁' : X x₁ = lg := hXx₁
  have hXx₂' : X x₂ = lg := hXx₂
  have hX23 : ∀ x, 1 / 3 ≤ X x ∧ X x ≤ 2 / 3 := by
    intro x
    have h := chartLevel_mem ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x))
    constructor
    · show 1 / 3 ≤ (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3
      linarith [h.1]
    · show (chartLevel ψ (turnDepth ξα ξα 1 (ρ x), capCoord (ρ x)) + 1) / 3 ≤ 2 / 3
      linarith [h.2]
  have hlg01 : 1 / 3 ≤ lg ∧ lg ≤ 2 / 3 := by
    rw [← hXx₁']
    exact hX23 x₁
  -- the cut is `1` on the sub-window and on the parts of the lines of the strands before it
  have hθlg : ∀ v : ℝ, cond r (lg ≤ v) (v ≤ lg) → θ v = 1 := by
    intro v hv
    refine hcut.eq_one _ ?_
    cases r
    · exact hv.trans hlg.1
    · exact hlg.1.trans hv
  have hθ1 : ∀ x ∈ Icc x₁ x₂, θ (X x) = 1 := fun x hx => hθlg _ (hXin x hx)
  -- the turn of the strip
  set ξ : ℝ := cond r (11 / 12) (1 / 12) with hξdef
  set mm : ℝ := cond r (-(1 / 24)) (1 / 24) with hmmdef
  have hξmm : cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ) := by
    cases r
    · simp only [hξdef, hmmdef, Bool.cond_false]
      norm_num
    · simp only [hξdef, hmmdef, Bool.cond_true]
      norm_num
  have he : (pictureEnd ψ f o).1 ≠ (pictureEnd ψ f (!o)).1 := by
    cases o
    · simpa [pictureEnd] using hne.symm
    · simpa [pictureEnd] using hne
  have hhsm : ∀ bb, ContDiff ℝ ∞ (pictureEndHeight f bb) := by
    intro bb
    cases bb
    · exact contDiff_lowerLeg hf
    · exact contDiff_height_leg hf 1
  have hhd : ∀ bb, 0 < deriv (pictureEndHeight f bb) 0 := by
    intro bb
    cases bb
    · exact deriv_lowerLeg_pos hf 0
    · exact deriv_height_leg_pos hf 1 0
  have hsub : Icc x₁ x₂ ⊆ Icc t₀ t₁ := Icc_subset_Icc hx₁.le hx₂.le
  have hform : ∀ x ∈ Icc x₁ x₂, ∀ t, |t| ≤ 1 / 18 → Sum.elim c a k₃ (0 + 1 * x, t) =
      stripPt (X x) ((pictureEnd ψ f o).1 + Sr x * ((pictureEnd ψ f (!o)).1 -
        (pictureEnd ψ f o).1))
        ((1 - Sr x) * pictureEndHeight f o t + Sr x * pictureEndHeight f (!o) t) := by
    intro x hx t ht
    rw [zero_add, one_mul, hstd x (hsub hx) t ht]
    exact stripChart_straightTurn_ruled o ψ f ξα ξα (hθ1 x hx)
  have hX01 : X x₁ ∈ Ioo (0 : ℝ) 1 := by
    rw [hXx₁']
    exact ⟨by linarith [hlg01.1], by linarith [hlg01.2]⟩
  have hlo : ∀ x ∈ Icc x₁ x₂, cond r (X x₁ ≤ X x) (X x ≤ X x₁) := by
    intro x hx
    rw [hXx₁']
    exact hXin x hx
  have hlevel : cond r (mm < 0 ∧ ξ < 1 ∧ ∀ x ∈ Icc x₁ x₂, X x < ξ + 4 * mm)
      (0 < mm ∧ 0 < ξ ∧ ∀ x ∈ Icc x₁ x₂, ξ + 4 * mm < X x) := by
    cases r
    · refine ⟨by simp only [hmmdef, Bool.cond_false]; norm_num,
        by simp only [hξdef, Bool.cond_false]; norm_num, fun x _ => ?_⟩
      have h := (hX23 x).1
      simp only [hξdef, hmmdef, Bool.cond_false]
      linarith
    · refine ⟨by simp only [hmmdef, Bool.cond_true]; norm_num,
        by simp only [hξdef, Bool.cond_true]; norm_num, fun x _ => ?_⟩
      have h := (hX23 x).2
      simp only [hξdef, hmmdef, Bool.cond_true]
      linarith
  have hfreeG : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ v S' : ℝ, S' ∈ Icc (0 : ℝ) 1 →
      cond r (X x₁ ≤ v ∧ v ≤ ξ) (ξ ≤ v ∧ v ≤ X x₁) →
      core c a k s = stripPt v
        ((pictureEnd ψ f o).1 + S' * ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
        ((1 - S') * (pictureEnd ψ f o).2 + S' * (pictureEnd ψ f (!o)).2) →
      ∃ x ∈ Icc x₁ x₂, SameParam k k₃ s (0 + 1 * x) := by
    rw [hXx₁']
    refine capWindow_free hf hK hbox hg hw o ?_ ?_ hXout
    · cases r
      · exact ⟨hlg01.2, hlg.2.1⟩
      · exact ⟨hlg.2.1, hlg01.1⟩
    · cases r
      · simp only [hξdef, Bool.cond_false]
        norm_num
      · simp only [hξdef, Bool.cond_true]
        norm_num
  obtain ⟨C, A, hfam, hC0, hA0, heq, X', xc, wd, hwd, hyw, hwy, hX'sm, hX'off, hband, hpar,
      hfeet, hlow⟩ :=
    exists_stripTurn_family r hg (k₀ := k₃) (s₀ := 0) (ℓ := 1) (x₁ := x₁) (x₂ := x₂)
      (y₁ := (x₁ + z₁) / 2) (y₂ := (z₂ + x₂) / 2) (z₁ := z₁) (z₂ := z₂) (ρ := 1 / 18) one_pos
      (by linarith) (by norm_num) ⟨by linarith, by linarith, hz, by linarith, by linarith⟩
      (by simpa only [zero_add, one_mul] using hsub.trans hmem)
      he (hhsm o) (hhsm (!o)) (pictureEndHeight_zero ψ f o) (pictureEndHeight_zero ψ f (!o))
      (hhd o) (hhd (!o)) hXsm hSsm hform hS₀ hS₁ hSm hreg hleg₀ hleg₁ hX01 hlo hlevel hfreeG
  -- the final germ
  have heq1 : EqOffArc (C 1) c (A 1) a k₃ ((x₁ + z₁) / 2) ((z₂ + x₂) / 2) := by
    simpa only [zero_add, one_mul] using heq 1 hu
  have hoff : ∀ x ∈ Icc t₀ t₁, (x ≤ x₁ ∨ x₂ ≤ x) → ∀ t,
      Sum.elim (C 1) (A 1) k₃ (x, t) = Sum.elim c a k₃ (x, t) := by
    intro x hx hxx t
    refine apply_eq_of_eqOffArc_window heq1 hlt1 (by linarith) (by linarith) hmem hx
      (fun hxy => ?_) t
    rcases hxx with h | h
    · linarith [hxy.1]
    · linarith [hxy.2]
  have hsgn : ∀ q : ℝ, cond (!o) 1 (-1) * q = -(cond o 1 (-1) * q) := by
    intro q
    cases o <;> simp
  have hout₀ : ∀ x ∈ Icc t₀ x₁, ∀ s, |s| ≤ 1 / 54 → Sum.elim (C 1) (A 1) k₃ (x, s) =
      straightStrand θ ψ f o (turnDepth ξα ξα 1 (ρ x), s) := by
    intro x hx s hs
    have hxm : x ∈ Icc t₀ t₁ := ⟨hx.1, by linarith [hx.2]⟩
    rw [hoff x hxm (Or.inl hx.2) s, hstd x hxm s (by linarith)]
    exact stripChart_straightTurn_of_leg (by norm_num) le_rfl θ ψ f ξα ξα o (hA x hx).1
      (hA x hx).2.1
  have hout₁ : ∀ x ∈ Icc x₂ t₁, ∀ s, |s| ≤ 1 / 54 → Sum.elim (C 1) (A 1) k₃ (x, s) =
      straightStrand θ ψ f (!o) (turnDepth ξα ξα 1 (ρ x), s) := by
    intro x hx s hs
    have hxm : x ∈ Icc t₀ t₁ := ⟨by linarith [hx.1], hx.2⟩
    rw [hoff x hxm (Or.inr hx.1) s, hstd x hxm s (by linarith)]
    exact stripChart_straightTurn_of_leg (by norm_num) le_rfl θ ψ f ξα ξα (!o)
      (by rw [hsgn]; linarith [(hE x hx).1]) (hE x hx).2.1
  have hin : ∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ 1 / 54 → Sum.elim (C 1) (A 1) k₃ (x, s) =
      stripPt (X' x)
        ((pictureEnd ψ f o).1 + Real.smoothTransition (((x - xc) / wd + 1) / 2) *
          ((pictureEnd ψ f (!o)).1 - (pictureEnd ψ f o).1))
        ((1 - Real.smoothTransition (((x - xc) / wd + 1) / 2)) * pictureEndHeight f o s +
          Real.smoothTransition (((x - xc) / wd + 1) / 2) * pictureEndHeight f (!o) s) := by
    intro x hx s hs
    simpa only [zero_add, one_mul] using hband x hx s (by linarith)
  have hxs : t₀ ≤ x₁ ∧ x₁ < xc - wd ∧ 0 < wd ∧ xc + wd < x₂ ∧ x₂ ≤ t₁ :=
    ⟨hx₁.le, by linarith, hwd, by linarith, hx₂.le⟩
  have hlow' : ∀ x ∈ Icc x₁ x₂, cond r (lg ≤ X' x) (X' x ≤ lg) := by
    intro x hx
    have h := hlow x hx
    rw [hXx₁'] at h
    exact h
  have hX'₁ : X' x₁ = lg := by
    rw [hX'off x₁ (fun h => by linarith [h.1]), hXx₁']
  have hX'₂ : X' x₂ = lg := by
    rw [hX'off x₂ (fun h => by linarith [h.2]), hXx₂']
  refine ⟨C 1, A 1, o, x₁, x₂, xc, wd, X', hfam.isTangleGerm hu, fun s t x hv => ?_,
    heq1.mono (by linarith) (by linarith), hxs, hDt₀, hDt₁, hDx₁, hDx₂, hDmem, hout₀, hout₁, hin,
    hX'sm.continuous, hX'₁, hX'₂, hpar, hfeet, hlow', fun x hx hxx => ?_⟩
  · exact IsGermValue.of_isTangleGermFamily hfam (by rw [hC0, hA0]; exact hv)
  · rw [hoff x hx hxx 0, hstd x hx 0 (by norm_num)]
    exact hPw x hx

/-- **The turn of the strip from the straightened window.**  In the situation of the main theorem,
after the straightening: the germ of the turn of the strip, with the list of the bands of its
window. -/
theorem exists_stripTurn_of_straightTurn {r : Bool} (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ η : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁)
    (hbox : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - wallX r| ≤ η →
      (p.1.2, p.2) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    {ρ₀ : ℝ} (hρ₀' : ρ₀ ≤ 1 / 2)
    (hCH1 : ∀ ζ ∈ Ioc (0 : ℝ) ρ₀ ×ˢ Icc (-1 : ℝ) 1,
      0 < (1 - 2 * ((ψ 0).1 : ℝ)) * fderiv ℝ (chartLevel ψ) ζ (1, 0))
    (hne : (ψ (halfPlanePt 0 (-1))).2 ≠ (ψ (halfPlanePt 0 1)).2)
    {θ : ℝ → ℝ} {lamb lams : ℝ} (hcut : IsLevelCut r θ lamb lams) {lg ξα : ℝ} {d : Bool → ℝ}
    (hlg : cond r (lams ≤ lg ∧ 2 / 3 - η / 3 ≤ lg ∧ lg < 2 / 3)
      (lg ≤ lams ∧ lg ≤ 1 / 3 + η / 3 ∧ 1 / 3 < lg))
    (hξα : 0 < ξα)
    (hd : ∀ bb, 2 * ξα < d bb ∧ d bb ≤ ρ₀ ∧
      (chartLevel ψ (d bb, cond bb (-1) 1) + 1) / 3 = lg)
    (hlevin : ∀ bb, ∀ e ∈ Icc 0 (d bb),
      cond r (lg ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3)
        ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ lg))
    (hlevout : ∀ bb, ∀ e ∈ Ioc (d bb) (231 / 100),
      cond r ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 < lg)
        (lg < (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3))
    (hturn : ∀ q ∈ Icc (0 : ℝ) (2 * ξα) ×ˢ Icc (-1 : ℝ) 1,
      cond r (lg < (chartLevel ψ q + 1) / 3) ((chartLevel ψ q + 1) / 3 < lg))
    (w : Rˣ) (b : Bool) {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
      {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {k₃ : Fin n ⊕ Fin m} {ρ : ℝ → ℝ} {t₀ t₁ : ℝ} (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hρ : ContDiff ℝ ∞ ρ) (hρ' : ∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0)
    (hends : (Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
      (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10)))
    (hw : IsImplantWindow (stripChart (stripMid (1 / 3))) c a k₃ 0 1 t₀ t₁ (1 / 18)
      (fun p => straightTurn θ ψ f ξα ξα (ρ p.1, p.2))
      (exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁)))
    (hPw : ∀ x ∈ Icc t₀ t₁, stripChart (stripMid (1 / 3)) (straightTurn θ ψ f ξα ξα (ρ x, 0)) ∈
      exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁)) :
    ∃ (c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ξ mm σ : ℝ),
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a' ∧ 0 < σ ∧
      (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c a s t x → IsGermValue w b c' a' s t x) ∧
      EqOffArc c' c a' a k₃ t₀ t₁ ∧
      cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ) ∧
      (∀ x ∈ Icc t₀ t₁,
        (∃ τ ∈ Icc (-1 : ℝ) 1, ∀ s, |s| ≤ σ → Sum.elim c' a' k₃ (x, s) =
          ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
            (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
              Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s)) ∨
        (∃ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) ∧
          ∀ s, |s| ≤ σ → Sum.elim c' a' k₃ (x, s) =
            stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∨
        ∃ (bb : Bool), ∃ e ∈ Icc (0 : ℝ) (231 / 100), ∀ s, |s| ≤ σ →
          Sum.elim c' a' k₃ (x, s) = straightStrand θ ψ f bb (e, s)) ∧
      (∀ τ ∈ Icc (-1 : ℝ) 1, ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ →
        Sum.elim c' a' k₃ (x, s) =
          ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
            (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
              Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s)) ∧
      (∀ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) →
        ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ → Sum.elim c' a' k₃ (x, s) =
          stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∧
      (∀ (bb : Bool), ∀ e ∈ Icc (0 : ℝ) (231 / 100), ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ →
        Sum.elim c' a' k₃ (x, s) = straightStrand θ ψ f bb (e, s)) ∧
      ∀ x ∈ Icc t₀ t₁, Sum.elim c' a' k₃ (x, 0) ∈
        exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) := by
  obtain ⟨c', a', o, x₁, x₂, xc, wd, X', hg', hval, heq, hxs, hDt₀, hDt₁, hDx₁, hDx₂, hDmem,
    hout₀, hout₁, hin, hX'c, hX'₁, hX'₂, hpar, hfeet, hlow', hPout⟩ :=
    exists_capTurn_germ hψ hf hwall hK hbox hρ₀' hCH1 hne hcut hlg hξα hd hlevin hlevout hturn
      w b hg hρ hρ' hends hw hPw
  have hlg01 : 1 / 3 ≤ lg ∧ lg ≤ 2 / 3 := by
    have h := chartLevel_mem ψ (d true, cond true (-1) 1)
    have h' := (hd true).2.2
    constructor <;> linarith [h.1, h.2]
  have hθlg : ∀ v : ℝ, cond r (lg ≤ v) (v ≤ lg) → θ v = 1 := by
    intro v hv
    refine hcut.eq_one _ ?_
    cases r
    · exact hv.trans hlg.1
    · exact hlg.1.trans hv
  set ξ : ℝ := cond r (11 / 12) (1 / 12) with hξdef
  set mm : ℝ := cond r (-(1 / 24)) (1 / 24) with hmmdef
  have hξmm : cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ) := by
    cases r
    · simp only [hξdef, hmmdef, Bool.cond_false]
      norm_num
    · simp only [hξdef, hmmdef, Bool.cond_true]
      norm_num
  -- the levels of the lines of the two strands
  have hlevc : ∀ bb : Bool, ContinuousOn
      (fun e : ℝ => (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3) (Icc 0 (d bb)) := by
    intro bb
    have h1 : ContinuousOn (chartLevel ψ) {q : ℝ × ℝ | 0 ≤ q.1} :=
      (contDiffOn_chartLevel_halfPlane hψ.1).continuousOn
    have h2 : ContinuousOn (fun e : ℝ => chartLevel ψ (e, cond bb (-1) 1)) (Icc 0 (d bb)) :=
      h1.comp (by fun_prop) fun e he => he.1
    exact (h2.add continuousOn_const).div_const 3
  have hlev₀ : ∀ bb : Bool,
      (chartLevel ψ (0, cond bb (-1) 1) + 1) / 3 = cond r (2 / 3) (1 / 3) := by
    intro bb
    have h : chartLevel ψ (0, cond bb (-1) 1) = wallX r :=
      (fst_halfPlanePt_eq hψ _).trans hwall
    rw [h]
    cases r <;> norm_num [wallX]
  have hlevm : ∀ bb : Bool, ∀ e ∈ Icc 0 (d bb),
      cond r (lg ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ∧
          (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ 2 / 3)
        (1 / 3 ≤ (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ∧
          (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3 ≤ lg) := by
    intro bb e he
    have h := hlevin bb e he
    have h' := chartLevel_mem ψ (e, cond bb (-1) 1)
    cases r
    · exact ⟨by linarith [h'.1], h⟩
    · exact ⟨h, by linarith [h'.2]⟩
  have hstr : ∀ bb : Bool, ∀ e ∈ Icc 0 (d bb), ∀ s, straightStrand θ ψ f bb (e, s) =
      stripPt ((chartLevel ψ (e, cond bb (-1) 1) + 1) / 3) (pictureEnd ψ f bb).1
        (pictureEndHeight f bb s) := fun bb e he s =>
    straightStrand_of_eq_one ψ f bb e s (hθlg _ (hlevin bb e he))
  have hDc : ContinuousOn (fun x => turnDepth ξα ξα 1 (ρ x)) (Icc t₀ t₁) :=
    ((contDiff_turnDepth ξα ξα).comp (contDiff_const.prodMk hρ)).continuous.continuousOn
  refine ⟨c', a', ξ, mm, 1 / 54, hg', by norm_num, hval, heq, hξmm, ?_, ?_⟩
  · exact capTurn_band_cases (B := fun x s => Sum.elim c' a' k₃ (x, s))
      (lev := fun bb e => (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3) hxs hDx₁ hDx₂ hDmem
      hout₀ hout₁ hin hpar hfeet hlow' hlevc hlev₀ (fun bb => (hd bb).2.2) hstr
  · obtain ⟨h2, h3, h4⟩ := capTurn_band_exists (B := fun x s => Sum.elim c' a' k₃ (x, s))
      (lev := fun bb e => (chartLevel ψ (e, cond bb (-1) 1) + 1) / 3) hxs hDc hDt₀ hDt₁ hDx₁
      hDx₂ hDmem hout₀ hout₁ hin hX'c.continuousOn hX'₁ hX'₂ hpar hlevm hstr hξmm
    refine ⟨h2, h3, h4, fun x hx => ?_⟩
    by_cases hxin : x ∈ Icc x₁ x₂
    · rw [hin x hxin 0 (by norm_num), pictureEndHeight_zero ψ f o,
        pictureEndHeight_zero ψ f (!o)]
      refine stripPt_mem_exchangeFree hf hK hbox o
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ ?_
      have h1 := hlow' x hxin
      have h2 : cond r (X' x < 1) (0 < X' x) := by
        by_cases hxw : |x - xc| ≤ wd
        · rw [hpar x hxw]
          have hsq : 0 ≤ ((x - xc) / wd) ^ 2 := sq_nonneg _
          cases r
          · simp only [hξdef, hmmdef, Bool.cond_false]
            nlinarith
          · simp only [hξdef, hmmdef, Bool.cond_true]
            nlinarith
        · have h3 := hfeet x hxin (not_le.1 hxw)
          cases r
          · simp only [hξdef, hmmdef, Bool.cond_false] at h3 ⊢
            linarith
          · simp only [hξdef, hmmdef, Bool.cond_true] at h3 ⊢
            linarith
      cases r
      · exact ⟨h2, h1.trans hlg01.2, h1.trans hlg.2.1⟩
      · exact ⟨hlg.2.1.trans h1, hlg01.1.trans h1, h2⟩
    · refine hPout x hx ?_
      by_contra hcon
      obtain ⟨h1, h2⟩ := not_or.1 hcon
      exact hxin ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩

/-- The cap of the collar of the third germ of an exchange is moved
to a turn of the strip, and the bands of its window are listed.  Let `(ψ, f)` be a picture at
the wall `r`, `[y₀, y₁] × [h₀, h₁]` a rectangle of the picture, and let every point over the
rectangle within the distance `η` of the wall lie in the part `x₀ ≤ 231/100` of the half-ball.
There is a level `lam₀` before the squeezed wall such that, for every level cut `θ` beyond
`lam₀` and every germ `(c, a)` of the strip which has the squeezed cap as a window `[t₀, t₁]`
of its component `k₃` (as the collar gives it) and no other core point in the free
region, there are a germ `(c', a')` with the values of `(c, a)`, equal to it off the window,
a turn `stripTurnPt e₀ e₁ ξ mm` in the zone of the straight legs and a width `σ > 0` such
that, the bands read for `|s| ≤ σ`:
* every band of the window of `(c', a')` is a band of the turn at a parameter of `[-1, 1]`,
  vertical, with the ruled heights; or a straight band of a strand at a level of the wall side
  below the feet of the turn; or a straightened squeezed strand band of a depth of
  `[0, 231/100]`;
* all these bands occur in the window;
* the points of the window lie in the free region. -/
theorem exists_stripTurn_of_capWindow {r : Bool} (hψ : IsOrientedHalfDisc orientation ψ)
    (hf : IsHeightChange f) (hwall : ((ψ 0).1 : ℝ) = wallX r) {y₀ y₁ h₀ h₁ η : ℝ}
    (hK : IsPictureRect ψ f y₀ y₁ h₀ h₁) (hη : 0 < η)
    (hbox : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, |(p.1.1 : ℝ) - wallX r| ≤ η →
      (p.1.2, p.2) ∈ Icc y₀ y₁ ×ˢ Icc h₀ h₁ →
      p ∈ Prod.map ψ f '' (standardHalfBall ∩ {z | z.1.1 0 ≤ 231 / 100}))
    (w : Rˣ) (b : Bool) :
    ∃ lam₀ : ℝ, cond r (lam₀ < 2 / 3) (1 / 3 < lam₀) ∧
      ∀ (θ : ℝ → ℝ) (lamb lams : ℝ), IsLevelCut r θ lamb lams →
        cond r (lam₀ ≤ lamb) (lamb ≤ lam₀) →
      ∀ {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
        {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
        {k₃ : Fin n ⊕ Fin m} {ρ : ℝ → ℝ} {t₀ t₁ : ℝ}, IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a →
        ContDiff ℝ ∞ ρ → t₀ < t₁ → t₁ - t₀ < 1 →
        Icc t₀ t₁ ⊆ interior (coreDom (n := n) (m := m) k₃) →
        (∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0) →
        ((Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
          (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10))) →
        (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
          Sum.elim c a k₃ (t, s) = collarPt (capRibbon ψ f (ρ t, s))) →
        (∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
          core c a k s ∈ exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) →
          ∃ t ∈ Icc t₀ t₁, SameParam k k₃ s t) →
        ∃ (c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
          (a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ξ mm σ : ℝ),
          IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a' ∧ 0 < σ ∧
          (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c a s t x → IsGermValue w b c' a' s t x) ∧
          EqOffArc c' c a' a k₃ t₀ t₁ ∧
          cond r (mm < 0 ∧ 5 / 6 < ξ + mm ∧ ξ < 1) (0 < mm ∧ ξ + mm < 1 / 6 ∧ 0 < ξ) ∧
          (∀ x ∈ Icc t₀ t₁,
            (∃ τ ∈ Icc (-1 : ℝ) 1, ∀ s, |s| ≤ σ → Sum.elim c' a' k₃ (x, s) =
              ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
                (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
                  Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s)) ∨
            (∃ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) ∧
              ∀ s, |s| ≤ σ → Sum.elim c' a' k₃ (x, s) =
                stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∨
            ∃ (bb : Bool), ∃ d ∈ Icc (0 : ℝ) (231 / 100), ∀ s, |s| ≤ σ →
              Sum.elim c' a' k₃ (x, s) = straightStrand θ ψ f bb (d, s)) ∧
          (∀ τ ∈ Icc (-1 : ℝ) 1, ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ →
            Sum.elim c' a' k₃ (x, s) =
              ((stripTurnPt (pictureEnd ψ f false) (pictureEnd ψ f true) ξ mm τ).1,
                (1 - Real.smoothTransition ((τ + 1) / 2)) * pictureEndHeight f false s +
                  Real.smoothTransition ((τ + 1) / 2) * pictureEndHeight f true s)) ∧
          (∀ (bb : Bool) (v : ℝ), cond r (2 / 3 ≤ v ∧ v < ξ + mm) (ξ + mm < v ∧ v ≤ 1 / 3) →
            ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ → Sum.elim c' a' k₃ (x, s) =
              stripPt v (pictureEnd ψ f bb).1 (pictureEndHeight f bb s)) ∧
          (∀ (bb : Bool), ∀ d ∈ Icc (0 : ℝ) (231 / 100), ∃ x ∈ Icc t₀ t₁, ∀ s, |s| ≤ σ →
            Sum.elim c' a' k₃ (x, s) = straightStrand θ ψ f bb (d, s)) ∧
          ∀ x ∈ Icc t₀ t₁, Sum.elim c' a' k₃ (x, 0) ∈
            exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁) :=
  by
  obtain ⟨ρ₀, lam₀, hρ₀, hρ₀', hlam₀, hJ, hD, hCH1, hB, hlev⟩ :=
    exists_straighten_depth hψ hf r hwall
  refine ⟨lam₀, hlam₀, fun θ lamb lams hcut hlb => ?_⟩
  intro n m c a k₃ ρ t₀ t₁ hg hρ ht hlt hwin hρ' hends hW hfree
  -- the cut vanishes on the levels of the part of the chart beyond the depth `ρ₀`
  have hθ0 : ∀ q ∈ Icc ρ₀ (231 / 100 : ℝ) ×ˢ Icc (-1 : ℝ) 1,
      θ ((chartLevel ψ q + 1) / 3) = 0 := by
    intro q hq
    have h := hlev q hq
    refine hcut.eq_zero _ ?_
    cases r
    · exact le_trans hlb h
    · exact le_trans h hlb
  -- the two ends of the picture lie over different points of the wall
  have hne : (ψ (halfPlanePt 0 (-1))).2 ≠ (ψ (halfPlanePt 0 1)).2 := by
    intro heq
    have h := hD (ρ₀, 0) ⟨⟨hρ₀, le_rfl⟩, by norm_num⟩
    have h0 : chartSecond ψ (0, 1) - chartSecond ψ (0, -1) = 0 := by
      show (ψ (halfPlanePt 0 1)).2 - (ψ (halfPlanePt 0 (-1))).2 = 0
      rw [heq, sub_self]
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  -- the level of the cuts of the window, the depths of its ends and the turn of the chart
  have hlevs := hcut.levels
  obtain ⟨lg, ξα, d, hlg, hξα, hd, hlevin, hlevout, hturn⟩ :=
    exists_capTurn_levels hψ r hwall hρ₀ hρ₀' hCH1 hlev
      (ls := cond r (max lams (2 / 3 - η / 3)) (min lams (1 / 3 + η / 3))) (by
        cases r
        · exact ⟨lt_min hlevs.1 (by linarith),
            (min_le_left _ _).trans_lt (hlevs.2.trans_le hlb)⟩
        · exact ⟨(hlb.trans_lt hlevs.1).trans_le (le_max_left _ _),
            max_lt hlevs.2 (by linarith)⟩)
  have hlg' : cond r (lams ≤ lg ∧ 2 / 3 - η / 3 ≤ lg ∧ lg < 2 / 3)
      (lg ≤ lams ∧ lg ≤ 1 / 3 + η / 3 ∧ 1 / 3 < lg) := by
    cases r
    · exact ⟨hlg.2.le.trans (min_le_left _ _), hlg.2.le.trans (min_le_right _ _), hlg.1⟩
    · exact ⟨(le_max_left _ _).trans hlg.1.le, (le_max_right _ _).trans hlg.1.le, hlg.2⟩
  have hξα1 : ξα ≤ 1 := by linarith [(hd true).1, (hd true).2.1]
  -- the chart turn and the straightening
  obtain ⟨cβ, aβ, hgβ, hvalβ, heqβ, hwβ, hPβ⟩ :=
    exists_straightTurn_of_capWindow hψ hf (hρ₀'.trans (by norm_num)) hJ hD hB hcut.smooth
      hcut.mem_Icc hθ0 hξα (hξα1.trans (by norm_num)) hξα hξα1 w b
      (P := exchangeFree r ψ f (Icc y₀ y₁ ×ˢ Icc h₀ h₁)) (fun _ hp => Or.inl hp) hg hρ ht hlt
      hwin hρ' hends hW hfree
  -- the turn of the strip
  obtain ⟨c', a', ξ, mm, σ, hg', hσ, hval', heq', hξmm, hL1, hL2, hL3, hL4, hL5⟩ :=
    exists_stripTurn_of_straightTurn hψ hf hwall hK hbox hρ₀' hCH1 hne hcut hlg' hξα hd hlevin
      hlevout hturn w b hgβ hρ hρ' hends hwβ hPβ
  exact ⟨c', a', ξ, mm, σ, hg', hσ, fun s t x hv => hval' s t x (hvalβ s t x hv),
    heq'.trans heqβ, hξmm, hL1, hL2, hL3, hL4, hL5⟩

end Skein.Bigon
