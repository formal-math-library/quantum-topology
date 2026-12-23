import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.FrozenWindow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.HandleDiscs
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseOrigin

/-!
# Handle windows at Morse events

After an isotopy of a short window about a Morse event the surface has a handle window: it is a
handle piece over a disc about the origin, of known shape, between two stretches of general
position.

## Main definitions

* `LinkCobordism.IsHandleWindow`.

## Main results

* `LinkCobordism.exists_handleWindow`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- From `t - ε` to `t + ε` the surface rests where the squared distance from the origin is at
least half `r ^ 2`, and over the disc of radius `r` it is the graph of `h`, at times that the
weight `w` mixes from those of the Morse form and the first one. -/
structure IsHandleWindow (T : LinkCobordism L₀ L₁) (t ε r σ σ' : ℝ) (w : ℝ → ℝ)
    (h : ℝ × ℝ → ℝ) : Prop where
  /-- The disc is not empty. -/
  radius_pos : 0 < r
  /-- The window is not empty. -/
  eps_pos : 0 < ε
  /-- The window is short. -/
  eps_le : 12 * ε ≤ r ^ 2
  /-- The window is inside the slab. -/
  subset : Icc (t - ε) (t + ε) ⊆ Icc 0 1
  /-- The height is smooth. -/
  contDiff : ContDiff ℝ ∞ h
  /-- The weight is continuous. -/
  continuous_weight : Continuous w
  /-- The weight is between nought and one. -/
  weight_mem : ∀ a, w a ∈ Icc (0 : ℝ) 1
  /-- It is one near the origin. -/
  weight_one : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1
  /-- It is nought near the rim. -/
  weight_zero : ∀ a, r ^ 2 / 2 ≤ a → w a = 0
  /-- It changes slowly against the window. -/
  weight_lipschitz : ∃ L, 2 * ε * L < 1 ∧ ∀ a b, |w a - w b| ≤ L * |a - b|
  /-- The pictures at the other times are in general position. -/
  generic : ∀ τ, τ ≠ t → |τ - t| ≤ ε → T.IsGenericOver τ univ
  /-- Nothing moves near and beyond the rim. -/
  rest : ∀ τ, |τ - t| ≤ ε → ∀ y : EuclideanSpace ℝ (Fin 3), r ^ 2 / 2 ≤ y 0 ^ 2 + y 1 ^ 2 →
    ((y, τ) ∈ T.carrier ↔ (y, t - ε) ∈ T.carrier)
  /-- The shape over the disc. -/
  mem_iff : ∀ τ, |τ - t| ≤ ε → ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
    ((y, τ) ∈ T.carrier ↔ y 2 = h (y 0, y 1) ∧
      w (y 0 ^ 2 + y 1 ^ 2) * (τ - t + ε) = σ * y 0 ^ 2 + σ' * y 1 ^ 2 + ε)
  /-- At the middle time nothing is critical away from the origin. -/
  regular_mid : ∀ q, q.2 = t → r ^ 2 / 16 ≤ q.1 0 ^ 2 + q.1 1 ^ 2 → ¬ T.IsCriticalPoint q
  /-- Over the closed disc it is a disc. -/
  disc : Nonempty ({q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc (0, 0) r) ∧
    q.2 ∈ Icc (t - ε) (t + ε)} ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Some isotopy of any short window about a Morse event gives it a handle window between two
stretches of general position. -/
theorem exists_handleWindow (T : LinkCobordism L₀ L₁) {p : SpaceTime}
    (hcrit : T.IsNondegenerateCriticalPoint p) (hvert : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ) {η : ℝ} (hη : 0 < η) :
    ∃ (a b : ℝ) (F : ℝ → SpaceTime ≃ SpaceTime),
      p.2 - η < a ∧ a < p.2 ∧ p.2 < b ∧ b < p.2 + η ∧ IsWindowIsotopy a b F ∧
      ∀ T' : LinkCobordism L₀ L₁, T'.carrier = F 1 '' T.carrier →
        ∃ (ε r σ σ' : ℝ) (w : ℝ → ℝ) (h : ℝ × ℝ → ℝ),
          (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧
          T'.IsHandleWindow p.2 ε r σ σ' w h ∧ a < p.2 - ε ∧ p.2 + ε < b ∧
          T'.MovieBetween a (p.2 - ε) ∧ T'.MovieBetween (p.2 + ε) b := by
  obtain ⟨F₁, T₁, σ, σ', r, δ, δ₀, h, hδ, hδδ₀, hδ₀η, h0, h1, hF₁, hT₁, -, hsig, hr, hh, hform,
    hgen₀, hgen₁⟩ := exists_morseWindow hcrit hvert halone hgen hη
  set t := p.2
  obtain ⟨w, L, hwc, hw, hw1, hw0, hwL, ε₀, hε₀, hfr⟩ := hform.exists_frozenWindow hh hr hδ
    (by linarith) (by linarith) hgen₀ fun τ hne hτ => hgen₁ τ hne (hτ.trans hδδ₀.le)
  set ε := min ε₀ (min (δ / 6) (min (r ^ 2 / 12) (1 / (2 * |L| + 1) / 2))) with hεdef
  have hεpos : 0 < ε := by positivity
  have hεδ : 6 * ε ≤ δ := by
    linarith [((min_le_right _ _).trans (min_le_left _ _) : ε ≤ δ / 6)]
  have hεr : 12 * ε ≤ r ^ 2 := by
    linarith [((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)) :
      ε ≤ r ^ 2 / 12)]
  have hεL : 2 * ε * L < 1 := by
    have h' : ε ≤ 1 / (2 * |L| + 1) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_div, le_div_iff₀ (by positivity)] at h'
    nlinarith [le_abs_self L, abs_nonneg L]
  obtain ⟨F₂, hF₂, hfrozen⟩ := hfr ε hεpos (min_le_left _ _)
  have hF₂' : IsWindowIsotopy (t - δ₀) (t + δ₀) F₂ := hF₂.mono (by linarith) (by linarith)
  refine ⟨t - δ₀, t + δ₀, fun s => (F₁ s).trans (F₂ s), by linarith, by linarith, by linarith,
    by linarith, hF₁.trans hF₂', fun T' hT' => ?_⟩
  have hcar : T'.carrier = F₂ 1 '' T₁.carrier := by
    rw [hT', hT₁, ← image_comp]
    rfl
  obtain ⟨hnear, hmid, hmix⟩ := hfrozen T' hcar
  have hall : ∀ τ, τ ≠ t → |τ - t| ≤ δ₀ → T'.IsGenericOver τ univ := fun τ hne hτ => by
    rcases le_or_gt |τ - t| (3 * ε) with e | e
    · exact hnear τ hne e
    · simpa using (hgen₁ τ hne hτ).image
        ((contDiff_apply_one hF₂.contDiff).differentiable (by simp))
        ((contDiff_symm_apply_one hF₂.contDiff_symm).differentiable (by simp)) (hF₂.snd_eq 1)
        (g := Equiv.refl (ℝ × ℝ)) differentiable_id differentiable_id
        (fun z hz => by
          rw [hF₂.eq_self 1 z fun hmem => by
            rw [hz, mem_Ioo] at hmem
            rw [lt_abs] at e
            rcases e with e | e <;> linarith [hmem.1, hmem.2]]
          rfl) hcar
  refine ⟨ε, r, σ, σ', w, h, hsig,
    ⟨hr, hεpos, hεr, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, hh, hwc, hw, hw1, hw0,
      ⟨L, hεL, hwL⟩, fun τ hne hτ => hnear τ hne (hτ.trans (by linarith)), fun τ hτ y hy => ?_,
      fun τ hτ y hy => ?_, hmid, hform.nonempty_homeomorph_of_frozen hsig hr hεpos
        (by linarith) hεr hεL hwc hw hw1 hw0 hwL hmix⟩,
    by linarith, by linarith, MovieBetween.of_isGenericOver (by linarith)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun τ hτ => hall τ (by intro e; linarith [hτ.2])
        (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)),
    MovieBetween.of_isGenericOver (by linarith)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun τ hτ => hall τ (by intro e; linarith [hτ.1])
        (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))⟩
  · rw [hmix y τ hτ, hmix y (t - ε) (by simp [abs_of_pos hεpos]), hw0 _ hy]
    simp
  · obtain ⟨w0, w1⟩ := hw (y 0 ^ 2 + y 1 ^ 2)
    obtain ⟨h2, h3⟩ := abs_le.1 hτ
    rw [hmix y τ hτ, hform y _ (abs_le.2 ⟨by nlinarith, by nlinarith⟩) hy]
    refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩ <;> linear_combination e

namespace IsHandleWindow

variable {T : LinkCobordism L₀ L₁} {t ε r σ σ' : ℝ} {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ}

/-- Near the middle a handle window has the normal form. -/
theorem hasMorseForm (hwin : T.IsHandleWindow t ε r σ σ' w h) :
    T.HasMorseForm t σ σ' (r / 2) ε h := fun y τ hτ hy => by
  rw [hwin.mem_iff τ hτ y (by nlinarith [sq_nonneg r]),
    hwin.weight_one _ (by positivity) (by linarith)]
  exact and_congr_right fun _ => ⟨fun e => by linarith, fun e => by linarith⟩

/-- Over the disc of a handle window the time has one critical point, non-degenerate. -/
theorem hasOneCriticalPointOver (hwin : T.IsHandleWindow t ε r σ σ' w h) (hσ : σ ≠ 0)
    (hσ' : σ' ≠ 0) : T.HasOneCriticalPointOver (t - ε) (t + ε) (0, 0) r := by
  have hε := hwin.eps_pos
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(hwin.subset (left_mem_Icc.2 (by linarith))).1],
      by linarith [(hwin.subset (right_mem_Icc.2 (by linarith))).2]⟩
  refine ⟨_, hwin.hasMorseForm.isNondegenerateCriticalPoint hwin.contDiff
    (half_pos hwin.radius_pos) hε ht hσ hσ',
    by simp [cylinderOver, roundDisc, sq_nonneg], ⟨by linarith, by linarith⟩,
    fun q hq _ hqt => ?_⟩
  have habs : |q.2 - t| ≤ ε := abs_le.2 ⟨by linarith [hqt.1], by linarith [hqt.2]⟩
  have hqt' : q.2 = t := by
    by_contra hne
    exact ((hwin.generic q.2 hne habs).1 q ⟨hq.1, rfl, trivial⟩).1 hq
  by_cases hsmall : q.1 0 ^ 2 + q.1 1 ^ 2 < (r / 2) ^ 2
  · exact hwin.hasMorseForm.eq_origin_of_isCriticalPoint hwin.contDiff hσ hσ' hq
      (by simp [hqt', hε]) hsmall
  · exact absurd hq (hwin.regular_mid q hqt' (by nlinarith [sq_nonneg r]))

/-- A handle window is a handle piece on every link that agrees outside the disc with the first
slice. -/
theorem isHandlePiece (hwin : T.IsHandleWindow t ε r σ σ' w h) (hσ : σ ≠ 0) (hσ' : σ' ≠ 0)
    (K : Link) (hK : K.image \ cylinderOver (openRoundDisc (0, 0) r) =
      T.slice (t - ε) \ cylinderOver (openRoundDisc (0, 0) r)) :
    T.IsHandlePiece (t - ε) (t + ε) K (0, 0) r := by
  refine ⟨hwin.radius_pos, fun τ hτ => ?_,
    ⟨fun q => h q.1, hwin.contDiff.comp contDiff_fst, fun q ⟨hq, hd, hqt⟩ => ?_⟩, hwin.disc,
    hwin.hasOneCriticalPointOver hσ hσ'⟩
  · rw [hK]
    ext y
    refine and_congr_left fun hy => hwin.rest τ
      (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) y ?_
    simp [cylinderOver, openRoundDisc] at hy
    nlinarith [sq_nonneg r]
  · exact ((hwin.mem_iff q.2 (abs_le.2 ⟨by linarith [hqt.1], by linarith [hqt.2]⟩) q.1
      (by simpa [cylinderOver, roundDisc] using hd)).1 hq).1

/-- The critical point of a saddle window is no extremum of the time. -/
theorem not_isLocalExtrOn (hwin : T.IsHandleWindow t ε r 1 (-1) w h) {q : SpaceTime}
    (hq : T.IsCriticalPoint q) (hd : q.1 ∈ cylinderOver (roundDisc (0, 0) r))
    (hqt : q.2 ∈ Icc (t - ε) (t + ε)) :
    ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier q := by
  obtain ⟨p, -, -, -, hp⟩ := hwin.hasOneCriticalPointOver one_ne_zero (by norm_num)
  have hε := hwin.eps_pos
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(hwin.subset (left_mem_Icc.2 (by linarith))).1],
      by linarith [(hwin.subset (right_mem_Icc.2 (by linarith))).2]⟩
  rw [hp q hq hd hqt, ← hp _ (hwin.hasMorseForm.isNondegenerateCriticalPoint hwin.contDiff
    (half_pos hwin.radius_pos) hε ht one_ne_zero (by norm_num)).1
    (by simp [cylinderOver, roundDisc, sq_nonneg]) ⟨by linarith, by linarith⟩]
  exact hwin.hasMorseForm.not_isLocalExtrOn hwin.contDiff (half_pos hwin.radius_pos) hε

end IsHandleWindow

end Canon.LinkCobordism
