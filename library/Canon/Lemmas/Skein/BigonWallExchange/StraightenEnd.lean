/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.FixedLevelImplant
import Canon.Lemmas.Skein.BigonWallExchange.StripChart
import Canon.Lemmas.Skein.BigonRules.Transversal

/-!
# Straightening an arc of a germ of the strip near one of its ends

Let an arc of a germ of a tangle of the thickened strip be, from one of its ends up to some
distance, a curve with vertical transversals whose level (the first coordinate of the strip) is
strictly monotone, and which near the end is already a straight leg: a segment orthogonal to the
walls with one transversal.  Then the arc is moved, by a family of germs which changes nothing
else, to the curve obtained by blending, at each level, its second coordinate and the heights of
its transversal with those of the leg, as soon as the segments swept out at fixed level meet no
other core.  Where the blend is `1`, the new arc is the straight leg.

## Main results

* `Skein.Bigon.exists_straighten_end`: the straightening of an arc near an end, with the
  coincidence of the family with the given germ off the inner window, the formula of the new arc
  on the window, and the preservation of straightness near the walls.

The proof is one implant at fixed level (`Skein.KRel.exists_implant_family_fixedLevel`) in the
wall chart of the open strip which is the identity over the levels of the window
(`Skein.Bigon.exists_isWallChart_stripMid`).
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m : ℕ} {c c' : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### One implant at fixed level along a window of an arc -/

/-- A smooth function with a nowhere vanishing derivative on a segment is injective on it. -/
theorem injOn_of_deriv_ne_zero {L : ℝ → ℝ} (hL : Continuous L) {x₁ x₂ : ℝ}
    (hLd : ∀ x ∈ Icc x₁ x₂, deriv L x ≠ 0) : InjOn L (Icc x₁ x₂) := by
  intro p hp q hq hpq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero h hL.continuousOn hpq
    exact hLd r ⟨hp.1.trans hr.1.le, hr.2.le.trans hq.2⟩ hr0
  · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero h hL.continuousOn hpq.symm
    exact hLd r ⟨hq.1.trans hr.1.le, hr.2.le.trans hp.2⟩ hr0

/-- **Straightening along a window.**  Let the arc `j` of a germ of the strip be, along the
window `s₀ + x`, `x₁ ≤ x ≤ x₂`, and for `|s| ≤ σ`, the band of levels `L`, second coordinates
`Y` and heights `Hh` of vertical transversals, the level having a nowhere vanishing derivative
on the window; let `β` be a blend with values in `[0, 1]` which vanishes off the inner window
`(z₁, z₂)` wherever the band is not already the straight leg `(y₁, h₁)`; and let the segments
swept out at fixed level from the band to the leg meet the cores only at the arc.  Then a
family of germs from the given one, which coincide with it off the inner window, ends at a germ
of which the arc `j` is, on the window, the blend of the band and the leg. -/
theorem exists_straighten_window (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (j : Fin m)
    {s₀ x₁ x₂ z₁ z₂ σ : ℝ} (hz : x₁ < z₁ ∧ z₁ < z₂ ∧ z₂ < x₂) (hlt : x₂ - x₁ < 1) (hσ : 0 < σ)
    (hwin : Icc (s₀ + x₁) (s₀ + x₂) ⊆ Ioo (0 : ℝ) 1)
    {L Y β : ℝ → ℝ} {Hh : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hY : ContDiff ℝ ∞ Y)
    (hH : ContDiff ℝ ∞ Hh) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hform : ∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ σ →
      a j (s₀ + x, s) = stripPt (L x) (Y x) (Hh (x, s)))
    (hL01 : ∀ x ∈ Icc x₁ x₂, L x ∈ Ioo (0 : ℝ) 1)
    (hLd : ∀ x ∈ Icc x₁ x₂, deriv L x ≠ 0)
    (hHd : ∀ x ∈ Icc x₁ x₂, 0 < deriv (fun s => Hh (x, s)) 0)
    {y₁ : ℝ} {h₁ : ℝ → ℝ} (hh₁ : ContDiff ℝ ∞ h₁) (hh₁d : 0 < deriv h₁ 0)
    (hoff : ∀ x, x ∉ Ioo z₁ z₂ → β x = 0 ∨ y₁ = Y x ∧ ∀ t, h₁ t = Hh (x, t))
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ x ∈ Icc x₁ x₂, ∀ v ∈ Icc (0 : ℝ) 1,
      core c a k s = stripPt (L x) (Y x + v * (y₁ - Y x)) (Hh (x, 0) + v * (h₁ 0 - Hh (x, 0))) →
      k = Sum.inr j ∧ s = s₀ + x) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A ∧ C 0 = c ∧ A 0 = a ∧
      (∀ u, EqOffArc (C u) c (A u) a (Sum.inr j) (s₀ + z₁) (s₀ + z₂)) ∧
      ∀ x ∈ Icc x₁ x₂, ∀ s, |s| ≤ σ / 3 → A 1 j (s₀ + x, s) =
        stripPt (L x) (Y x + β x * (y₁ - Y x)) (Hh (x, s) + β x * (h₁ s - Hh (x, s))) := by
  obtain ⟨hz₁, hz₁₂, hz₂⟩ := hz
  -- the levels of the window stay away from the walls
  have hne : (Icc x₁ x₂).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨p, hp, hpmin⟩ := isCompact_Icc.exists_isMinOn hne hL.continuous.continuousOn
  obtain ⟨q, hq, hqmax⟩ := isCompact_Icc.exists_isMaxOn hne hL.continuous.continuousOn
  set ε : ℝ := min (min (L p) (1 - L q)) (1 / 4) with hεdef
  have hε : 0 < ε :=
    lt_min (lt_min (hL01 p hp).1 (by linarith [(hL01 q hq).2])) (by norm_num)
  have hε2 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hLε : ∀ x ∈ Icc x₁ x₂, L x ∈ Icc ε (1 - ε) := by
    intro x hx
    have h1 : ε ≤ L p := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ε ≤ 1 - L q := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : L p ≤ L x := isMinOn_iff.1 hpmin x hx
    have h4 : L x ≤ L q := isMaxOn_iff.1 hqmax x hx
    exact ⟨h1.trans h3, by linarith⟩
  obtain ⟨W, e', hψ, -, -⟩ := exists_isWallChart_stripMid hε hε2
  have hψmk : ∀ x ∈ Icc x₁ x₂, ∀ y h : ℝ,
      stripChart (stripMid ε) !₂[L x, y, h] = stripPt (L x) y h := fun x hx y h =>
    stripChart_stripMid_mk hε (hLε x hx) y h
  -- the set swept out at fixed level from the band to the leg
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := {w | ∃ x ∈ Icc x₁ x₂, ∃ v ∈ Icc (0 : ℝ) 1,
    w = !₂[L x, Y x + v * (y₁ - Y x), Hh (x, 0) + v * (h₁ 0 - Hh (x, 0))]} with hQ
  have hsub : Icc z₁ z₂ ⊆ Icc x₁ x₂ := Icc_subset_Icc hz₁.le hz₂.le
  obtain ⟨C, A, hfam, hC₀, hA₀, hoffArc, hwinC, -⟩ :=
    exists_implant_family_fixedLevel hψ hg (k₀ := Sum.inr j) (s₀ := s₀) (ℓ := 1) (x₁ := x₁)
      (x₂ := x₂) (y₁ := z₁) (y₂ := z₂) (τ := σ) one_pos (by linarith) hσ ⟨hz₁, hz₁₂, hz₂⟩
      (by
        simp only [one_mul]
        exact hwin.trans (by
          show Ioo (0 : ℝ) 1 ⊆ interior (Icc (0 : ℝ) 1)
          rw [interior_Icc]))
      hL hY (Y₁ := fun _ => y₁) contDiff_const hH (H₁ := fun w => h₁ w.2)
      (hh₁.comp contDiff_snd) hβ
      (fun x hx t ht => by
        simp only [one_mul, Sum.elim_inr]
        rw [hform x hx t ht, hψmk x hx])
      (Q := Q)
      (fun k s hs hmem => by
        obtain ⟨w, ⟨x, hx, v, hv, rfl⟩, hw⟩ := hmem
        rw [hψmk x hx] at hw
        obtain ⟨rfl, rfl⟩ := hfree k s hs x hx v hv hw.symm
        exact ⟨x, hx, rfl, Or.inl (by rw [one_mul])⟩)
      hoff hβ01 (fun x hx => ⟨hHd x (hsub hx), hh₁d⟩) (fun x hx => hLd x (hsub hx))
      (injOn_of_deriv_ne_zero hL.continuous hLd)
      (fun u hu x hx => ⟨x, hx, u * β x,
        ⟨mul_nonneg hu.1 (hβ01 x).1, mul_le_one₀ hu.2 (hβ01 x).1 (hβ01 x).2⟩, rfl⟩)
  refine ⟨C, A, hfam, hC₀, hA₀, fun u => ?_, fun x hx s hs => ?_⟩
  · have := hoffArc u
    simpa only [one_mul] using this
  · have := hwinC 1 x hx s hs
    simp only [one_mul, Sum.elim_inr] at this
    rw [this, hψmk x hx]

/-! ### Straightness near the walls of a germ changed on a window of one arc -/

/-- Two germs of the strip which coincide off the window `[lo, hi]` of the arc `j` have the same
arcs at the parameters outside the open window: by continuity, also at its two ends. -/
theorem apply_eq_of_eqOff_window (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    (j : Fin m) {lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (heq : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ¬(k = Sum.inr j ∧ s ∈ Icc lo hi) →
      ∀ t, Sum.elim c' a' k (s, t) = Sum.elim c a k (s, t))
    (j' : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ∉ Ioo lo hi) (s : ℝ) :
    a' j' (t, s) = a j' (t, s) := by
  have hcont : ∀ {b : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
      {d : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) d b →
      ContinuousOn (fun t : ℝ => b j' (t, s)) (Icc (0 : ℝ) 1) :=
    fun hb => (hb.contMDiffOn j').continuousOn.comp
      (Continuous.prodMk continuous_id continuous_const).continuousOn
      fun t ht => ⟨ht, mem_univ _⟩
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Icc lo hi → a' j' (t, s) = a j' (t, s) :=
    fun t ht hnot => heq (Sum.inr j') t ht (fun h => hnot h.2) s
  by_cases hmem : t ∈ Icc lo hi
  · have hcases : t = lo ∨ t = hi := by
      by_contra hcon
      push Not at hcon
      exact ht' ⟨lt_of_le_of_ne hmem.1 (Ne.symm hcon.1), lt_of_le_of_ne hmem.2 hcon.2⟩
    rcases hcases with rfl | rfl
    · -- the left end of the window: a limit of parameters before the window
      have hEq : EqOn (fun t : ℝ => a' j' (t, s)) (fun t : ℝ => a j' (t, s)) (Ico 0 t) :=
        fun x hx => hoff x ⟨hx.1, hx.2.le.trans ht.2⟩ fun h => absurd h.1 (not_le.2 hx.2)
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
      exact hEq.of_subset_closure ((hcont hg').mono hsub) ((hcont hg).mono hsub)
        Ico_subset_Icc_self (by rw [closure_Ico hlo.ne]) ⟨hlo.le, le_rfl⟩
    · -- the right end of the window: a limit of parameters after the window
      have hEq : EqOn (fun t : ℝ => a' j' (t, s)) (fun t : ℝ => a j' (t, s)) (Ioc t 1) :=
        fun x hx => hoff x ⟨ht.1.trans hx.1.le, hx.2⟩ fun h => absurd h.2 (not_le.2 hx.1)
      have hsub : Icc t (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
      exact hEq.of_subset_closure ((hcont hg').mono hsub) ((hcont hg).mono hsub)
        Ioc_subset_Icc_self (by rw [closure_Ioc hhi.ne]) ⟨le_rfl, hhi.le⟩
  · exact hoff t ht hmem

/-- **Straightness near the walls is kept.**  Let two germs of the strip coincide off a window
of the arc `j` which lies between the parameters `1/8` and `7/8`, and let the cores of the two
arcs `j` have the same levels on the window.  If the first germ is straight near the walls, so
is the second. -/
theorem IsStraightEnded.of_eqOff_window (h : IsStraightEnded c a)
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hg' : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a') (j : Fin m) {lo hi : ℝ}
    (hlo : 1 / 8 ≤ lo) (hhi : hi ≤ 7 / 8)
    (heq : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ¬(k = Sum.inr j ∧ s ∈ Icc lo hi) →
      ∀ t, Sum.elim c' a' k (s, t) = Sum.elim c a k (s, t))
    (hlev : ∀ s ∈ Icc lo hi, ((a' j (s, 0)).1.1 : ℝ) = ((a j (s, 0)).1.1 : ℝ)) :
    IsStraightEnded c' a' := by
  have hout : ∀ (j' : Fin m) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ∉ Ioo lo hi → ∀ s,
      a' j' (t, s) = a j' (t, s) := fun j' t ht ht' s =>
    apply_eq_of_eqOff_window hg hg' j (by linarith) (by linarith) heq j' ht ht' s
  have h0 : (0 : ℝ) ∉ Ioo lo hi := fun h0 => by linarith [h0.1]
  have h1 : (1 : ℝ) ∉ Ioo lo hi := fun h1 => by linarith [h1.2]
  refine ⟨fun i s => ?_, fun j' => ⟨fun t ht => ?_, fun t ht s => ?_, fun t ht s => ?_⟩⟩
  · have := heq (Sum.inl i) s (mem_univ s) (fun hk => by simp at hk) 0
    simp only [Sum.elim_inl] at this
    rw [this]
    exact h.1 i s
  · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hjt : j' = j ∧ t ∈ Icc lo hi
    · obtain ⟨rfl, htw⟩ := hjt
      rw [hlev t htw]
      exact (h.2 j').1 t ht
    · have := heq (Sum.inr j') t htI (fun hk => hjt ⟨Sum.inr.inj hk.1, hk.2⟩) 0
      simp only [Sum.elim_inr] at this
      rw [this]
      exact (h.2 j').1 t ht
  · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have ht' : t ∉ Ioo lo hi := fun h' => by linarith [h'.1, ht.2]
    rw [hout j' htI ht' s, hout j' (left_mem_Icc.2 zero_le_one) h0 0,
      hout j' (left_mem_Icc.2 zero_le_one) h0 s]
    exact (h.2 j').2.1 t ht s
  · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht' : t ∉ Ioo lo hi := fun h' => by linarith [h'.2, ht.1]
    rw [hout j' htI ht' s, hout j' (right_mem_Icc.2 zero_le_one) h1 0,
      hout j' (right_mem_Icc.2 zero_le_one) h1 s]
    exact (h.2 j').2.2 t ht s

/-! ### The straightening of an end -/

/-- The cut-off used to switch the blend off before the window: `0` up to the distance `1/16`
from the end and `1` from the distance `1/8` on. -/
private def endCut (τ : ℝ) : ℝ :=
  Real.smoothTransition ((τ - 1 / 16) * 16)

private theorem contDiff_endCut : ContDiff ℝ ∞ endCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

private theorem endCut_mem (τ : ℝ) : endCut τ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem endCut_of_le {τ : ℝ} (h : τ ≤ 1 / 16) : endCut τ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem endCut_of_ge {τ : ℝ} (h : 1 / 8 ≤ τ) : endCut τ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- **Straightening an end.**  Let the arc `j` of a germ of the strip be, from its end `e` up
to the distance `T` and for `|s| ≤ σ`, the curve of levels `L` and second coordinates `Y` with
vertical transversals of heights `Hh`, the level having a nowhere vanishing derivative, and let
it be, up to the distance `1/8`, the straight leg with the second coordinate `y₁` and the
heights `h₁`.  Let `β` be a blend with values in `[0, 1]` which vanishes at the distances
`[T', T]`, where `T' ≤ 7/8`, and let the segments swept out at fixed level from the curve to the
leg meet the cores only at the arc.  Then there is a family of germs from the given one, which
coincide with it off the part of the arc `j` at the distances `[1/8, T']` from the end, whose
last germ has, up to the distance `T`, the arc blended with the leg; it is straight near the
walls if the given germ is. -/
theorem exists_straighten_end (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (j : Fin m) (e : Bool)
    {T' T σ : ℝ} (hT' : 1 / 8 < T') (hT : T' < T) (hT1 : T < 1) (hT78 : T' ≤ 7 / 8)
    (hσ : 0 < σ)
    {L Y β : ℝ → ℝ} {Hh : ℝ × ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hY : ContDiff ℝ ∞ Y)
    (hH : ContDiff ℝ ∞ Hh) (hβ : ContDiff ℝ ∞ β) (hβ01 : ∀ τ, β τ ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ τ ∈ Icc T' T, β τ = 0)
    (hform : ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ σ →
      a j (endAt e τ, s) = stripPt (L τ) (Y τ) (Hh (τ, s)))
    (hL01 : ∀ τ ∈ Icc (1 / 16 : ℝ) T, L τ ∈ Ioo (0 : ℝ) 1)
    (hLd : ∀ τ ∈ Icc (1 / 16 : ℝ) T, deriv L τ ≠ 0)
    (hHd : ∀ τ ∈ Icc (1 / 16 : ℝ) T, 0 < deriv (fun s => Hh (τ, s)) 0)
    {y₁ : ℝ} {h₁ : ℝ → ℝ} (hh₁ : ContDiff ℝ ∞ h₁) (hh₁d : 0 < deriv h₁ 0)
    (hstr : ∀ τ ∈ Icc (1 / 16 : ℝ) (1 / 8), Y τ = y₁ ∧ ∀ s, Hh (τ, s) = h₁ s)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ τ ∈ Icc (1 / 16 : ℝ) T,
      ∀ v ∈ Icc (0 : ℝ) 1,
      core c a k s = stripPt (L τ) (Y τ + v * (y₁ - Y τ)) (Hh (τ, 0) + v * (h₁ 0 - Hh (τ, 0))) →
      k = Sum.inr j ∧ s = endAt e τ) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ),
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A ∧ C 0 = c ∧ A 0 = a ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        ¬(k = Sum.inr j ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) T', s = endAt e τ) →
        ∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim c a k (s, t)) ∧
      (IsStraightEnded c a → IsStraightEnded (C 1) (A 1)) ∧
      ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s, |s| ≤ σ / 3 →
        A 1 j (endAt e τ, s) =
          stripPt (L τ) (Y τ + β τ * (y₁ - Y τ)) (Hh (τ, s) + β τ * (h₁ s - Hh (τ, s))) := by
  -- the blend, switched off before the window and after the distance `T`
  have hTT' : 0 < T - T' := sub_pos.2 hT
  set β' : ℝ → ℝ := fun τ => endCut τ * Real.smoothTransition ((T - τ) / (T - T')) * β τ
  have hβ' : ∀ τ, β' τ = endCut τ * Real.smoothTransition ((T - τ) / (T - T')) * β τ :=
    fun τ => rfl
  have hβ'sm : ContDiff ℝ ∞ β' :=
    (contDiff_endCut.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))).mul hβ
  have hcut01 : ∀ τ, endCut τ * Real.smoothTransition ((T - τ) / (T - T')) ∈ Icc (0 : ℝ) 1 :=
    fun τ => ⟨mul_nonneg (endCut_mem τ).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (endCut_mem τ).2 (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hβ'01 : ∀ τ, β' τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨mul_nonneg (hcut01 τ).1 (hβ01 τ).1, mul_le_one₀ (hcut01 τ).2 (hβ01 τ).1 (hβ01 τ).2⟩
  have hβ'off : ∀ τ, τ ∉ Ioo (1 / 8 : ℝ) T' → β' τ = 0 ∨ y₁ = Y τ ∧ ∀ t, h₁ t = Hh (τ, t) := by
    intro τ hτ
    rcases le_or_gt T' τ with h1 | h1
    · rcases le_or_gt τ T with h4 | h4
      · exact Or.inl (by rw [hβ' τ, hβ0 τ ⟨h1, h4⟩, mul_zero])
      · refine Or.inl ?_
        rw [hβ' τ, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hTT'.le), mul_zero, zero_mul]
    have h2 : τ ≤ 1 / 8 := by
      by_contra hcon
      exact hτ ⟨not_le.1 hcon, h1⟩
    rcases le_or_gt τ (1 / 16) with h3 | h3
    · exact Or.inl (by rw [hβ' τ, endCut_of_le h3, zero_mul, zero_mul])
    · exact Or.inr ⟨((hstr τ ⟨h3.le, h2⟩).1).symm, fun t => ((hstr τ ⟨h3.le, h2⟩).2 t).symm⟩
  -- the blend of the statement gives the same arc on the window
  have hblend : ∀ τ ∈ Icc (1 / 16 : ℝ) T, ∀ s,
      stripPt (L τ) (Y τ + β' τ * (y₁ - Y τ)) (Hh (τ, s) + β' τ * (h₁ s - Hh (τ, s))) =
        stripPt (L τ) (Y τ + β τ * (y₁ - Y τ)) (Hh (τ, s) + β τ * (h₁ s - Hh (τ, s))) := by
    intro τ hτ s
    rcases le_or_gt (1 / 8) τ with h1 | h1
    · rcases le_or_gt τ T' with h4 | h4
      · rw [hβ' τ, endCut_of_ge h1, Real.smoothTransition.one_of_one_le
          ((one_le_div hTT').2 (by linarith)), one_mul, one_mul]
      · rw [hβ' τ, hβ0 τ ⟨h4.le, hτ.2⟩, mul_zero]
    · obtain ⟨e1, e2⟩ := hstr τ ⟨hτ.1, h1.le⟩
      simp only [e1, e2 s, sub_self, mul_zero]
  cases e
  · -- the end `t = 0`: the window is `[1/16, T]`
    obtain ⟨C, A, hfam, hC₀, hA₀, hoffArc, hwin⟩ :=
      exists_straighten_window hg j (s₀ := 0) (x₁ := 1 / 16) (x₂ := T) (z₁ := 1 / 8) (z₂ := T')
        (σ := σ) ⟨by norm_num, hT', hT⟩ (by linarith) hσ
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) hL hY hH hβ'sm hβ'01
        (fun x hx s hs => by
          have := hform x hx s hs
          simpa only [endAt, cond_false, zero_add] using this)
        hL01 hLd hHd hh₁ hh₁d hβ'off
        (fun k s hs x hx v hv hcore => by
          obtain ⟨hk, hs'⟩ := hfree k s hs x hx v hv hcore
          exact ⟨hk, by simpa only [endAt, cond_false, zero_add] using hs'⟩)
    have hoff : ∀ u, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        ¬(k = Sum.inr j ∧ s ∈ Icc (1 / 8 : ℝ) T') →
        ∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim c a k (s, t) := by
      intro u k s hs hneg
      refine hoffArc u k s hs ?_
      rintro ⟨s', hs', hk, hss⟩
      have hss' : s = s' := by
        rcases hss with h | ⟨h, -⟩
        · exact h
        · rw [hk] at h
          simp at h
      exact hneg ⟨hk, by simpa only [hss', zero_add] using hs'⟩
    refine ⟨C, A, hfam, hC₀, hA₀, fun u _ k s hs hneg => ?_, fun hstraight => ?_,
      fun τ hτ s hs => ?_⟩
    · refine hoff u k s hs fun h => hneg ⟨h.1, s, h.2, ?_⟩
      simp only [endAt, cond_false]
    · refine hstraight.of_eqOff_window hg (hfam.isTangleGerm (right_mem_Icc.2 zero_le_one)) j
        le_rfl hT78 (hoff 1) fun s hs => ?_
      have hs' : s ∈ Icc (1 / 16 : ℝ) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have e1 := hwin s hs' 0 (by rw [abs_zero]; linarith)
      have e2 := hform s hs' 0 (by rw [abs_zero]; exact hσ.le)
      simp only [endAt, cond_false, zero_add] at e1 e2
      rw [e1, e2]
      rfl
    · have := hwin τ hτ s hs
      simp only [zero_add] at this
      simp only [endAt, cond_false]
      rw [this, hblend τ hτ s]
  · -- the end `t = 1`: the window is `[1 - T, 1 - 1/16]`, run through backwards
    obtain ⟨C, A, hfam, hC₀, hA₀, hoffArc, hwin⟩ :=
      exists_straighten_window hg j (s₀ := 1) (x₁ := -T) (x₂ := -(1 / 16)) (z₁ := -T')
        (z₂ := -(1 / 8)) (σ := σ) ⟨by linarith, by linarith, by norm_num⟩ (by linarith) hσ
        (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (L := fun x => L (-x)) (Y := fun x => Y (-x)) (β := fun x => β' (-x))
        (Hh := fun w => Hh (-w.1, w.2)) (hL.comp contDiff_neg) (hY.comp contDiff_neg)
        (hH.comp (contDiff_fst.neg.prodMk contDiff_snd)) (hβ'sm.comp contDiff_neg)
        (fun x => hβ'01 (-x))
        (fun x hx s hs => by
          have := hform (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s hs
          simpa only [endAt, cond_true, sub_neg_eq_add] using this)
        (fun x hx => hL01 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (fun x hx => by
          rw [deriv_comp_neg]
          exact neg_ne_zero.2 (hLd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩))
        (fun x hx => hHd (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩) hh₁ hh₁d
        (fun x hx => hβ'off (-x) fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩)
        (fun k s hs x hx v hv hcore => by
          obtain ⟨hk, hs'⟩ :=
            hfree k s hs (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ v hv hcore
          exact ⟨hk, by simpa only [endAt, cond_true, sub_neg_eq_add] using hs'⟩)
    have hoff : ∀ u, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
        ¬(k = Sum.inr j ∧ s ∈ Icc (1 - T') (7 / 8 : ℝ)) →
        ∀ t, Sum.elim (C u) (A u) k (s, t) = Sum.elim c a k (s, t) := by
      intro u k s hs hneg
      refine hoffArc u k s hs ?_
      rintro ⟨s', hs', hk, hss⟩
      have hss' : s = s' := by
        rcases hss with h | ⟨h, -⟩
        · exact h
        · rw [hk] at h
          simp at h
      exact hneg ⟨hk, by rw [hss']; exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩⟩
    refine ⟨C, A, hfam, hC₀, hA₀, fun u _ k s hs hneg => ?_, fun hstraight => ?_,
      fun τ hτ s hs => ?_⟩
    · refine hoff u k s hs fun h => hneg ⟨h.1, 1 - s, ⟨by linarith [h.2.2], by linarith [h.2.1]⟩,
        ?_⟩
      simp only [endAt, cond_true, sub_sub_cancel]
    · refine hstraight.of_eqOff_window hg (hfam.isTangleGerm (right_mem_Icc.2 zero_le_one)) j
        (by linarith) le_rfl (hoff 1) fun s hs => ?_
      have hs' : 1 - s ∈ Icc (1 / 16 : ℝ) T := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hx : s - 1 ∈ Icc (-T) (-(1 / 16) : ℝ) := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      have e1 := hwin (s - 1) hx 0 (by rw [abs_zero]; linarith)
      have e2 := hform (1 - s) hs' 0 (by rw [abs_zero]; exact hσ.le)
      simp only [endAt, cond_true, sub_sub_cancel, add_sub_cancel, neg_sub] at e1 e2
      rw [e1, e2]
      rfl
    · have := hwin (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ s hs
      simp only [neg_neg, ← sub_eq_add_neg] at this
      simp only [endAt, cond_true]
      rw [this, hblend τ hτ s]

end Skein.Bigon
