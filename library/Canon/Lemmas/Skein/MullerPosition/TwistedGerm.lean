/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.TurnWindows
import Canon.Lemmas.Skein.MullerPosition.TwistedWindow
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Lemmas.Skein.Wall.TwistImplant

/-!
# Every germ is framed by turns in windows

A germ with generic shadows and vertical ends has the framing of a germ which is a vertical
ribbon off finitely many windows and makes one turn in the chart in each of them.

## Main results

* `Skein.KRel.exists_implant_twist`: one turn implanted into a vertical window.
* `Skein.KRel.IsTurnWindows.framingHomotopic_turnBands`: comparison with turning bands.
* `Skein.KRel.IsTangleGerm.exists_twistedGerm`: the germ.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Manifold

noncomputable section

namespace Skein.KRel

/-- The turning band is immersed along its axis. -/
theorem injective_fderiv_twistForm {ν : ℝ} (hν : ν ≠ 0) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (x : ℝ) : Injective (fderiv ℝ (twistForm ν h) (x, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_twistForm ν hh] at hv
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hv
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hv
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hv
  simp [hν] at h0 h1 h2
  refine Prod.ext h0 (?_ : v.2 = 0)
  rcases h1 with h1 | h1
  · exact h1
  · have hc : cos (rampTurn x) ≠ 0 := fun hc => by
      simpa [h1, hc] using sin_sq_add_cos_sq (rampTurn x)
    simpa [h0, hc] using h2

/-- Outside the inner window the turning band is vertical. -/
theorem twistForm_of_notMem (ν : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : x ∉ Ioo (-2 : ℝ) 2) (t : ℝ) :
    twistForm ν h (x, t) = !₂[x, 0, h x + t] := by
  rcases not_and_or.1 hx with h1 | h1
  · simp [twistForm, rampTurn_of_le (not_lt.1 h1)]
  · simp [twistForm, rampTurn_of_ge (not_lt.1 h1)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {X : Set S} {o : Manifold.Orientation (𝓡∂ 2) S}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}

/-- **One turn implanted.**  A vertical window is replaced by one turn in the chart. -/
theorem exists_implant_twist {W : Set S} {k₀ : Fin n ⊕ Fin m} {s₀ ℓ₀ : ℝ}
    {e₀ : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ₀ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e₀ ψ₀)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hℓ : 0 < ℓ₀) (hℓ8 : 8 * ℓ₀ < 1)
    (hwin : Icc (s₀ + ℓ₀ * -3) (s₀ + ℓ₀ * 3) ⊆ interior (coreDom (n := n) (m := m) k₀))
    {ν : ℝ} (hν : ν ≠ 0) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hform : IsWindowForm c a k₀ s₀ ℓ₀ ψ₀ fun p => !₂[p.1, 0, h p.1 + p.2])
    (halone : IsAloneOver c a e₀ k₀ s₀ ℓ₀) :
    ∃ c' a', IsTangleGerm (𝓡∂ 2) X c' a' ∧
      EqOffArc c' c a' a k₀ (s₀ - 2 * ℓ₀) (s₀ + 2 * ℓ₀) ∧
      IsWindowForm c' a' k₀ s₀ ℓ₀ ψ₀ (twistForm ν h) := by
  obtain ⟨τ, hτ, hf⟩ := hform
  have hM₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, 0, h p.1 + p.2] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_vec3 contDiff_fst contDiff_const ((hh.comp contDiff_fst).add contDiff_snd)
  obtain ⟨C, A, hfam, hoff, hC, -⟩ := exists_implant_germ_family hψ hg (x₁ := -3) (x₂ := 3)
    (y₁ := -2) (y₂ := 2) hℓ (by linarith) hτ ⟨by norm_num, by norm_num, by norm_num⟩ hwin hM₀ hf
    (Q := {q | q 0 ∈ Icc (-3 : ℝ) 3 ∧ |q 1| ≤ 2}) (fun k t ht hm => halone.of_core_mem hψ ht hm)
    (M := fun _ => twistForm ν h) ((contDiff_twistForm ν hh).comp contDiff_snd)
    (fun _ x t hx => twistForm_of_notMem ν h hx t)
    (fun _ _ x _ => injective_fderiv_twistForm hν hh x)
    (fun _ _ x _ y _ hxy => by
      simpa [twistForm] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hxy)
    (fun _ _ x hx => ⟨by simpa [twistForm] using hx, by simp [twistForm]⟩)
  refine ⟨C 1, A 1, hfam.isTangleGerm (right_mem_Icc.2 zero_le_one), ?_, τ / 3, by positivity,
    hC 1⟩
  rw [show s₀ - 2 * ℓ₀ = s₀ + ℓ₀ * -2 by ring, show s₀ + 2 * ℓ₀ = s₀ + ℓ₀ * 2 by ring]
  exact hoff 1

variable {δ : ℝ} {Φs : Fin n ⊕ Fin m → ℝ × ℝ → S} {N : Fin n ⊕ Fin m → ℤ}
  {σ ℓ : TurnIndex N → ℝ}
  {e : TurnIndex N → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : TurnIndex N → EuclideanSpace ℝ (Fin 3) → S × ℝ} {ν : TurnIndex N → ℝ}
  {h : TurnIndex N → ℝ → ℝ}

/-- The windows of turns lie in the middle. -/
theorem mem_midDom_of_mem_window {s₀ ℓ₀ : ℝ} (hδ : δ < 1 / 4) (hℓ : 0 < ℓ₀)
    (hlo : 1 / 4 ≤ s₀ - 4 * ℓ₀) (hhi : s₀ + 4 * ℓ₀ ≤ 3 / 4) (k : Fin n ⊕ Fin m) {x : ℝ}
    (hx : x ∈ Icc (-4 : ℝ) 4) : s₀ + ℓ₀ * x ∈ midDom (n := n) (m := m) δ k := by
  cases k with
  | inl i => exact mem_univ _
  | inr j =>
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hℓ.le,
      mul_le_mul_of_nonneg_left hx.2 hℓ.le]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differentials along a closed core repeat at its integer translates. -/
theorem bandVec_add_int {g : ℝ × ℝ → S × ℝ}
    (hg : MDifferentiable 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g)
    (hper : ∀ s u, g (s + 1, u) = g (s, u)) (z : ℤ) (s : ℝ) (v : ℝ × ℝ) :
    bandVec g (s + z) v = bandVec g s v := by
  have hp : Periodic (fun s => bandVec g s v) 1 := fun s => mfderiv_add_one_of_periodic hg hper s v
  simpa using (hp.int_mul z) s

/-- **The turns in windows are turning bands.**  A germ which is a vertical ribbon over the
given cores off the inner windows and one turn of the sense found in each window has the framing
of the turning bands with their turns in the windows. -/
theorem IsTurnWindows.framingHomotopic_turnBands
    (hW : IsTurnWindows o c a (fun i : TurnIndex N => i.1) σ ℓ e ψ)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hB : IsTangleGerm (𝓡∂ 2) X (fun i => turnBands c a δ Φs (windowTurns N σ ℓ) (Sum.inl i))
      fun j => turnBands c a δ Φs (windowTurns N σ ℓ) (Sum.inr j))
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    (hmarg : ∀ i, 1 / 4 ≤ σ i - 4 * ℓ i ∧ σ i + 4 * ℓ i ≤ 3 / 4)
    (hcore : ∀ i, ∀ x ∈ Icc (-4 : ℝ) 4, core c a i.1 (σ i + ℓ i * x) = ψ i !₂[x, 0, h i x])
    (hsense : ∀ i, ∀ φ : Fin n ⊕ Fin m → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (φ k)) →
      ∀ (f : ℝ × ℝ → S × ℝ), ∀ x ∈ Icc (-3 : ℝ) 3,
      sin (φ i.1 (σ i + ℓ i * x)) = (N i.1).sign * sin (rampTurn x) →
      cos (φ i.1 (σ i + ℓ i * x)) = cos (rampTurn x) →
      (∀ᶠ p in 𝓝 ((σ i + ℓ i * x, 0) : ℝ × ℝ),
        f p = ψ i (twistForm (ν i) (h i) ((p.1 - σ i) / ℓ i, p.2))) →
      ∀ α β : ℝ, bandVec (turnBands c a δ Φs φ i.1) (σ i + ℓ i * x) (0, 1) =
        α • bandVec f (σ i + ℓ i * x) (1, 0) + β • bandVec f (σ i + ℓ i * x) (0, 1) → 0 < β)
    (hT : IsTangleGerm (𝓡∂ 2) X c' a')
    (hoff : ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
      (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
      ∀ u, Sum.elim c' a' k (t, u) = ((core c a k t).1, (core c a k t).2 + u))
    (hform : ∀ i : TurnIndex N, IsWindowForm c' a' i.1 (σ i) (ℓ i) (ψ i) (twistForm (ν i) (h i))) :
    FramingHomotopic (𝓡∂ 2) X c' (fun i => turnBands c a δ Φs (windowTurns N σ ℓ) (Sum.inl i))
      a' fun j => turnBands c a δ Φs (windowTurns N σ ℓ) (Sum.inr j) := by
  set φ := windowTurns N σ ℓ with hφdef
  set B := turnBands c a δ Φs φ with hBdef
  have hℓ : ∀ i, 0 < ℓ i := fun i => (hW.window i).len_pos
  have hφ : IsTurn δ φ N := isTurn_windowTurns hℓ hδ' fun i =>
    ⟨by linarith [(hmarg i).1, hℓ i], by linarith [(hmarg i).2, hℓ i]⟩
  have hBs : ∀ k, Sum.elim (fun i => B (Sum.inl i)) (fun j => B (Sum.inr j)) k = B k := fun k => by
    cases k <;> rfl
  -- off the inner windows both are vertical ribbons
  have hvert : ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
      (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
      ∀ u, Sum.elim c' a' k (t, u) = B k (t, u) := fun k t ht hn u => by
    obtain ⟨h1, h2⟩ := windowTurns_off_windows (N := N) (σ := σ) hℓ (k := k) (s := t)
      fun l s' hs' hsame => hn ⟨k, l⟩ ⟨s', hs', hsame⟩
    rw [hoff k t ht hn u, show B k (t, u) = _ from turnBand_eq_vertical (hΦ k).core h1 h2 u]
    rfl
  -- in the windows both have the same cores
  have hwcore : ∀ i : TurnIndex N, ∀ x ∈ Icc (-3 : ℝ) 3,
      core c' a' i.1 (σ i + ℓ i * x) = core c a i.1 (σ i + ℓ i * x) := fun i x hx => by
    obtain ⟨τ, hτ, hf⟩ := hform i
    rw [core_eq_sumElim, hf x hx 0 (by simpa using hτ.le),
      hcore i x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    simp [twistForm]
  have hBcore : ∀ k t, B k (t, 0) = core c a k t := fun k t =>
    turnBand_core (hΦ k).core t
  -- in a window they are not opposite
  have key : ∀ i : TurnIndex N, ∀ x ∈ Ioo (-3 : ℝ) 3, ∀ α β : ℝ,
      bandVec (B i.1) (σ i + ℓ i * x) (0, 1) =
        α • bandVec (Sum.elim c' a' i.1) (σ i + ℓ i * x) (1, 0) +
          β • bandVec (Sum.elim c' a' i.1) (σ i + ℓ i * x) (0, 1) → 0 < β := by
    intro i x hx
    have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨hs, hc⟩ := windowTurns_mem_window (N := N) (σ := σ) hℓ
      (fun i => by linarith [(hW.window i).len_lt]) i hx4 fun l hl s' hs' =>
        hW.not_sameParam_inner hg (i := i) (j := ⟨i.1, l⟩)
          (fun he => hl (by
            obtain ⟨k, l₀⟩ := i
            simpa using (Sigma.mk.inj_iff.1 he).2.symm)) hx4 hs'
    refine hsense i φ hφ.contDiff _ x (Ioo_subset_Icc_self hx) hs hc ?_
    obtain ⟨τ, hτ, hf⟩ := hform i
    have hcont : Continuous fun p : ℝ × ℝ => (p.1 - σ i) / ℓ i := by fun_prop
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (show (-3 : ℝ) < (σ i + ℓ i * x - σ i) / ℓ i by
            simpa [(hℓ i).ne'] using hx.1)
          (show (σ i + ℓ i * x - σ i) / ℓ i < 3 by simpa [(hℓ i).ne'] using hx.2)),
      continuous_snd.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (neg_lt_zero.2 hτ) hτ)] with p hp hp'
    have e := hf _ hp p.2 (abs_le.2 hp')
    rwa [mul_div_cancel₀ _ (hℓ i).ne', add_sub_cancel] at e
  refine framingHomotopic_of_not_opposite hT hB ?_ (fun l s α β hαβ => ?_)
    fun j s hs α β hαβ => ?_
  · intro k t ht
    rw [core_eq_sumElim (fun i => B (Sum.inl i)), hBs, hBcore]
    by_cases hin : ∃ i : TurnIndex N, ∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i),
        SameParam k i.1 t s'
    · obtain ⟨i, s', hs', hsame⟩ := hin
      obtain ⟨y, hy, rfl⟩ := (hW.window i).exists_coord hs'
      rw [hsame.core_eq hT, hsame.core_eq hg,
        hwcore i y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
    · push Not at hin
      rw [core_eq_sumElim, hoff k t ht (fun i ⟨s', h1, h2⟩ => hin i s' h1 h2)]
      simp
  · -- closed cores
    have hd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c' l) :=
      (hT.closed.1 l).mdifferentiable (by simp)
    rcases exists_mem_window_or_eventually_off (k := fun i : TurnIndex N => i.1) (s := σ) hℓ
      (Sum.inl l) s with ⟨i, x, hx, hk, hsame⟩ | hev
    · obtain ⟨z, hz⟩ : ∃ z : ℤ, σ i + ℓ i * x = s + z := by
        rcases hsame with rfl | ⟨-, z, hz⟩
        · exact ⟨0, by simp⟩
        · exact ⟨z, hz⟩
      have hBd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (B (Sum.inl l)) :=
        (hB.closed.1 l).mdifferentiable (by simp)
      refine key i x hx α β ?_
      rw [← hk, hz, bandVec_add_int hBd (hB.closed.2.1 l)]
      show bandVec (B (Sum.inl l)) s (0, 1) = α • bandVec (c' l) (s + z) (1, 0) +
        β • bandVec (c' l) (s + z) (0, 1)
      rw [bandVec_add_int hd (hT.closed.2.1 l), bandVec_add_int hd (hT.closed.2.1 l)]
      exact hαβ
    · have he : B (Sum.inl l) =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] c' l := by
        filter_upwards [(continuous_fst.tendsto ((s, 0) : ℝ × ℝ)).eventually hev] with p hp
        exact (hvert (Sum.inl l) p.1 (mem_univ _) hp p.2).symm
      rw [he.mfderiv_eq] at hαβ
      rw [eq_one_of_apply_eq_of_injective (V := EuclideanSpace ℝ (Fin 2) × ℝ)
        (L := mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (c' l) (s, 0))
        (hT.closed.2.2.1 l s) hαβ]
      exact one_pos
  · -- arcs
    rcases exists_mem_window_or_eventually_off (k := fun i : TurnIndex N => i.1) (s := σ) hℓ
      (Sum.inr j) s with ⟨i, x, hx, hk, hsame⟩ | hev
    · rcases hsame with rfl | ⟨hl, -⟩
      · refine key i x hx α β ?_
        have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hn : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((σ i + ℓ i * x, 0) : ℝ × ℝ) := by
          have h1 := mem_midDom_of_mem_window (δ := (0 : ℝ)) (by norm_num) (hℓ i) (hmarg i).1
            (hmarg i).2 (Sum.inr j : Fin n ⊕ Fin m) hx4
          exact prod_mem_nhds (Icc_mem_nhds h1.1 (by simpa using h1.2)) Filter.univ_mem
        simp only [mfderivWithin_of_mem_nhds hn] at hαβ
        rw [← hk]
        exact hαβ
      · exact absurd hl (by simp)
    · have he : B (Sum.inr j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] ((s, 0) : ℝ × ℝ)] a' j := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((continuous_fst.tendsto ((s, 0) : ℝ × ℝ)).eventually hev)] with p hp hp'
        exact (hvert (Sum.inr j) p.1 hp.1 hp' p.2).symm
      rw [he.mfderivWithin_eq (he.self_of_nhdsWithin ⟨hs, mem_univ _⟩)] at hαβ
      rw [eq_one_of_apply_eq_of_injective (V := EuclideanSpace ℝ (Fin 2) × ℝ)
        (L := modelDerivWithin ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a' j) (Icc (0 : ℝ) 1 ×ˢ univ) (s, 0))
        (hT.injective_mfderivWithin j s hs) hαβ]
      exact one_pos

/-- **Every germ is framed by turns in windows.** -/
theorem IsTangleGerm.exists_twistedGerm [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (hgen : IsGenericShadows c a) {w : ℝ} (hw : 0 < w)
    (hw4 : w ≤ 1 / 4)
    (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
      a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s)) :
    ∃ (N : Fin n ⊕ Fin m → ℤ) (σ ℓ : TurnIndex N → ℝ)
      (e : TurnIndex N → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : TurnIndex N → EuclideanSpace ℝ (Fin 3) → S × ℝ) (ν : TurnIndex N → ℝ)
      (h : TurnIndex N → ℝ → ℝ) (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ),
      IsTurnWindows o c a (fun i : TurnIndex N => i.1) σ ℓ e ψ ∧
      (∀ i, 1 / 4 ≤ σ i - 4 * ℓ i ∧ σ i + 4 * ℓ i ≤ 3 / 4) ∧
      (∀ i, |ν i| = 1 ∧ ContDiff ℝ ∞ (h i)) ∧
      IsTangleGerm (𝓡∂ 2) X c' a' ∧ FramingHomotopic (𝓡∂ 2) X c c' a a' ∧
      (∀ i : TurnIndex N,
        IsWindowForm c' a' i.1 (σ i) (ℓ i) (ψ i) (twistForm (ν i) (h i)) ∧
        IsAloneOver c' a' (e i) i.1 (σ i) (ℓ i)) ∧
      ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
        (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
        ∀ u, Sum.elim c' a' k (t, u) = ((core c a k t).1, (core c a k t).2 + u) := by
  set δ : ℝ := w / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ16 : δ ≤ 1 / 16 := by linarith
  choose Φs hΦ hper using fun k => hg.exists_normalField o hδ (by linarith) k
    fun s hs => hgen.immersed k s (innerDom_subset k hs)
  have hper' : ∀ i s u, Φs (Sum.inl i) (s + 1, u) = Φs (Sum.inl i) (s, u) := fun i =>
    hper (Sum.inl i) rfl
  obtain ⟨φ, N, hφ, hfr⟩ := hg.exists_turn_framingHomotopic hgen.immersed hδ (by linarith) hvert
    hΦ hper'
  obtain ⟨σ, ℓ, e, ψ, hW, hmarg⟩ := hgen.exists_isTurnWindows o hg N
  have hℓ : ∀ i, 0 < ℓ i := fun i => (hW.window i).len_pos
  have hφ₁ : IsTurn δ (windowTurns N σ ℓ) N := isTurn_windowTurns hℓ (by linarith) fun i =>
    ⟨by linarith [(hmarg i).1, hℓ i], by linarith [(hmarg i).2, hℓ i]⟩
  have hsign : ∀ i : TurnIndex N, |((N i.1).sign : ℝ)| = 1 := fun i => by
    have h0 : N i.1 ≠ 0 := fun h0 => by
      have h2 := i.2.isLt
      simp [h0] at h2
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · simp [Int.sign_eq_neg_one_of_neg h1]
    · simp [Int.sign_eq_one_of_pos h1]
  choose ν hν hsense using fun i => (hW.window i).exists_sense hg hδ hΦ
    (fun x hx => mem_midDom_of_mem_window (by linarith) (hℓ i) (hmarg i).1 (hmarg i).2 _ hx)
    (hsign i)
  choose h hh hcore using fun i =>
    (hW.window i).exists_height hg (hmarg i).1 (hmarg i).2
  -- the vertical ribbons over the cores
  set V := turnBands c a δ Φs fun _ _ => (0 : ℝ) with hV
  have hV0 : IsTurn (n := n) (m := m) δ (fun _ _ => (0 : ℝ)) (fun _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ _ => by simp, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  have hVg := isTangleGerm_turnBands hg hδ hgen.immersed hΦ hper' hV0
  have hVv : ∀ k t u, Sum.elim (fun i => V (Sum.inl i)) (fun j => V (Sum.inr j)) k (t, u) =
      ((core c a k t).1, (core c a k t).2 + u) := fun k t u => by
    have h0 : turnBands c a δ Φs (fun _ _ => (0 : ℝ)) k (t, u) =
        (coreShadow c a k t, (core c a k t).2 + u) :=
      turnBand_eq_vertical (γ := coreShadow c a k) (η := fun s => (core c a k s).2)
        (φ := fun _ => (0 : ℝ)) (s := t) (hΦ k).core sin_zero cos_zero u
    cases k <;> simpa [hV, coreShadow] using h0
  obtain ⟨c₁, a₁, hg₁, -, hoff, hform, hal⟩ := hW.exists_modify hg hVg
    (M₀ := fun i p => !₂[p.1, 0, h i p.1 + p.2]) (M₁ := fun i => twistForm (ν i) (h i))
    (fun i => ⟨1, one_pos, fun x hx u _ => by
      rw [hVv, hcore i x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      simp [(hW.window i).wallChart.apply_eq]⟩)
    (fun i k t ht hm => (hW.window i).alone k t ht (by
      rwa [coreShadow, core_eq_sumElim, hVv, add_zero] at hm))
    (P := fun _ _ => True) trivial
    (fun i c₁ a₁ hg₁ _ hf hal => by
      have h8 := (hW.window i).len_lt
      obtain ⟨c₂, a₂, h1, h2, h3⟩ := exists_implant_twist (hW.window i).wallChart hg₁ (hℓ i) h8
        (fun t ht => by
          have hx : (t - σ i) / ℓ i ∈ Icc (-4 : ℝ) 4 := by
            rw [mem_Icc, le_div_iff₀ (hℓ i), div_le_iff₀ (hℓ i)]
            constructor <;> linarith [ht.1, ht.2, hℓ i]
          simpa [mul_div_cancel₀ _ (hℓ i).ne'] using ((hW.window i).mem_interior hx).2)
        (abs_pos.1 (by rw [hν i]; exact one_pos)) (hh i) hf hal
      exact ⟨c₂, a₂, h1, h2, h3, trivial⟩)
  have hoff' : ∀ k, ∀ t ∈ coreDom (n := n) (m := m) k,
      (∀ i : TurnIndex N, ¬∃ s' ∈ Icc (σ i - 2 * ℓ i) (σ i + 2 * ℓ i), SameParam k i.1 t s') →
      ∀ u, Sum.elim c₁ a₁ k (t, u) = ((core c a k t).1, (core c a k t).2 + u) :=
    fun k t ht hn u => (hoff k t ht hn u).trans (hVv k t u)
  have hB := isTangleGerm_turnBands hg hδ hgen.immersed hΦ hper' hφ₁
  have hcmp := hW.framingHomotopic_turnBands hg hδ (by linarith) hB hΦ hmarg hcore
    (fun i => hsense i (h i) (hh i)) hg₁ hoff' hform
  refine ⟨N, σ, ℓ, e, ψ, ν, h, c₁, a₁, hW, hmarg, fun i => ⟨hν i, hh i⟩, hg₁, ?_,
    fun i => ⟨hform i, hal i⟩, hoff'⟩
  exact (hfr.trans
    (Skein.KRel.framingHomotopic_turnBands hg hδ hgen.immersed hΦ hper' hφ hφ₁)).trans hcmp.symm

end Skein.KRel
