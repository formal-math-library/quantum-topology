/-
The entropy near a controlled region across surgeries.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Start
import Canon.Lemmas.Riemannian.Global.Oscillation

/-!
# A local bound of the entropy across surgeries

If a parametrised region is controlled on `[t₀ - θ r², t₀]`, then at the time `t₀` the functions
supported within `D r` of its centre have entropy at least `-C` at every scale up to `r²`, with `C`
blind to the horizon, to the global bound of the entropy and to the scale `h` of the surgery: only
the ratio `h / r` has to be small against them. The weight starts from the bump of the region, follows the
heat equation on each stage, is continued over the caps at each surgery, and stays at least `1/4`
at the centre; Hamilton's estimate spreads this to distance `D r`.

* `Riemannian.Surgery.History.IsControlledRegion.of_surgery`: the region before the last surgery.
* `Riemannian.Surgery.History.exists_weight`: the weight at the last stage.
* `Riemannian.Surgery.History.exists_le_entropySq_near`: the local bound of the entropy.

Route: Perelman's II.6.3 with the entropy weighted by a solution of the heat equation in place of
the reduced length.
-/

open scoped Manifold ContDiff Topology
open Bundle Set MeasureTheory Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {P : SurgeryParams} {A B : Stage.{u}} {H : History A}
  {old : OpenPartialHomeomorph B.space.carrier A.space.carrier}
  {φ : Space 3 → B.space.carrier} {r K Rs t₁ t : ℝ}

/-- **The region before a surgery.** If the surgery is after `t₁`, the region lies in the old part,
and its image is controlled up to the surgery, with the same lower bound of the curvature. -/
theorem History.IsControlledRegion.of_surgery (hsurg : IsSurgery P A B old)
    (h : (History.surgery H B old).IsControlledRegion φ r K Rs t₁ t) (hr : 0 < r)
    (ht₁ : t₁ < B.start) (ht : B.start ≤ t) :
    (∀ z ∈ Metric.ball (0 : Space 3) 1,
      φ z ∈ old.source ∧ Global.scal (B.metric B.start) (φ z) ≤ Rs) ∧
      H.IsControlledRegion (old ∘ φ) r K Rs t₁ A.finish ∧
      ∀ s ∈ Icc t₁ A.finish, ∀ z ∈ Metric.ball (0 : Space 3) 1,
        Coord.scal (H.family (old ∘ φ) s) z =
          Coord.scal ((History.surgery H B old).family φ s) z := by
  have hsrc : ∀ z ∈ Metric.ball (0 : Space 3) 1, φ z ∈ old.source ∧ H.IsUnscathed t₁ (old (φ z)) :=
    fun z hz => (h.unscathed z hz).resolve_left ht₁.not_ge
  have hBI : B.start ∈ Icc t₁ t := ⟨ht₁.le, ht⟩
  have hφs := h.contMDiffOn
  have hφs' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (old ∘ φ) (Metric.ball 0 1) :=
    hsurg.contMDiffOn_old.comp hφs fun z hz => (hsrc z hz).1
  have hfam : ∀ z ∈ Metric.ball (0 : Space 3) 1,
      pullback (A.metric A.finish) (old ∘ φ) z = pullback (B.metric B.start) φ z := fun z hz => by
    ext v w
    show (A.metric A.finish).inner (old (φ z)) (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) z v)
      (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) z w) = (B.metric B.start).inner (φ z) _ _
    rw [mfderiv_comp z ((hsurg.contMDiffOn_old.contMDiffAt
      (old.open_source.mem_nhds (hsrc z hz).1)).mdifferentiableAt (by simp))
      ((hφs.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact hsurg.isometry (φ z) (hsrc z hz).1 _ _
  have himB : ∀ z ∈ Metric.ball (0 : Space 3) 1, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z) :=
    fun z hz => injective_mfderiv_of_le_pullback (B.metric B.start) hr fun v => by
      have := (h.elliptic B.start hBI z hz v).1
      rwa [History.family_eq_of_start_le le_rfl] at this
  have himA : ∀ z ∈ Metric.ball (0 : Space 3) 1,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) z) :=
    fun z hz => injective_mfderiv_of_le_pullback (A.metric A.finish) hr fun v => by
      rw [hfam z hz]
      have := (h.elliptic B.start hBI z hz v).1
      rwa [History.family_eq_of_start_le le_rfl] at this
  -- the two families agree on the ball
  have hlast : H.family (old ∘ φ) A.finish = pullback (A.metric A.finish) (old ∘ φ) :=
    History.family_eq_of_start_le A.start_lt_finish.le _
  have hsame : ∀ s ∈ Icc t₁ A.finish, ∀ z ∈ Metric.ball (0 : Space 3) 1,
      H.family (old ∘ φ) s z = (History.surgery H B old).family φ s z ∧
        fderiv ℝ (H.family (old ∘ φ) s) z = fderiv ℝ ((History.surgery H B old).family φ s) z ∧
        Coord.scal (H.family (old ∘ φ) s) z =
          Coord.scal ((History.surgery H B old).family φ s) z := by
    intro s hs z hz
    rcases hs.2.eq_or_lt with rfl | hlt
    · rw [hlast, History.family_eq_of_start_le hsurg.time_eq.le, ← hsurg.time_eq]
      rw [← hsurg.time_eq] at hfam
      refine ⟨hfam z hz, EventuallyEq.fderiv_eq
        (mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hfam), ?_⟩
      rw [scal_pullback_of_contMDiffOn _ Metric.isOpen_ball hφs' himA hz,
        scal_pullback_of_contMDiffOn _ Metric.isOpen_ball hφs himB hz]
      have e := Global.scal_comp_eq hsurg.contMDiffOn_old hsurg.isometry (hsrc z hz).1
      rw [← hsurg.time_eq] at e
      exact e.symm
    · have e : (History.surgery H B old).family φ s = H.family (old ∘ φ) s :=
        if_neg (not_le.2 (hsurg.time_eq ▸ hlt))
      rw [e]
      exact ⟨rfl, rfl, rfl⟩
  have hmem : ∀ s ∈ Icc t₁ A.finish, s ∈ Icc t₁ t := fun s hs =>
    ⟨hs.1, hs.2.trans (hsurg.time_eq ▸ ht)⟩
  refine ⟨fun z hz => ⟨(hsrc z hz).1, ?_⟩,
    ⟨hφs', fun x hx y hy hxy => h.injOn hx hy (old.injOn (hsrc x hx).1 (hsrc y hy).1 hxy),
      fun z hz => (hsrc z hz).2, fun s hs z hz v => ?_, fun s hs z hz => ?_, fun s hs z hz => ?_⟩,
    fun s hs z hz => (hsame s hs z hz).2.2⟩
  · have := h.scal_le B.start hBI z hz
    rwa [History.family_eq_of_start_le le_rfl,
      scal_pullback_of_contMDiffOn _ Metric.isOpen_ball hφs himB hz] at this
  · rw [(hsame s hs z hz).1]
    exact h.elliptic s (hmem s hs) z hz v
  · rw [(hsame s hs z hz).2.1]
    exact h.deriv_le s (hmem s hs) z hz
  · rw [(hsame s hs z hz).2.2]
    exact h.scal_le s (hmem s hs) z hz

/-- A surgery has a coordinate along the horns at every scale in `(0, b]`, if there are canonical
neighbourhoods on both sides. -/
def HasHornCoordinates (P : SurgeryParams) (C Λ ρ R₀ b : ℝ) : Prop :=
  ∀ (A B : Stage.{u}) (old : OpenPartialHomeomorph B.space.carrier A.space.carrier),
    IsSurgery P A B old → A.IsValid P → B.IsValid P →
    HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r →
    HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r →
    ∀ τ ∈ Ioc 0 b, ∃ (N : ℕ) (s : B.space.carrier → ℝ), IsHornCoordinate P A B old C Λ ρ R₀ τ N s

/-- Horn coordinates up to a scale serve up to every smaller one. -/
theorem HasHornCoordinates.mono {C Λ ρ R₀ b b' : ℝ} (h : HasHornCoordinates.{u} P C Λ ρ R₀ b)
    (hb : b' ≤ b) : HasHornCoordinates.{u} P C Λ ρ R₀ b' :=
  fun A B old h1 h2 h3 h4 h5 τ hτ => h A B old h1 h2 h3 h4 h5 τ ⟨hτ.1, hτ.2.trans hb⟩

/-- The foot of the horns may be raised up to where their top is below `h⁻²`. -/
theorem HasHornCoordinates.exists_foot_ge {C Λ ρ R₀ b Rmin : ℝ} (hh : 0 < P.h) (hρ : 1 ≤ ρ)
    (hR₀ : 0 ≤ R₀) (htop : |Λ| * (ρ * max Rmin R₀) * P.h ^ 2 < 1)
    (hdata : HasHornCoordinates.{u} P C Λ ρ R₀ b) :
    ∃ R' ∈ Icc (max Rmin 0) (ρ * max Rmin R₀), HasHornCoordinates.{u} P C Λ ρ R' b := by
  set m := max Rmin R₀
  have hm : 0 ≤ m := hR₀.trans (le_max_right _ _)
  have hfine : ∀ {X : ℝ}, 0 ≤ X → X ≤ ρ * m → ¬(P.h ^ 2)⁻¹ ≤ Λ * X := fun {X} hX hXm h => by
    rw [inv_le_iff_one_le_mul₀ (pow_pos hh 2)] at h
    linarith [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self Λ) hX).trans
      (mul_le_mul_of_nonneg_left hXm (abs_nonneg Λ))) (sq_nonneg P.h)]
  by_cases hpos : 1 < ρ ∧ 0 < R₀
  · have hex : ∃ k : ℕ, Rmin ≤ R₀ * ρ ^ k := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Rmin / R₀) hpos.1
      exact ⟨k, ((div_le_iff₀' hpos.2).1 hk.le)⟩
    classical
    set k := Nat.find hex
    have hkm : R₀ * ρ ^ k ≤ ρ * m := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · rw [hk, pow_zero, mul_one]
        exact (le_max_right Rmin R₀).trans (le_mul_of_one_le_left hm hρ)
      · have h1 := not_le.1 (Nat.find_min hex (Nat.sub_lt hk one_pos))
        rw [show R₀ * ρ ^ k = ρ * (R₀ * ρ ^ (k - 1)) by
          rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]]
        exact mul_le_mul_of_nonneg_left (h1.le.trans (le_max_left _ _)) (by linarith)
    refine ⟨R₀ * ρ ^ k, ⟨max_le (Nat.find_spec hex) (by positivity), hkm⟩,
      fun A B old h1 h2 h3 h4 h5 τ hτ => ?_⟩
    obtain ⟨N, s, hs⟩ := hdata A B old h1 h2 h3 h4 h5 τ hτ
    exact ⟨N - k, _, hs.shift (le_of_not_gt fun hN => hfine (by positivity)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ hN.le) hR₀).trans hkm) hs.top)⟩
  · -- then there are no horns at all
    refine ⟨m, ⟨max_le (le_max_left _ _) hm, le_mul_of_one_le_left hm hρ⟩,
      fun A B old h1 h2 h3 h4 h5 τ hτ => ?_⟩
    obtain ⟨N, s, hs⟩ := hdata A B old h1 h2 h3 h4 h5 τ hτ
    have hflat : R₀ * ρ ^ N = R₀ := by
      rcases not_and_or.1 hpos with h | h
      · rw [show ρ = 1 by linarith [not_lt.1 h], one_pow, mul_one]
      · rw [show R₀ = 0 by linarith [not_lt.1 h], zero_mul]
    exact absurd (hflat ▸ hs.top)
      (hfine hR₀ ((le_max_right Rmin R₀).trans (le_mul_of_one_le_left hm hρ)))

/-- **The weight at the last stage.** For surgeries fine enough there is at every time a weight of
age `t - t₁ + σ` whose bound has lost at most `D` at each surgery since `t₁`, and which is above the
bump less `a / r²` times the time. -/
theorem History.exists_weight : ∃ δ₀ > (0 : ℝ), ∀ {bmp : Space 3 → ℝ},
    ContDiff ℝ ∞ bmp → (∀ z, bmp z ∈ Icc 0 1) →
    tsupport bmp ⊆ Metric.closedBall 0 (1 / 2) → ∀ {K a : ℝ}, 0 ≤ a →
    (∀ {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {r : ℝ}
      {y : Space 3}, IsMetricOn g U → y ∈ U → 0 < r →
      (∀ v, r ^ 2 / 2 * ‖v‖ ^ 2 ≤ g y v v) → ‖fderiv ℝ g y‖ ≤ K * r ^ 2 →
      Coord.gradInner g bmp bmp y ≤ a / r ^ 2 ∧
        |Coord.lap g (fun z => bmp z ^ 2 / 2) y| ≤ a / r ^ 2) → ∀ R₁ : ℝ, ∃ Cw : ℝ,
    ∀ {P : SurgeryParams} {C Λ ρ R₀ Rs b r t₁ μg μ c σ₀ D cN : ℝ},
      Real.exp 4 ≤ P.Θ → 0 < P.h → 0 < P.δ → P.δ ≤ δ₀ → 1 ≤ ρ → ρ ^ 3 ≤ 2 → 0 ≤ R₀ → 0 < r →
      2 * r ^ 2 ≤ b → 0 < c → c ≤ 1 / 4 → -1 ≤ c * μg → σ₀ = c / (8 * (a / r ^ 2) + 1) →
      C + (b / (σ₀ / 2) + 1) / c + 4 ≤ σ₀ / 2 * R₀ / 4 → μ ≤ -Cw → μ ≤ -|C| - 8 →
      (b * R₀ + 2) * Λ ^ 2 * R₀ ^ 2 * P.h ^ 4 ≤ D → 0 ≤ D → |Λ| * |Rs| * P.h ^ 2 < 1 →
      HasHornCoordinates.{u} P C Λ ρ R₀ b →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CanonicalBefore P cN →
        S.start < cN → H.ForallTimes (fun S s => ∀ τ ∈ Ioc 0 b, S.EntropyGe s τ μg) →
        ∀ (φ : Space 3 → S.space.carrier) (t : ℝ), t ∈ Icc S.start S.finish → t₁ ≤ t →
          H.IsControlledRegion φ r K Rs t₁ t →
          (∀ z ∈ Metric.ball (0 : Space 3) 1, -R₁ ≤ r ^ 2 * Coord.scal (H.family φ t₁) z) →
          ∀ τ, 0 < τ → τ + (t - t₁) ≤ 2 * r ^ 2 → ∀ σ ∈ Ico (σ₀ / 2) σ₀,
            ∃ h, Global.IsEntropyWeight (S.metric t) (t - t₁ + σ) c h ∧
              S.WeightedEntropyGe t τ h
                (μ - D * (if S.start ≤ t₁ then 0 else 1 + 326 * (S.start - t₁) * P.Θ)) ∧
              ∀ z ∈ Metric.ball (0 : Space 3) 1,
                bmp z ^ 2 / 2 - a / r ^ 2 * (t - t₁) ≤ h (φ z) := by
  obtain ⟨δ₀, hδ₀, hstep⟩ := exists_weight_of_isSurgery.{u}
  refine ⟨δ₀, hδ₀, fun {bmp} hbs hbI hbsupp {K a} ha hbump R₁ => ?_⟩
  obtain ⟨Cw, hCw⟩ := Stage.exists_weight_start.{u} hbs hbI hbsupp ha hbump R₁
  refine ⟨Cw, fun {P C Λ ρ R₀ Rs b r t₁ μg μ c σ₀ D cN} hΘ hh hδ hδ' hρ hρ3 hR₀ hr hb hc hc1 hcμ hσ₀
    hbig hμw hμC hD hD0 hRs hdata {S H} hH hCN hcN hglob φ t ht ht₁ hreg hlow τ hτ hτb σ hσ => ?_⟩
  have hσ₀0 : 0 < σ₀ := by rw [hσ₀]; positivity
  -- all happens in the stage of `t₁`
  have direct : ∀ {S : Stage.{u}} {H : History S},
      (∀ s ∈ Icc S.start S.finish, ∀ τ ∈ Ioc 0 b, S.EntropyGe s τ μg) →
      ∀ (φ : Space 3 → S.space.carrier) (t : ℝ), t ∈ Icc S.start S.finish → t₁ ≤ t →
        H.IsControlledRegion φ r K Rs t₁ t →
        (∀ z ∈ Metric.ball (0 : Space 3) 1, -R₁ ≤ r ^ 2 * Coord.scal (H.family φ t₁) z) →
        ∀ τ, 0 < τ → τ + (t - t₁) ≤ 2 * r ^ 2 → ∀ σ ∈ Ico (σ₀ / 2) σ₀, S.start ≤ t₁ →
          ∃ h, Global.IsEntropyWeight (S.metric t) (t - t₁ + σ) c h ∧
            S.WeightedEntropyGe t τ h
              (μ - D * (if S.start ≤ t₁ then 0 else 1 + 326 * (S.start - t₁) * P.Θ)) ∧
            ∀ z ∈ Metric.ball (0 : Space 3) 1,
              bmp z ^ 2 / 2 - a / r ^ 2 * (t - t₁) ≤ h (φ z) := by
    intro S H hglob φ t ht ht₁ hreg hlow τ hτ hτb σ hσ hS
    have hfam : ∀ s ∈ Icc t₁ t, H.family φ s = pullback (S.metric s) φ := fun s hs =>
      History.family_eq_of_start_le (hS.trans hs.1) φ
    have h1 : t₁ ∈ Icc t₁ t := left_mem_Icc.2 ht₁
    rw [hfam t₁ h1] at hlow
    obtain ⟨k, hk, hkP, hkb⟩ := hCw S φ r t₁ μg c (τ + (t - t₁)) hr hreg.contMDiffOn hreg.injOn
      (fun z hz v => by rw [← hfam t₁ h1]; exact hreg.elliptic t₁ h1 z hz v)
      (fun z hz => by rw [← hfam t₁ h1]; exact hreg.deriv_le t₁ h1 z hz) hlow hc hc1 hcμ
      (hglob t₁ ⟨hS, ht₁.trans ht.2⟩ _ ⟨by linarith, hτb.trans hb⟩) ⟨by linarith, hτb⟩
    obtain ⟨h, hw, hP, hbot⟩ := Stage.exists_weight_forward hbs hbsupp ha hbump hr hS ht₁ ht.2
      hreg.contMDiffOn hreg.injOn
      (fun s hs z hz v => by rw [← hfam s hs]; exact (hreg.elliptic s hs z hz v).1)
      (fun s hs z hz => by rw [← hfam s hs]; exact hreg.deriv_le s hs z hz) hτ
      (age := σ) (by linarith [hσ.1]) hc le_rfl (hk.of_age_le (by rw [← hσ₀]; exact hσ.2.le))
      (hkP.mono hμw) (fun z hz => by rw [sub_zero]; exact hkb z hz)
    refine ⟨h, hw, ?_, fun z hz => by simpa using hbot z hz⟩
    rw [if_pos hS, mul_zero, sub_zero]
    exact hP
  induction H generalizing t τ σ with
  | start S =>
    exact direct hglob φ t ht ht₁ hreg hlow τ hτ hτb σ hσ
      (hreg.unscathed 0 (Metric.mem_ball_self one_pos))
  | @surgery A H B old ih =>
    rcases le_or_gt B.start t₁ with hB | hB
    · exact direct hglob.2 φ t ht ht₁ hreg hlow τ hτ hτb σ hσ hB
    obtain ⟨hHA, hsurg, hBv⟩ := hH
    have hA := hHA.isValid
    have hAB : A.finish = B.start := hsurg.time_eq.symm
    have hlt := A.start_lt_finish
    have hΘ0 : 0 < P.Θ := (Real.exp_pos 4).trans_le hΘ
    have hnew : HasCanonicalNeighbourhoods (B.metric B.start) P.ε P.C P.r :=
      hCN.2 _ (left_mem_Icc.2 B.start_lt_finish.le) hcN
    have hlast : HasCanonicalNeighbourhoods (A.metric A.finish) P.ε P.C P.r := by
      have hfin : A.finish ∈ Icc A.start A.finish := right_mem_Icc.2 hlt.le
      have hCN' := hCN.1
      cases H with
      | start => exact hCN' _ hfin (by linarith)
      | surgery => exact hCN'.2 _ hfin (by linarith)
    obtain ⟨hold, hregA, hscal⟩ := hreg.of_surgery hsurg hr hB ht.1
    set σ' := (σ + σ₀) / 2 with hσ'
    obtain ⟨k, hk, hkP, hkb⟩ := ih hHA hCN.1 (by linarith) hglob.1 (old ∘ φ) A.finish
      (right_mem_Icc.2 hlt.le) (by linarith) hregA
      (fun z hz => by
        rw [hscal t₁ ⟨le_rfl, by linarith⟩ z hz]
        exact hlow z hz)
      (τ + (t - B.start)) (by linarith [ht.1]) (by linarith) σ'
      ⟨by linarith [hσ.1, hσ.2], by linarith [hσ.2]⟩
    set NA : ℝ := if A.start ≤ t₁ then 0 else 1 + 326 * (A.start - t₁) * P.Θ with hNA
    have hNA0 : 0 ≤ NA := by
      rw [hNA]
      split_ifs with h
      · exact le_rfl
      · linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 326)
          (sub_nonneg.2 (not_le.1 h).le)) hΘ0.le]
    -- the count of the surgeries
    have hcount : NA + 1 ≤ 1 + 326 * (B.start - t₁) * P.Θ := by
      by_cases h : A.start ≤ t₁
      · rw [hNA, if_pos h]
        linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 326) (sub_nonneg.2 hB.le)) hΘ0.le]
      · cases H with
        | start => exact absurd (hregA.unscathed 0 (Metric.mem_ball_self one_pos)) h
        | surgery H' A' old' =>
          obtain ⟨-, hsurg', -⟩ := id hHA
          have := one_le_mul_sub_mul_threshold hA.start_nonneg A.flow hA.pinched hΘ hA.scal_le
            hsurg'.scal_le_half hsurg.exists_scal_eq
          rw [hAB] at this
          rw [hNA, if_neg h]
          linarith
    -- through the surgery
    have hτ' : τ + (t - B.start) ∈ Ioc 0 b := ⟨by linarith [ht.1], by linarith⟩
    obtain ⟨N, s, hs⟩ := hdata A B old hsurg hA hBv hlast hnew _ hτ'
    have hage : σ₀ / 2 ≤ B.start - t₁ + σ := by linarith [hσ.1]
    obtain ⟨k', hk', hk'old, hk'P⟩ := hstep hsurg hh hδ hδ' hρ hρ3 hR₀ hτ'
      (μ := μ - D * NA) (age' := B.start - t₁ + σ) (by linarith [mul_nonneg hD0 hNA0]) hc
      (by linarith) (by linarith) (show B.start - t₁ + σ < A.finish - t₁ + σ' by linarith [hσ.2])
      (by
        refine le_trans ?_ (hbig.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hage hR₀) (by norm_num)))
        gcongr
        linarith [pow_pos hr 2])
      hs hk hkP
    have htop : Rs < R₀ * ρ ^ N := by
      refine lt_of_not_ge fun hle => ?_
      have h1 := hs.top
      rw [inv_le_iff_one_le_mul₀ (pow_pos hh 2)] at h1
      have h2 : 0 ≤ R₀ * ρ ^ N := mul_nonneg hR₀ (pow_nonneg (zero_le_one.trans hρ) N)
      have h3 : Λ * (R₀ * ρ ^ N) ≤ |Λ| * |Rs| :=
        (mul_le_mul_of_nonneg_right (le_abs_self Λ) h2).trans
          (mul_le_mul_of_nonneg_left (hle.trans (le_abs_self Rs)) (abs_nonneg Λ))
      linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg P.h)]
    -- to the time `t`
    have hfam : ∀ u ∈ Icc B.start t, (History.surgery H B old).family φ u =
        pullback (B.metric u) φ := fun u hu => History.family_eq_of_start_le hu.1 φ
    obtain ⟨h, hw, hP, hbot⟩ := Stage.exists_weight_forward hbs hbsupp ha hbump hr
      le_rfl ht.1 ht.2 hreg.contMDiffOn hreg.injOn
      (fun u hu z hz v => by
        rw [← hfam u hu]
        exact (hreg.elliptic u ⟨hB.le.trans hu.1, hu.2⟩ z hz v).1)
      (fun u hu z hz => by
        rw [← hfam u hu]
        exact hreg.deriv_le u ⟨hB.le.trans hu.1, hu.2⟩ z hz) hτ
      (d := a / r ^ 2 * (B.start - t₁)) (by linarith) hc
      (mul_nonneg (by positivity) (by linarith)) hk' hk'P
      (fun z hz => by
        rw [hk'old _ (hold z hz).1 ((hold z hz).2.trans_lt htop), ← hAB]
        exact hkb z hz)
    refine ⟨h, ?_, hP.mono ?_, fun z hz => le_trans (le_of_eq (by ring)) (hbot z hz)⟩
    · rwa [show t - B.start + (B.start - t₁ + σ) = t - t₁ + σ by ring] at hw
    · rw [if_neg hB.not_ge]
      linarith [mul_le_mul_of_nonneg_left hcount hD0]

/-- **The entropy near a controlled region, across surgeries.** For each `K` there is `τ₁` such
that for a region controlled for a time `θ r²`, `θ ≤ τ₁`, functions supported within `D r` of its
centre have entropy at least `-C'` at the scales up to `r²`, `C'` from `K`, `θ`, `D`, the lower
bound of the curvature at the start and the constant of the horns alone, if `h / r` is small. -/
theorem History.exists_le_entropySq_near : ∃ δ₀ > (0 : ℝ), ∀ K : ℝ, 0 ≤ K →
    ∃ τ₁ ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Ioc 0 τ₁, ∀ D R₁ C : ℝ, ∃ C' : ℝ,
      ∀ rmax μg Rs Λ ρ R₀ DΘ : ℝ, 1 ≤ ρ → ρ ^ 3 ≤ 2 → 0 ≤ R₀ →
        ∃ θ₀ > (0 : ℝ), ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}
          {cN : ℝ}, 0 < P.h → 0 < P.δ → P.δ ≤ δ₀ →
          Real.exp 4 ≤ P.Θ → P.Θ ≤ DΘ / P.h ^ 2 →
          HasHornCoordinates.{u} P C Λ ρ R₀ (2 * rmax ^ 2) →
          H.IsBubblingOff P → H.CanonicalBefore P cN → S.start < cN →
          H.ForallTimes (fun S s => ∀ τ ∈ Ioc 0 (2 * rmax ^ 2), S.EntropyGe s τ μg) →
          ∀ t₀ ∈ Icc S.start S.finish, ∀ (φ : Space 3 → S.space.carrier) (r : ℝ),
            r ∈ Ioc 0 rmax → P.h ≤ θ₀ * r →
            H.IsControlledRegion φ r K (Rs / r ^ 2) (t₀ - θ * r ^ 2) t₀ →
            (∀ z ∈ Metric.ball (0 : Space 3) 1,
              -R₁ ≤ r ^ 2 * Coord.scal (H.family φ (t₀ - θ * r ^ 2)) z) →
            ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
            ∀ τ ∈ Ioc 0 (r ^ 2), ∀ ψ : S.space.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ →
              (∀ x, ψ x ≠ 0 → x ∈ Riemannian.ball (S.metric t₀) (φ 0) (D * r)) →
              ∫ x, ψ x ^ 2 ∂(Riemannian.volumeMeasure (S.metric t₀)) = 1 →
              -C' ≤ Global.entropySq (S.metric t₀) τ ψ := by
  obtain ⟨δ₀, hδ₀, hweight⟩ := History.exists_weight.{u}
  obtain ⟨bmp, hbs, hbI, hb0, hbsupp, hbK⟩ := Coord.exists_bump_bounds 3
  refine ⟨δ₀, hδ₀, fun K hK => ?_⟩
  obtain ⟨a, ha, hbump⟩ := hbK K hK
  refine ⟨1 / (4 * a + 1), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩,
    fun θ hθ D R₁ C => ?_⟩
  obtain ⟨Cw, hCw⟩ := hweight hbs hbI hbsupp ha (fun hg hy hr hlo hd => hbump hg hy hr hlo hd) R₁
  have hθ0 := hθ.1
  set μ := min (min (-Cw) (-|C| - 8)) 0 with hμ
  set L := √(Real.log 4) + |D| / (2 * √θ) with hL
  refine ⟨(1 - μ) / Real.exp (-L ^ 2), fun rmax μg Rs Λ ρ R₀' DΘ hρ hρ3 hR₀' => ?_⟩
  -- a weight start that the global bound allows
  set c := 1 / (|μg| + 4) with hc'
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg μg])
  have hcμ : -1 ≤ c * μg := by
    rw [hc', one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [neg_abs_le μg]
  -- everything in units of `r`
  set α := 8 * a + rmax ^ 2 + 1 with hαdef
  have hα : 0 < α := by positivity
  set G := |C| + 4 + (4 * α / c + 1) / c with hGdef
  set M := G * (8 * α / c) with hMdef
  have hM : 0 ≤ M := by positivity
  set N := 2 * (M + R₀' * rmax ^ 2) with hNdef
  have hN : 0 ≤ N := by positivity
  set E₀ := (2 * N + 2) * Λ ^ 2 * N ^ 2 * (1 + 326 * |DΘ|) + |Λ| * N + |Λ| * |Rs|
    with hE₀def
  have hE₀ : 0 ≤ E₀ := by positivity
  clear_value E₀ N M G
  refine ⟨(E₀ + 1)⁻¹, by positivity,
    fun {P S H cN} hh hδ hδ' hΘ hΘD hdata hH hCN hcN hglob t₀ ht₀ φ r hr hhr hreg hlow _ _ τ hτ
      ψ hψ hψs hψ1 => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  have hrm : r ^ 2 ≤ rmax ^ 2 := pow_le_pow_left₀ hr0.le hr.2 2
  -- the ratio of the scales
  set q := P.h / r with hq'
  have hq0 : 0 < q := div_pos hh hr0
  have hqE : q * (E₀ + 1) ≤ 1 := by
    rw [hq', ← le_div_iff₀ (by positivity), one_div, div_le_iff₀ hr0]
    exact hhr
  have hq1 : q ≤ 1 := le_trans (le_mul_of_one_le_right hq0.le (by linarith)) hqE
  have hsmall : ∀ {X : ℝ}, 0 ≤ X → X ≤ E₀ → X * q ^ 2 < 1 := fun {X} hX hXE =>
    lt_of_le_of_lt (mul_le_mul hXE (pow_le_of_le_one hq0.le hq1 two_ne_zero) (sq_nonneg q) hE₀)
      (by linarith)
  have hh2 : ∀ X : ℝ, X / r ^ 2 * P.h ^ 2 = X * q ^ 2 := fun X => by
    rw [hq', div_pow]
    ring
  set σ₀ := c / (8 * (a / r ^ 2) + 1) with hσ₀
  have hσle : c * r ^ 2 / α ≤ σ₀ := by
    rw [hσ₀, show c / (8 * (a / r ^ 2) + 1) = c * r ^ 2 / (8 * a + r ^ 2) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hσ₀0 : 0 < σ₀ := by positivity
  -- the foot of the horns at the scale `r`
  have hrb : 2 * r ^ 2 ≤ 2 * rmax ^ 2 := by linarith
  have hfoot : ρ * max (M / r ^ 2) R₀' ≤ N / r ^ 2 := by
    rw [le_div_iff₀ hr2, mul_assoc, max_mul_of_nonneg _ _ hr2.le, div_mul_cancel₀ _ hr2.ne']
    have h1 : R₀' * r ^ 2 ≤ R₀' * rmax ^ 2 := mul_le_mul_of_nonneg_left hrm hR₀'
    have h2 : 0 ≤ R₀' * rmax ^ 2 := mul_nonneg hR₀' (sq_nonneg rmax)
    have h3 : 0 ≤ R₀' * r ^ 2 := mul_nonneg hR₀' hr2.le
    have hN2 : max M (R₀' * r ^ 2) ≤ M + R₀' * rmax ^ 2 :=
      max_le (by linarith only [h2]) (by linarith only [h1, hM])
    exact (mul_le_mul ((le_self_pow₀ hρ (by norm_num : (3 : ℕ) ≠ 0)).trans hρ3) hN2
      (hM.trans (le_max_left _ _)) zero_le_two).trans_eq hNdef.symm
  have hE₂ : 0 ≤ (2 * N + 2) * Λ ^ 2 * N ^ 2 * (1 + 326 * |DΘ|) := by positivity
  have hE₁ : (2 * N + 2) * Λ ^ 2 * N ^ 2 * (1 + 326 * |DΘ|) ≤ E₀ := by
    linarith only [hE₀def, mul_nonneg (abs_nonneg Λ) hN, mul_nonneg (abs_nonneg Λ) (abs_nonneg Rs)]
  have hΛN : |Λ| * N ≤ E₀ := by
    linarith only [hE₀def, hE₂, mul_nonneg (abs_nonneg Λ) (abs_nonneg Rs)]
  have hΛRs : |Λ| * |Rs| ≤ E₀ := by linarith only [hE₀def, hE₂, mul_nonneg (abs_nonneg Λ) hN]
  have htop : |Λ| * (ρ * max (M / r ^ 2) R₀') * P.h ^ 2 < 1 := by
    have h1 : |Λ| * (ρ * max (M / r ^ 2) R₀') ≤ |Λ| * N / r ^ 2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hfoot (abs_nonneg Λ)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (sq_nonneg P.h)) ?_
    rw [hh2]
    exact hsmall (mul_nonneg (abs_nonneg Λ) hN) hΛN
  obtain ⟨R₀, ⟨hR₀ge, hR₀le⟩, hdata'⟩ :=
    HasHornCoordinates.exists_foot_ge (Rmin := M / r ^ 2) hh hρ hR₀' htop (hdata.mono hrb)
  have hR₀ : 0 ≤ R₀ := (le_max_right _ _).trans hR₀ge
  have hR₀N : R₀ ≤ N / r ^ 2 := hR₀le.trans hfoot
  have hbig : C + (2 * r ^ 2 / (σ₀ / 2) + 1) / c + 4 ≤ σ₀ / 2 * R₀ / 4 := by
    have hG : C + (2 * r ^ 2 / (σ₀ / 2) + 1) / c + 4 ≤ G := by
      have h : 2 * r ^ 2 / (σ₀ / 2) ≤ 4 * α / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        linarith [(div_le_iff₀ hα).1 hσle]
      have := div_le_div_of_nonneg_right (add_le_add h (le_refl (1 : ℝ))) hc.le
      linarith [le_abs_self C, hGdef]
    refine hG.trans ?_
    rw [hMdef] at hR₀ge
    have hG0 : 0 ≤ G := by rw [hGdef]; positivity
    calc G = c * r ^ 2 / α / 8 * (G * (8 * α / c) / r ^ 2) := by field_simp
      _ ≤ σ₀ / 8 * R₀ := by
        exact mul_le_mul (div_le_div_of_nonneg_right hσle (by norm_num))
          ((le_max_left _ _).trans hR₀ge) (by positivity) (by positivity)
      _ = _ := by ring
  set E := |(2 * r ^ 2 * R₀ + 2) * Λ ^ 2 * R₀ ^ 2| * P.h ^ 4 with hE'
  have hE : 0 ≤ E := by positivity
  have htime : t₀ - (t₀ - θ * r ^ 2) = θ * r ^ 2 := by ring
  have hθ1 : θ ≤ 1 := hθ.2.trans ((div_le_one (by positivity)).2 (by linarith))
  have hθr : θ * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg r) hθ1
  obtain ⟨h, hw, hP, hbot⟩ := hCw (t₁ := t₀ - θ * r ^ 2) (μ := μ) (μg := μg) (D := E) hΘ hh hδ hδ'
    hρ hρ3 hR₀ hr0 le_rfl hc hc1 hcμ hσ₀ hbig ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hh.le 4)) hE (Rs := Rs / r ^ 2)
    (by
      rw [abs_div, abs_of_pos hr2, ← mul_div_assoc, hh2]
      exact hsmall (mul_nonneg (abs_nonneg Λ) (abs_nonneg Rs)) hΛRs)
    hdata' hH hCN hcN (hglob.imp fun _ _ h τ hτ => h τ ⟨hτ.1, hτ.2.trans hrb⟩) φ
    t₀ ht₀ (by linarith [mul_nonneg hθ0.le (sq_nonneg r)]) hreg hlow τ hτ.1
    (by rw [htime]; linarith [hτ.2]) (σ₀ / 2) ⟨le_rfl, half_lt_self hσ₀0⟩
  rw [htime] at hw hbot
  -- the loss at all surgeries
  have hlossT : E * (if S.start ≤ t₀ - θ * r ^ 2 then 0
      else 1 + 326 * (S.start - (t₀ - θ * r ^ 2)) * P.Θ) ≤ 1 := by
    split_ifs with hS
    · rw [mul_zero]; exact zero_le_one
    have hΘ0 : 0 ≤ P.Θ := (Real.exp_pos 4).le.trans hΘ
    have hΘr : P.Θ * r ^ 2 * q ^ 2 ≤ |DΘ| := by
      rw [hq', div_pow, mul_assoc, mul_div_cancel₀ _ hr2.ne']
      exact ((le_div_iff₀ (pow_pos hh 2)).1 hΘD).trans (le_abs_self _)
    have hcount : q ^ 2 * (1 + 326 * (S.start - (t₀ - θ * r ^ 2)) * P.Θ) ≤ 1 + 326 * |DΘ| := by
      have h1 : S.start - (t₀ - θ * r ^ 2) ≤ r ^ 2 := by linarith [ht₀.1]
      linarith [pow_le_one₀ (n := 2) hq0.le hq1, mul_le_mul_of_nonneg_right h1
        (mul_nonneg hΘ0 (sq_nonneg q))]
    have hE2 : E ≤ (2 * N + 2) * Λ ^ 2 * N ^ 2 * (q ^ 2 * q ^ 2) := by
      have hRr : R₀ * r ^ 2 ≤ N := (le_div_iff₀ hr2).1 hR₀N
      rw [hE', abs_of_nonneg (by positivity)]
      calc (2 * r ^ 2 * R₀ + 2) * Λ ^ 2 * R₀ ^ 2 * P.h ^ 4
          = (2 * (R₀ * r ^ 2) + 2) * Λ ^ 2 * (R₀ * r ^ 2) ^ 2 * (q ^ 2 * q ^ 2) := by
            rw [hq', div_pow]
            field_simp
        _ ≤ _ := by gcongr
    calc E * (1 + 326 * (S.start - (t₀ - θ * r ^ 2)) * P.Θ)
        ≤ (2 * N + 2) * Λ ^ 2 * N ^ 2 * (q ^ 2 * q ^ 2) *
          (1 + 326 * (S.start - (t₀ - θ * r ^ 2)) * P.Θ) := by
          refine mul_le_mul_of_nonneg_right hE2 (add_nonneg zero_le_one ?_)
          exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (not_le.1 hS).le)) hΘ0
      _ = (2 * N + 2) * Λ ^ 2 * N ^ 2 * q ^ 2 *
          (q ^ 2 * (1 + 326 * (S.start - (t₀ - θ * r ^ 2)) * P.Θ)) := by ring
      _ ≤ (2 * N + 2) * Λ ^ 2 * N ^ 2 * q ^ 2 * (1 + 326 * |DΘ|) :=
          mul_le_mul_of_nonneg_left hcount (by positivity)
      _ ≤ 1 := by linarith [hsmall (by positivity) hE₁]
  -- the weight near the centre
  have h0 : ∀ x, 0 < h x := fun x => hc.trans_le (hw.le_apply x)
  have hage : θ * r ^ 2 ≤ θ * r ^ 2 + σ₀ / 2 := by linarith
  obtain ⟨hroot, hrootg⟩ := (hw.of_age_le hage).gradInner_sqrt_neg_log_le hc (by positivity)
  have hcentre : 1 / 4 ≤ h (φ 0) := by
    refine le_trans ?_ (hbot 0 (Metric.mem_ball_self one_pos))
    rw [hb0, show a / r ^ 2 * (θ * r ^ 2) = a * θ by field_simp]
    have := (le_div_iff₀ (show 0 < 4 * a + 1 by positivity)).1 hθ.2
    linarith [hθ.1]
  have hm : ∀ x, ψ x ≠ 0 → Real.exp (-L ^ 2) ≤ h x := fun x hx => by
    have hd := hψs x hx
    have hosc := Global.abs_sub_le_mul_of_gradInner_le (S.metric t₀)
      (hroot.of_le (WithTop.coe_le_coe.2 le_top)) (L := 1 / (2 * √(θ * r ^ 2))) (D := |D| * r)
      (by positivity) (by positivity) hrootg (x := φ 0) (y := x)
      (le_of_lt (hd.trans_le (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_abs_self D) hr0.le))))
    have hq : √(-Real.log (h (φ 0))) ≤ √(Real.log 4) := by
      refine Real.sqrt_le_sqrt ?_
      have := Real.log_le_log (by norm_num) hcentre
      rw [one_div, Real.log_inv] at this
      linarith
    have he : 1 / (2 * √(θ * r ^ 2)) * (|D| * r) = |D| / (2 * √θ) := by
      rw [Real.sqrt_mul hθ0.le, Real.sqrt_sq hr0.le]
      field_simp
    rw [he] at hosc
    have hx' : √(-Real.log (h x)) ≤ L := by linarith [(abs_le.1 hosc).1]
    refine le_trans (Real.exp_le_exp.2 (neg_le.1 ?_)) (Real.exp_log (h0 x)).le
    exact (Real.sqrt_le_left (by positivity)).1 hx'
  have hμ0 : μ ≤ 0 := min_le_right _ _
  have key := Global.WeightedEntropyGe.div_le_entropySq (g := S.metric t₀) (μ := μ - 1)
    (Global.WeightedEntropyGe.mono hP (by linarith)) hτ.1.le (by linarith) hw.contMDiff h0
    (fun x => (hw.apply_le x).trans (by norm_num)) (Real.exp_pos _) hψ hm hψ1
  refine le_trans (le_of_eq ?_) key
  ring

end Riemannian.Surgery
