/-
Linearised equations along trajectories near a trajectory off the boundary.
-/
import Canon.Lemmas.MonopoleFloer.Push.FarTerms
import Canon.Lemmas.MonopoleFloer.Push.HillRate
import Canon.Lemmas.MonopoleFloer.Push.LiftFamilies
import Canon.Lemmas.MonopoleFloer.Push.NearbyRadii
import Canon.Lemmas.MonopoleFloer.Push.TermConvergence
import Canon.Lemmas.MonopoleFloer.Push.TermLimits
import Canon.Lemmas.MonopoleFloer.Push.TrajectoryEnds

/-!
# Nearby equations off the boundary

Trajectories near smaller and smaller hills may converge to one off the boundary of the blow-up.
Their linearised equations converge on bounded intervals only: far out the radii may come near the
hills, which change the equation in the direction normal to the boundary.  There the rate in this
direction keeps its sign on average.  So the equations are bounded below with the same conditions as
that of the limit.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.AreNearRadii`: the radii of nearby trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsLiftIn.neg_rate_mem_closure`,
  `FurtherProofs.MonopoleKnot.SliceDatum.Push.IsFirstLift.neg_rate_mem`: the rates of lifts.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.exists_norm_le_of_radius_pos`: the common bound.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer
open SemilinearFlow (IsRadiusOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

section Radii

variable {k : ℝ → ℝ} {C K : ℝ} {δ : ℕ → ℝ} {Λ ρ : ℝ → ℝ} {r : ℕ → ℝ → ℝ}

/-- The radii `r n` solve the equations of hills of the radii `δ n`, which tend to zero, with rates
near `Λ`, and they are near `ρ`. -/
structure AreNearRadii (k : ℝ → ℝ) (δ : ℕ → ℝ) (Λ ρ : ℝ → ℝ) (r : ℕ → ℝ → ℝ) : Prop where
  pos (n : ℕ) : 0 < δ n
  tendsto : Tendsto δ atTop (𝓝 0)
  eventually (ε : ℝ) : 0 < ε → ∀ᶠ n in atTop, ∃ Λ' : ℝ → ℝ, Continuous Λ' ∧
    IsRadiusOn k (δ n) Λ' univ (r n) ∧ ∀ t, |Λ' t - Λ t| ≤ ε ∧ |r n t - ρ t| ≤ ε

/-- Outside of a hill nothing changes. -/
theorem hillRate_eq_zero (hk : IsHillProfile k C K) {s : ℝ} (hs : 1 ≤ s) : hillRate k s = 0 := by
  rw [hillRate, hk.eq_zero s hs, hk.deriv_eq_zero hs, mul_zero, add_zero]

namespace AreNearRadii

variable (h : AreNearRadii k δ Λ ρ r)
include h

/-- Radii which are bounded below lie outside of small hills. -/
theorem eventually_one_le {S : Set ℝ} {a : ℝ} (ha : 0 < a) (hS : ∀ t ∈ S, a ≤ ρ t) :
    ∀ᶠ n in atTop, ∀ t ∈ S, 1 ≤ r n t ^ 2 / δ n ^ 2 := by
  filter_upwards [h.eventually _ (half_pos ha), h.tendsto.eventually_le_const (half_pos ha)] with
    n ⟨Λ', _, _, h1⟩ h2 t ht
  rw [one_le_div (pow_pos (h.pos n) 2)]
  refine pow_le_pow_left₀ (h.pos n).le ?_ 2
  linarith [hS t ht, (abs_le.1 (h1 t).2).1]

/-- Radii outside of the hills on a bounded interval. -/
theorem eventually_one_le_of_pos (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) (T : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, 1 ≤ r n t ^ 2 / δ n ^ 2 := by
  obtain ⟨a, ha, h1⟩ := isCompact_Icc.exists_forall_le' (f := ρ) hρ.continuousOn
    (fun t (_ : t ∈ Icc (-T) T) => hρ0 t)
  exact h.eventually_one_le ha h1

/-- **Late times**: the radii stay outside of the hills, or they come over them to the inner
slope. -/
theorem exists_late (hk : IsHillProfile k C K) (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) {l ρ₁ : ℝ}
    (hΛ₁ : Tendsto Λ atTop (𝓝 l)) (hρ₁ : Tendsto ρ atTop (𝓝 ρ₁)) (hl : ρ₁ = 0 → l ∈ Ioo 0 C) :
    ∃ ε > 0, ∃ M R, ∀ T ≥ R, ∀ᶠ n in atTop, ∃ A : ℝ → ℝ, ContDiff ℝ 1 A ∧ (∀ t, |A t| ≤ M) ∧
      ((∀ t, T ≤ t → hillRate k (r n t ^ 2 / δ n ^ 2) = 0) ∨
        ρ₁ = 0 ∧ ε ≤ l ∧ ∀ t, T ≤ t →
          ε ≤ l + hillRate k (r n t ^ 2 / δ n ^ 2) + deriv A t) := by
  rcases eq_or_ne ρ₁ 0 with h0 | h0
  · obtain ⟨η, hη, ε, hε, M, h1⟩ := exists_forall_le_hillRate_late hk (hl h0)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hΛ₁ _ (half_pos hη))
    refine ⟨min ε l, lt_min hε (hl h0).1, M, R, fun T hT => ?_⟩
    filter_upwards [h.eventually _ (half_pos hη), h.eventually_one_le_of_pos hρ hρ0 |T|] with
      n ⟨Λ', hΛ', hr, h2⟩ h3
    obtain ⟨A, hA, hAM, h4⟩ := h1 (δ n) (h.pos n) hΛ' hr T (h3 T ⟨neg_abs_le T, le_abs_self T⟩)
      fun t ht => by
        have h5 := (hR t (hT.trans ht)).le
        rw [Real.dist_eq] at h5
        linarith [abs_sub_le (Λ' t) (Λ t) l, (h2 t).1]
    exact ⟨A, hA, hAM, .inr ⟨h0, min_le_right _ _, fun t ht => (min_le_left _ _).trans (h4 t ht)⟩⟩
  · have h1 : 0 < ρ₁ := (ge_of_tendsto' hρ₁ fun t => (hρ0 t).le).lt_of_ne' h0
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hρ₁.eventually_const_le (half_lt_self h1))
    refine ⟨1, one_pos, 0, R, fun T hT => ?_⟩
    filter_upwards [h.eventually_one_le (S := Ici T) (half_pos h1) fun t ht => hR t (hT.trans ht)]
      with n hn
    exact ⟨0, contDiff_const, fun t => by simp, .inl fun t ht => hillRate_eq_zero hk (hn t ht)⟩

/-- **Early times**: the radii stay outside of the hills, or they come from the outer slope. -/
theorem exists_early (hk : IsHillProfile k C K) (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) {l ρ₀ : ℝ}
    (hΛ₀ : Tendsto Λ atBot (𝓝 (-l))) (hρ₀ : Tendsto ρ atBot (𝓝 ρ₀)) (hl : ρ₀ = 0 → l ∈ Ioo 0 K) :
    ∃ ε > 0, ∃ R, ∀ T ≥ R, ∀ᶠ n in atTop,
      (∀ t, t ≤ -T → hillRate k (r n t ^ 2 / δ n ^ 2) = 0) ∨
        ρ₀ = 0 ∧ ε ≤ l ∧ ∀ t, t ≤ -T → hillRate k (r n t ^ 2 / δ n ^ 2) - l ≤ -ε := by
  rcases eq_or_ne ρ₀ 0 with h0 | h0
  · obtain ⟨η, hη, ε, hε, h1⟩ := exists_forall_hillRate_le hk (hl h0)
    obtain ⟨R, hR⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hΛ₀ _ (half_pos hη))
    refine ⟨min ε l, lt_min hε (hl h0).1, -R, fun T hT => ?_⟩
    filter_upwards [h.eventually _ (half_pos hη), h.eventually_one_le_of_pos hρ hρ0 |T|] with
      n ⟨Λ', hΛ', hr, h2⟩ h3
    refine .inr ⟨h0, min_le_right _ _, fun t ht => (h1 (δ n) (h.pos n) hΛ' hr (-T)
      (h3 (-T) ⟨neg_le_neg (le_abs_self T), neg_le_abs T⟩) (fun t ht => ?_) t ht).trans
        (neg_le_neg (min_le_left _ _))⟩
    have h5 := (hR t (by linarith)).le
    rw [Real.dist_eq, sub_neg_eq_add] at h5
    have h6 := abs_sub_le (Λ' t) (Λ t) (-l)
    rw [sub_neg_eq_add, sub_neg_eq_add] at h6
    linarith [(h2 t).1]
  · have h1 : 0 < ρ₀ := (ge_of_tendsto' hρ₀ fun t => (hρ0 t).le).lt_of_ne' h0
    obtain ⟨R, hR⟩ := eventually_atBot.1 (hρ₀.eventually_const_le (half_lt_self h1))
    refine ⟨1, one_pos, -R, fun T hT => ?_⟩
    filter_upwards [h.eventually_one_le (S := Iic (-T)) (half_pos h1) fun t ht =>
      hR t (ht.trans (by linarith))] with n hn
    exact .inl fun t ht => hillRate_eq_zero hk (hn t ht)

end AreNearRadii

end Radii

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {k : ℝ → ℝ} {C K : ℝ}

section Near

variable (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
  {a b : D.BlownUpClass} {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
  (hr : ∀ t, 0 < (γ t).radius) {δ : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
  (h : AreNearRadii k δ (fun t => rate D.isLocalFrameOn D.field D.perturbation (γ t))
    (fun t => (γ t).radius) r)
  {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {c' : ℕ → ℝ →ᵇ D.ZeroTerm}
  (hc' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
    hillRate k (r n t ^ 2 / δ n ^ 2) • D.normalTerm (γ t)‖ ≤ ε)

include hD hγ hr h hc hc' in
/-- **Nearby equations** are bounded below with the same conditions. -/
theorem AreNearRadii.exists_norm_le (hk : IsHillProfile k C K) {x y : D.Point}
    (h₀ : TendsToPoint D.frame atBot γ x.1) (h₁ : TendsToPoint D.frame atTop γ y.1)
    (hx : x.1.radius = 0 → -rate D.isLocalFrameOn D.field D.perturbation x.1 ∈ Ioo 0 K)
    (hy : y.1.radius = 0 → rate D.isLocalFrameOn D.field D.perturbation y.1 ∈ Ioo 0 C) {l : ℕ}
    {ℓ : D.spinc.pairs.jets →L[ℝ] Fin l → ℝ} (hi : (withForms (D.line c) ℓ).IsInvertible) :
    ∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖v‖ ≤ K * (‖D.line ((1 - z) • c + z • c' n) v‖ + ‖ℓ v‖) := by
  have hρ : Continuous fun t => (γ t).radius := hγ.1.2.continuous
  obtain ⟨B, hB⟩ := exists_norm_hillRate_le hk
  obtain ⟨ε₁, hε₁, M, R₁, h1⟩ := h.exists_late hk hρ hr (tendsto_rate_of_isConfiguration
    D.contMDiff_field D.field_ne_zero D.isTame hγ.2.1 y.2.1 h₁) h₁.2.1 hy
  obtain ⟨ε₂, hε₂, R₂, h2⟩ := h.exists_early hk hρ hr ((neg_neg (rate D.isLocalFrameOn D.field
    D.perturbation x.1)).symm ▸ tendsto_rate_of_isConfiguration
      D.contMDiff_field D.field_ne_zero D.isTame hγ.2.1 x.2.1 h₀) h₀.2.1 hx
  obtain ⟨R, K', κ, hκ, h3⟩ := exists_norm_le_of_far hD hγ h₀ h₁ hc hi (lt_min hε₁ hε₂) (max M B)
  obtain ⟨T, hT, hT₁, hT₂, hT0⟩ : ∃ T, R ≤ T ∧ R₁ ≤ T ∧ R₂ ≤ T ∧ 0 < T :=
    ⟨max (max R R₁) (max R₂ 1), by simp, by simp, by simp, by simp⟩
  refine ⟨K', ?_⟩
  filter_upwards [h1 T hT₁, h2 T hT₂, h.eventually_one_le_of_pos hρ hr T, h.eventually 1 one_pos,
    hc' κ hκ] with n ⟨A, hA, hAM, hy'⟩ hx' h5 ⟨Λ', _, hr', _⟩ h6 z ⟨hz0, hz1⟩ v
  have hrc : Continuous (r n) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivWithinAt_univ.1 (hr'.hasDerivWithinAt t (mem_univ t))).continuousAt
  refine h3 T hT (m := fun t => z * hillRate k (r n t ^ 2 / δ n ^ 2))
    (A := fun t => z * (Real.smoothTransition (2 * t / T) * A t)) (c' := (1 - z) • c + z • c' n)
    (continuous_const.mul ((continuous_hillRate hk.contDiff).comp ((hrc.pow 2).div_const _)))
    (contDiff_const.mul ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul hA))
    (fun t => ⟨?_, ?_⟩) (fun t ht => ?_)
    (hy'.imp (fun h t ht => by rw [h t ht, mul_zero]) fun ⟨h7, h8, h9⟩ =>
      ⟨h7, (hy h7).1, fun t ht => ?_⟩)
    (hx'.imp (fun h t ht => by rw [h t ht, mul_zero]) fun ⟨h7, h8, h9⟩ =>
      ⟨h7, neg_pos.1 (hx h7).1, fun t ht => ?_⟩) (fun t => ?_) v
  · rw [abs_mul, abs_of_nonneg hz0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz1).trans
      ((hB _ (by positivity)).trans (le_max_right _ _))
  · rw [abs_mul, abs_mul, abs_of_nonneg hz0, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (mul_nonneg (Real.smoothTransition.nonneg _) (abs_nonneg _))
      hz1).trans ((mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
        ((hAM t).trans (le_max_left _ _)))
  · rw [hillRate_eq_zero hk (h5 t (abs_le.1 ht)), mul_zero]
  · have h10 : ((1 - z) • c + z • c' n) t - c t -
        (z * hillRate k (r n t ^ 2 / δ n ^ 2)) • D.normalTerm (γ t) =
          z • (c' n t - c t - hillRate k (r n t ^ 2 / δ n ^ 2) • D.normalTerm (γ t)) := by
      show (1 - z) • c t + z • c' n t - c t - _ = _
      module
    rw [h10, norm_smul, Real.norm_of_nonneg hz0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz1).trans (h6 t)
  · have h10 : (fun t => z * (Real.smoothTransition (2 * t / T) * A t)) =ᶠ[𝓝 t]
        fun t => z * A t := by
      filter_upwards [lt_mem_nhds (show T / 2 < t by linarith)] with s hs
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hT0).2 (by linarith)), one_mul]
    rw [h10.deriv_eq, deriv_const_mul _ (hA.differentiable one_ne_zero t)]
    linarith [mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 hz1),
      mul_le_mul_of_nonneg_left (h9 t ht) hz0, min_le_left ε₁ ε₂]
  · have h10 : (fun t => z * (Real.smoothTransition (2 * t / T) * A t)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show t < 0 by linarith)] with s hs
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        hT0.le), zero_mul, mul_zero]
    rw [h10.deriv_eq, deriv_const, add_zero]
    linarith [mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 hz1),
      mul_le_mul_of_nonneg_left (h9 t ht) hz0, min_le_right ε₁ ε₂]

include hγ hr h hc' in
/-- **Nearby equations converge** on each section. -/
theorem AreNearRadii.tendsto_line (hk : IsHillProfile k C K) (v : D.spinc.pairs.jets) :
    Tendsto (fun n => D.line (c' n) v) atTop (𝓝 (D.line c v)) := by
  obtain ⟨B, hB⟩ := exists_norm_hillRate_le hk
  obtain ⟨N, hN⟩ := exists_forall_normalTerm hγ
  refine SliceDatum.tendsto_line (C := 1 + B * ‖N‖) ?_ (fun t => ?_) v
  · filter_upwards [hc' 1 one_pos] with n hn t
    have h1 := norm_le_norm_add_norm_sub' (c' n t - c t)
      (hillRate k (r n t ^ 2 / δ n ^ 2) • D.normalTerm (γ t))
    have h2 : ‖hillRate k (r n t ^ 2 / δ n ^ 2) • D.normalTerm (γ t)‖ ≤ B * ‖N‖ := by
      rw [norm_smul, ← hN]
      exact mul_le_mul (hB _ (by positivity)) (N.norm_coe_le_norm t) (norm_nonneg _)
        ((norm_nonneg _).trans (hB 0 le_rfl))
    linarith [hn t]
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hc' _ (half_pos hε), h.eventually_one_le_of_pos (ρ := fun t => (γ t).radius)
      hγ.1.2.continuous hr |t|] with n hn h1
    have h2 := hn t
    rw [hillRate_eq_zero hk (h1 t ⟨neg_abs_le t, le_abs_self t⟩), zero_smul, sub_zero] at h2
    rw [dist_eq_norm]
    linarith

end Near

variable {p : D.Slice} {σ : BlownUp D.Slice → ℂ}

/-- **The rates of lifts** are levels of the hill. -/
theorem Push.IsLiftIn.neg_rate_mem_closure {P : D.Push p σ k} {I : Set ℝ}
    {x : ∀ n, (P.datum n).BlownUpClass} {a : D.BlownUpClass} (h : P.IsLiftIn I x a)
    (hk : IsHillProfile k C K) (hI : I ⊆ Ioi 0) {c : BlownUp D.Slice}
    (hc : a.IsRepresentedBy _ _ _ c) :
    -rate D.isLocalFrameOn D.field D.perturbation c ∈ closure (k '' I) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨c', c₀, h₀, hc', hx⟩ := h
  rw [← (hc.rate_eq hu hu0 D.isTame h₀).2]
  refine mem_closure_of_tendsto (hc'.tendsto_rate hu hu0 D.isTame (hx.mono fun n hn => hn.1.1.1)
    h₀.1.1).neg (hx.mono fun n hn => ⟨_, hn.2, ?_⟩)
  have h1 := (P.isCriticalPoint_iff n _).1 hn.1.1
  have h2 : rate D.isLocalFrameOn D.field (P.hill n) (c' n) * (c' n).radius = 0 :=
    congrArg (fun v => v.2.1) h1.2
  have h3 : (c' n).radius ≠ 0 := fun h => by
    have h4 := hI hn.2
    simp [h] at h4
  have h4 := (blownGradient_add_radialTerm hu hu0 D.isTame
    (hk.contDiff.comp (contDiff_id.div_const (P.radius n ^ 2))) h1.1).1
  rw [P.isPush.eq_add] at h2
  exact (neg_eq_of_add_eq_zero_right (h4.symm.trans ((mul_eq_zero.1 h2).resolve_right h3))).symm

/-- **The rates of first lifts** of classes on the boundary. -/
theorem Push.IsFirstLift.neg_rate_mem {P : D.Push p σ k} {x : ∀ n, (P.datum n).BlownUpClass}
    {a : D.BlownUpClass} (hx : P.IsFirstLift x a) (hk : D.IsHillFor 0 k) (hk' : IsHillProfile k C K)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {c : BlownUp D.Slice}
    (hc : a.IsRepresentedBy _ _ _ c) (h0 : c.radius = 0) :
    (a ∉ stableClasses _ _ _ →
      -rate D.isLocalFrameOn D.field D.perturbation c ∈ Ioo 0 K) ∧
    (a ∈ stableClasses _ _ _ →
      -rate D.isLocalFrameOn D.field D.perturbation c ∈ Ioo (-C) 0) := by
  constructor <;> intro ha
  · rw [IsFirstLift, if_neg ha] at hx
    have h2 : k '' Ioi (1 / 2) ⊆ Icc 0 K := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨hk'.nonneg hs.le, ?_⟩
      rcases le_total s 1 with h3 | h3
      · exact hk'.apply_half ▸ (hk'.strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨hs.le, h3⟩ hs).le
      · exact (hk'.eq_zero s h3).trans_le hk'.pos.le
    obtain ⟨h3, h4⟩ := closure_minimal h2 isClosed_Icc (hx.neg_rate_mem_closure hk'
      (Ioi_subset_Ioi (by norm_num)) hc)
    refine ⟨h3.lt_of_ne' (neg_ne_zero.2 ((hD.1 _ hc.1).rate_ne_zero D.contMDiff_field
      D.field_ne_zero D.isTame h0)), h4.lt_of_ne fun h => hk.rate_ne c hc.1 h0 (1 / 2) (by simp) ?_⟩
    rw [hk'.apply_half, ← h, neg_neg]
  · rw [IsFirstLift, if_pos ha] at hx
    obtain ⟨c', hc', -, h2⟩ := ha
    rw [← (hc'.rate_eq D.contMDiff_field D.field_ne_zero D.isTame hc).2] at h2
    have h3 : k '' Ioo (1 / 4) (1 / 2) ⊆ Ici (-C) := by
      rintro _ ⟨s, hs, rfl⟩
      exact hk'.apply_quarter ▸ (hk'.strictMonoOn (by norm_num) hs.2.le hs.1).le
    have h4 := closure_minimal h3 isClosed_Ici (hx.neg_rate_mem_closure hk'
      (fun s hs => (by norm_num : (0 : ℝ) < 1 / 4).trans hs.1) hc)
    refine ⟨h4.lt_of_ne fun h => hk.rate_ne c hc.1 h0 (1 / 4) (by simp) ?_, neg_lt_zero.2 h2⟩
    rw [hk'.apply_quarter, h, neg_neg]

/-- **Nearby equations off the boundary**: if trajectories near smaller and smaller hills converge
to a trajectory off the boundary, then their linearised equations are bounded below with the same
conditions, and they converge on each section. -/
theorem Push.exists_norm_le_of_radius_pos (hk : D.IsHillFor 0 k) (P : D.Push p σ k)
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {a b : D.BlownUpClass}
    {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase}
    (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
      MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    {c : ℝ →ᵇ D.ZeroTerm} (hc : ∀ t, D.IsPointTerm (γ t) (c t)) {c' : ℕ → ℝ →ᵇ D.ZeroTerm}
    (hc' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ‖c' n t - c t -
      hillRate k ((γ' n t).radius ^ 2 / P.radius n ^ 2) • D.normalTerm (γ t)‖ ≤ ε)
    (hr : ∀ t, 0 < (γ t).radius) (hx : P.IsFirstLift x a)
    (hy : P.IsFirstLift y b) {l : ℕ} {ℓ : D.spinc.pairs.jets →L[ℝ] Fin l → ℝ}
    (hi : (withForms (D.line c) ℓ).IsInvertible) :
    (∃ K, ∀ᶠ n in atTop, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v,
      ‖v‖ ≤ K * (‖D.line ((1 - z) • c + z • c' n) v‖ + ‖ℓ v‖)) ∧
    ∀ v, D.line c v = 0 → Tendsto (fun n => D.line (c' n) v) atTop (𝓝 0) := by
  obtain ⟨C, K, -, -, hk'⟩ := hk.exists_isHillProfile
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have h1 : ∀ᶠ n in atTop, ∀ t, 0 < (γ' n t).radius := by
    filter_upwards [hγ', hη 0 _ (hr 0)] with n hn h1 t
    have h2 : |(γ' n 0).radius - (γ 0).radius| < (γ 0).radius := (h1 0).2.2
    exact hn.radius_pos hu hu0 (P.isTame n) (by linarith [(abs_lt.1 h2).1]) t
  have h : AreNearRadii k P.radius (fun t => rate D.isLocalFrameOn D.field D.perturbation (γ t))
      (fun t => (γ t).radius) fun n t => (γ' n t).radius :=
    ⟨P.isPush.pos, P.isPush.tendsto, fun ε => P.eventually_isRadiusOn hk hγ hγ' hη h1⟩
  refine ⟨?_, fun v hv => hv ▸ h.tendsto_line hγ hr hc' hk' v⟩
  obtain ⟨c₀, hc₀, h₀⟩ := hγ.2.2.2.1
  obtain ⟨c₁, hc₁, h₁⟩ := hγ.2.2.2.2
  refine h.exists_norm_le hD hγ hr hc hc' hk' (x := ⟨c₀, hc₀.1⟩) (y := ⟨c₁, hc₁.1⟩) h₀ h₁
    (fun h0 => (hx.neg_rate_mem hk hk' hD hc₀ h0).1 fun h =>
      (hr 0).ne' (radius_eq_zero_of_isTrajectory hγ (.inl h) 0)) (fun h0 => ?_) hi
  have h2 := (hy.neg_rate_mem hk hk' hD hc₁ h0).2 ⟨c₁, hc₁, h0, (le_of_not_gt fun h =>
    (hr 0).ne' (radius_eq_zero_of_isTrajectory hγ (.inr ⟨c₁, hc₁, h0, h⟩) 0)).lt_of_ne'
      ((hD.1 _ hc₁.1).rate_ne_zero hu hu0 D.isTame h0)⟩
  exact ⟨neg_neg_iff_pos.1 h2.2, neg_lt_neg_iff.1 h2.1⟩

end FurtherProofs.MonopoleKnot.SliceDatum
