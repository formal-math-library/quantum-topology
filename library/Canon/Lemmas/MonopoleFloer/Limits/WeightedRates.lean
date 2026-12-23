/-
Bounds for the rates of trajectories spread while the perturbation has a weight.
-/
import Canon.Lemmas.MonopoleFloer.Limits.NearHills
import Canon.Lemmas.MonopoleFloer.Limits.RateSpread
import Canon.Lemmas.MonopoleFloer.Limits.WeightedTrajectories
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# The spread of bounds for the rate, with a weight

The perturbation of the equations is the sum of a constant one-form and a perturbation with a weight
that depends on the time.  The weight is one outside an interval.  If a trajectory of bounded energy
has a bound for its rate at one time, then it has one at all later times, for all perturbations near
a tame one up to hills whose radii are small.

## Main results

* `MonopoleFloer.IsTrajectoryOn.congr`, `MonopoleFloer.IsTrajectoryOn.comp_add_const`: trajectories
  at fewer times and their translates.
* `MonopoleFloer.exists_rate_le_add_of_weight`: **bounds for the rate spread**.
-/

open scoped ContDiff Manifold
open Filter InstantonFloer.Closed MeasureTheory FurtherProofs.MonopoleKnot Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

/-- A function that grows by at most `K` outside an interval and by at most `M` there. -/
private theorem le_add_of_outside {R : ℝ → ℝ} {S K M L a b s t : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hout : ∀ L' ∈ ({L, L + K + M} : Set ℝ), ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      t ≤ -S ∨ S ≤ s → R s ≤ L' → R t ≤ L' + K)
    (hin : ∀ s t, a ≤ s → s ≤ t → t ≤ b → -S ≤ s → t ≤ S → R t ≤ R s + M)
    (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (h : R s ≤ L) : R t ≤ L + (2 * K + M) := by
  have h1 {t : ℝ} (hst : s ≤ t) (ht : t ≤ b) (htS : t ≤ S) : R t ≤ L + K + M := by
    rcases le_total t (-S) with h1 | h1
    · linarith [hout L (.inl rfl) s t hs hst ht (.inl h1) h]
    rcases le_total (-S) s with h2 | h2
    · linarith [hin s t hs hst ht h2 htS]
    · linarith [hout L (.inl rfl) s (-S) hs h2 (h1.trans ht) (.inl le_rfl) h,
        hin (-S) t (hs.trans h2) h1 ht le_rfl htS]
  rcases le_total t S with h2 | h2
  · linarith [h1 hst ht h2]
  rcases le_total S s with h3 | h3
  · linarith [hout L (.inl rfl) s t hs hst ht (.inr h3) h]
  · linarith [hout _ (.inr rfl) S t (hs.trans h3) h2 ht (.inr le_rfl) (h1 h3 (h2.trans ht) le_rfl)]

section Times

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q p : ℝ → Field Y → Field Y} {I J : Set ℝ}
  {γ : ℝ → BlownUp Y} (h : IsTrajectoryOn he u q I γ)
include h

/-- A trajectory at fewer times. -/
theorem IsTrajectoryOn.congr (hJ : ∀ t ∈ J, t ∈ I ∧ q t = p t) : IsTrajectoryOn he u p J γ where
  isSmoothTangentPath := h.isSmoothTangentPath
  isConfiguration := h.isConfiguration
  tangentTimeDeriv_eq t ht := by rw [h.tangentTimeDeriv_eq t (hJ t ht).1, (hJ t ht).2]

/-- **Translates of trajectories** on sets of times. -/
theorem IsTrajectoryOn.comp_add_const (s : ℝ) :
    IsTrajectoryOn he u (fun t => q (t + s)) {t | t + s ∈ I} fun t => γ (t + s) where
  isSmoothTangentPath :=
    have hs : ContDiff ℝ ∞ fun t : ℝ => t + s := contDiff_id.add contDiff_const
    ⟨isSmoothFamily_comp h.isSmoothTangentPath.1 hs, h.isSmoothTangentPath.2.comp hs⟩
  isConfiguration t := h.isConfiguration _
  tangentTimeDeriv_eq t ht := by
    rw [← h.tangentTimeDeriv_eq (t + s) ht]
    exact Prod.ext
      (funext fun y => funext fun k => deriv_comp_add_const (fun r => (γ r).form y k) s t)
      (Prod.ext (deriv_comp_add_const (fun r => (γ r).radius) s t)
        (funext fun y => deriv_comp_add_const (fun r => (γ r).spinor y) s t))

end Times

section Slice

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q) {c : Y → Fin 3 → ℝ}
  (hc : IsTame he u fun _ => (c, 0))
include hu hu0 hq hc

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ} (hZ : IsCompact Z)
  {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ1 : ∀ p, β p ∈ Icc 0 1) (T A : ℝ)
include hZ hβ hβ1

/-- **Bounds for the rate spread** along trajectories of bounded energy, also if a constant one-form
is added to the perturbation and the perturbation has a weight, which is one outside an interval. -/
theorem exists_rate_le_add_of_weight
    (ha : ∀ x, IsCriticalPoint he u ((fun _ => (c, 0)) + q) x →
      IsNondegenerate he u ((fun _ => (c, 0)) + q) x) :
    ∃ M, ∀ L, ∀ᶠ q' in nearHills he u q, ∀ l ∈ Z, ∀ (γ : ℝ → BlownUp Y) (a b : ℝ),
      IsTrajectoryOn he u (fun t => (fun _ => (c, 0)) + β (l, t) • q') (Icc a b) γ →
      (∀ t ∈ Icc a b, T ≤ |t| → β (l, t) = 1) →
      ∫ t in a..b, fieldNorm e 0
        (gradient he u ((fun _ => (c, 0)) + β (l, t) • q') (γ t).blowDown) ^ 2 ≤ A →
      ∀ s t, a + 4 ≤ s → s ≤ t → t + 4 ≤ b → rate he u 0 (γ s) ≤ L → rate he u 0 (γ t) ≤ L + M := by
  obtain ⟨o, F, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction F.isFrame u hu hu0
  let P := lp (fun _ : ℕ => ℝ) 1
  obtain ⟨M₁, H₁⟩ := exists_rate_le (e := F) hu hu0 (isTame_add hu hu0 hc hq) P A ha
  obtain ⟨M₂, H₂⟩ := exists_rate_le_add_smul_of_form hu hu0 hq hc hZ hβ hβ1 (|T| + 4) A P
  obtain ⟨M₃, H₃⟩ := exists_rate_le_add_smul_of_form hu hu0 hq hc (Z := {(0 : ℝ)})
    isCompact_singleton (β := fun _ => 1) contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) 0 A P
  refine ⟨2 * (|M₁| + 2 * |M₃|) + |M₂|, fun L => eventually_nearHills_iff.2 fun Q k ε δ q' h => ?_⟩
  have h' : TendsToPerturbation Q k ((fun _ => (c, 0)) + q) ε δ fun n => (fun _ => (c, 0)) + q' n :=
    ⟨h.contDiff, h.eq_zero, h.tendsto_parameter, h.pos, h.tendsto_radius, fun n => by
      rw [h.eq_add n, add_assoc, add_assoc, add_assoc]⟩
  have hr (x : BlownUp Y) : rate F.isFrame u ((fun _ => (c, 0)) + q) x = rate F.isFrame u q x := by
    simp [rate, spinorGradient, blownPerturbation]
  filter_upwards [H₁ Q k ε δ _ h' (L + |M₃|), H₁ Q k ε δ _ h' (L + (|M₁| + 2 * |M₃|) + |M₂| + |M₃|),
    H₂ Q k ε δ q' h, H₃ Q k ε δ q' h] with n H₁ H₁' H₂ H₃ l hl γ a b hγ hT hA s t hs hst ht hL
  have hq' := (h.isTameFamily hu hu0 hq).2 n
  have hb : IsSmoothFamily fun t => (γ t).blowDown := ⟨hγ.isSmoothTangentPath.1.1,
    (hγ.isSmoothTangentPath.2.contMDiff.comp contMDiff_fst).smul hγ.isSmoothTangentPath.1.2⟩
  have hG : Continuous fun τ => fieldNorm F.toFun 0
      (gradient F.isFrame u ((fun _ => (c, 0)) + β (l, τ) • q' n) (γ τ).blowDown) ^ 2 :=
    (continuous_fieldNorm_family F.isFrame (hb.gradient hn
      (q := fun τ => (fun _ => (c, 0)) + β (l, τ) • q' n) fun _ hz => isSmoothFamily_add
        (IsSmoothMap.isSmoothFamily_apply (q := fun _ => (c, 0)) hc.smooth hz)
        (isSmoothFamily_smul (IsSmoothMap.isSmoothFamily_apply hq'.smooth hz)
          (hβ.comp (contDiff_const.prodMk contDiff_id)))) 0).pow 2
  have hE {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : ∫ τ in s..t, fieldNorm F.toFun 0
      (gradient F.isFrame u ((fun _ => (c, 0)) + β (l, τ) • q' n) (γ τ).blowDown) ^ 2 ≤ A :=
    (intervalIntegral.integral_mono_interval hs hst ht (ae_of_all _ fun τ => sq_nonneg _)
      (hG.intervalIntegrable _ _)).trans hA
  refine le_add_of_outside (R := fun τ => rate F.isFrame u 0 (γ τ)) (S := |T| + 4) (a := a + 4)
    (b := b - 4) (by positivity) (abs_nonneg M₂) (fun L' hL' s t hs hst ht hS hL => ?_)
      (fun s t hs hst ht hsS htS => ?_) hs hst (by linarith) hL
  · have h1 {τ : ℝ} (hτ : τ ∈ Icc (s - 4) (t + 4)) : τ ∈ Icc a b ∧
        (fun _ => (c, 0)) + β (l, τ) • q' n = (fun _ => (c, 0)) + q' n := by
      have h2 : τ ∈ Icc a b := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      rw [hT τ h2 ?_, one_smul]
      · exact ⟨h2, rfl⟩
      · rcases hS with hS | hS
        · linarith [neg_abs_le τ, le_abs_self T, neg_le_abs τ, hτ.2]
        · linarith [le_abs_self τ, le_abs_self T, hτ.1]
    have h2 {τ : ℝ} (hτ : τ ∈ Icc s t) {p p' : Field Y → Field Y}
        (hp : p ∈ ({0, q} : Set (Field Y → Field Y)))
        (hp' : p' ∈ ({0, q} : Set (Field Y → Field Y))) :
        rate F.isFrame u p (γ τ) ≤ rate F.isFrame u p' (γ τ) + |M₃| := by
      have h3 (σ : ℝ) (hσ : σ ∈ Icc (0 - 4 : ℝ) (0 + 4)) : σ + τ ∈ Icc (s - 4) (t + 4) :=
        ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2, hτ.2]⟩
      have h4 := H₃ 0 rfl (fun σ => γ (σ + τ)) 0 0
        ((hγ.comp_add_const τ).congr fun σ hσ => ⟨(h1 (h3 σ hσ)).1, by
          rw [(h1 (h3 σ hσ)).2, one_smul]⟩) ?_ (by simp) le_rfl le_rfl p
          (hp.imp id .inl) p' (hp'.imp id .inl)
      · simp only [zero_add] at h4
        exact h4.trans (by gcongr; exact le_abs_self M₃)
      · refine Eq.trans_le ?_ (hE (s := 0 - 4 + τ) (t := 0 + 4 + τ) (by linarith [hτ.1])
          (by linarith) (by linarith [hτ.2]))
        rw [← intervalIntegral.integral_comp_add_right]
        refine intervalIntegral.integral_congr fun σ hσ => ?_
        rw [(h1 (h3 σ (uIcc_of_le (by norm_num : (0 - 4 : ℝ) ≤ 0 + 4) ▸ hσ))).2, one_smul]
    have h3 : rate F.isFrame u q (γ t) ≤ L' + |M₃| + M₁ := by
      have h4 : IsTrajectoryOn F.isFrame u (fun _ => (fun _ => (c, 0)) + q' n)
          (Icc (s - 4) (t + 4)) γ := hγ.congr fun τ hτ => h1 hτ
      have h5 : ∫ τ in (s - 4)..(t + 4), fieldNorm F.toFun 0
          (gradient F.isFrame u ((fun _ => (c, 0)) + q' n) (γ τ).blowDown) ^ 2 ≤ A := by
        refine Eq.trans_le (intervalIntegral.integral_congr fun τ hτ => ?_)
          (hE (s := s - 4) (t := t + 4) (by linarith) (by linarith) (by linarith))
        rw [(h1 (uIcc_of_le (by linarith : s - 4 ≤ t + 4) ▸ hτ)).2]
      have h6 := (h2 (left_mem_Icc.2 hst) (.inr rfl) (.inl rfl)).trans (add_le_add_left hL _)
      rw [← hr] at h6 ⊢
      rcases hL' with rfl | rfl
      · exact H₁ γ _ _ s t h4 h5 (by linarith) hst (by linarith) h6
      · exact H₁' γ _ _ s t h4 h5 (by linarith) hst (by linarith) h6
    linarith [h2 (right_mem_Icc.2 hst) (p := 0) (p' := q) (.inl rfl) (.inr rfl), le_abs_self M₁]
  · have h1 := H₂ l hl γ s t (hγ.congr fun τ hτ => ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, rfl⟩)
      (hE (by linarith) (by linarith) (by linarith)) hsS hst htS 0 (.inl rfl) 0 (.inl rfl)
    exact h1.trans (by gcongr; exact le_abs_self M₂)

end Slice

end MonopoleFloer
