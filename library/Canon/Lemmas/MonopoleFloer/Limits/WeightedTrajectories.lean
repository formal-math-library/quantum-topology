/-
The rates along trajectories while the weight of the perturbation changes.
-/
import Canon.Lemmas.MonopoleFloer.Limits.TrajectoryLines

/-!
# Rates while the weight of the perturbation changes

Let the perturbation of the equations be a constant one-form and a tame term which is multiplied
with a weight that depends on the time.  Along trajectories of bounded energy the rate of the spinor
grows by a bounded amount only while the weight changes, for all terms near a tame one up to hills
whose radii are small.

## Main result

* `MonopoleFloer.exists_rate_le_add_smul_of_form`
-/

open scoped ContDiff Manifold
open FarTopology.InstantonClosed (FrameFields)
open Filter Manifold MeasureTheory FurtherProofs FurtherProofs.MonopoleKnot Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

omit [T2Space Y] [ConnectedSpace Y] in
include he in
/-- The sum of a linearly bounded perturbation and a part of another one. -/
theorem IsLinearlyBounded.add_smul {p p' : Field Y → Field Y} (hp : IsSmoothMap p)
    (hp' : IsSmoothMap p') {B B' : ℝ} (h : IsLinearlyBounded e B p)
    (h' : IsLinearlyBounded e B' p') {r : ℝ} (hr : r ∈ Icc 0 1) :
    IsLinearlyBounded e (B + B') (p + r • p') := fun x hx => by
  have h1 := isSmoothField_apply hp' hx
  have h2 := fieldNorm_add_le he 0 (isSmoothField_apply hp hx) (isSmoothField_smul h1 r)
  rw [fieldNorm_smul he 0 h1, abs_of_nonneg hr.1] at h2
  rw [add_mul]
  exact h2.trans (add_le_add (h x hx)
    ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hr.2).trans (h' x hx)))

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q) {c : Y → Fin 3 → ℝ}
  (hc : IsTame he u fun _ => (c, 0)) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {Z : Set Λ}
  (hZ : IsCompact Z) {β : Λ × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ1 : ∀ p, β p ∈ Icc 0 1) (T A : ℝ)
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
include hu hu0 hq hc hZ hβ hβ1

/-- **The rate while the weight of the perturbation changes** grows by a bounded amount only. -/
theorem exists_rate_le_add_smul_of_form : ∃ M, ∀ (Q : TameFamily he u E) (k : ℝ → ℝ) (ε : ℕ → E)
    (δ : ℕ → ℝ) (q' : ℕ → Field Y → Field Y), TendsToPerturbation Q k q ε δ q' → ∀ᶠ n in atTop,
      ∀ l ∈ Z, ∀ (γ : ℝ → BlownUp Y) (s t : ℝ),
        IsTrajectoryOn he u (fun τ => (fun _ => (c, 0)) + β (l, τ) • q' n) (Icc (s - 4) (t + 4)) γ →
        ∫ τ in (s - 4)..(t + 4), fieldNorm e 0
          (gradient he u ((fun _ => (c, 0)) + β (l, τ) • q' n) (γ τ).blowDown) ^ 2 ≤ A →
        -T ≤ s → s ≤ t → t ≤ T → ∀ p ∈ ({0, q, q + Q.map (ε n)} : Set (Field Y → Field Y)),
          ∀ p' ∈ ({0, q, q + Q.map (ε n)} : Set (Field Y → Field Y)),
            rate he u p (γ t) ≤ rate he u p' (γ s) + M := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  obtain ⟨B, hB⟩ := exists_isLinearlyBounded E hq
  obtain ⟨B', hB'⟩ := hc.linear_bound
  obtain ⟨M, hM⟩ := exists_isCoulombPath_Icc (e := e) hu hu0 A (B' + B)
  obtain ⟨K, hK, hK'⟩ := exists_isCompact_values_smul hu hu0 hq E (hT := hT) hc
    (hZ.prod (isCompact_Icc (a := -T) (b := T))) (β := fun p => β (p.1.1, p.2 + p.1.2))
      (by fun_prop) (M * (2 + 2 * T))
  obtain ⟨C, hC⟩ := exists_rate_le_add_smul hu hu0 hq E (hT := hT) hK
  refine ⟨|C| * (1 + 2 * T), fun Q k ε δ q' h => ?_⟩
  obtain ⟨r, hr, hCr⟩ := hC Q
  filter_upwards [hB Q k ε δ q' h, hK' Q k ε δ q' h r hr,
    (tendsto_zero_iff_norm_tendsto_zero.1 h.tendsto_parameter).eventually_le_const hr]
    with n hBn hKn hεn l hl γ s t hγ hA hs hst ht p hp p' hp'
  have hq' := (h.isTameFamily hu hu0 hq).2 n
  obtain ⟨g, hg, θ, v, w, hv, hvw, hw, hws⟩ := hM (fun τ => (fun _ => (c, 0)) + β (l, τ) • q' n)
    (fun τ => isTame_add hu hu0 hc (hq'.smul _))
    (fun τ => IsLinearlyBounded.add_smul (he := e.isFrame) (p := fun _ => (c, 0)) hc.smooth
      hq'.smooth hB' hBn (hβ1 _)) γ _ _ s hγ hA ⟨by linarith, by linarith⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hws
  have hT0 : 0 ≤ T := by linarith
  -- the line below is near the compact set
  have h1 (τ : ℝ) (hτ : τ ∈ Icc s t) : ∃ y ∈ K, ‖hT.embed 2 (w τ) - y‖ ≤ r := by
    have h2 := hKn (l, τ) ⟨hl, by linarith [hτ.1], by linarith [hτ.2]⟩ (fun ρ => w (ρ + τ))
      ((hw.mono (le_mul_of_one_le_right hM0 (by linarith))).comp_add_right τ fun ρ hρ =>
        ⟨by linarith [hρ.1, hτ.1], by linarith [hρ.2, hτ.2]⟩)
    simp only [zero_add] at h2
    refine h2 ((hw.norm_le_add s τ ⟨by linarith, by linarith⟩
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).trans ?_)
    rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]
    have h3 := mul_le_mul_of_nonneg_left (by linarith [hτ.2] : τ - s ≤ 2 * T) hM0
    linarith
  -- the rates do not depend on the gauge
  have h2 {p : Field Y → Field Y} (hp : p ∈ ({0, q, q + Q.map (ε n)} : Set (Field Y → Field Y))) :=
    hv.rate_eq hu hu0 hγ.isConfiguration hg (q := p) (by
      rcases hp with rfl | rfl | rfl
      exacts [isTame_zero_of_frame hu hu0, hq, isTame_add hu hu0 hq (Q.isTame _)])
  have h3 := hCr c (ε n) (fun x => k (x / δ n ^ 2)) (fun τ => β (l, τ)) _ v w hεn
    (h.contDiff.comp (contDiff_id.div_const _)) (hβ.comp (contDiff_const.prodMk contDiff_id))
    (fun τ => hβ1 _) (h.eq_add n ▸ hvw) s t hst (Icc_subset_Icc (by linarith) (by linarith)) h1
    p hp p' hp'
  rw [h2 hp, h2 hp'] at h3
  exact h3.trans (add_le_add le_rfl (mul_le_mul (le_abs_self C) (by linarith) (by linarith)
    (abs_nonneg C)))

end MonopoleFloer
