/-
Families of half-line trajectories as curves in the unstable manifold.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Rate
import Canon.Lemmas.MonopoleFloer.Reducible.RadialEquation
import Canon.Lemmas.MonopoleFloer.StableManifold.Basic

/-!
# Curves in the unstable manifold

A smooth family of paths which move against the gradient at negative times is, for small parameters
`s ≥ 0`, a curve in the unstable manifold if its radii do not become negative.

## Main results

* `MonopoleFloer.curveVelocity_mem_unstableTangentSpace`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : CriticalClass he u q}

/-- A smooth function which is the identity up to `δ`, and whose values lie between zero and `2 δ`
at positive numbers. -/
private theorem exists_stop {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
    (∀ t ≤ δ, κ t = t) ∧ (∀ t, κ t ≤ 2 * δ) ∧ ∀ t, 0 ≤ t → 0 ≤ κ t := by
  refine ⟨fun t => t * Real.smoothTransition (2 - t / δ), contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)), fun t ht => ?_, fun t => ?_, fun t ht =>
      mul_nonneg ht (Real.smoothTransition.nonneg _)⟩
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by linarith [(div_le_one hδ).2 ht]), mul_one]
  · obtain h | h := le_total t (2 * δ)
    · obtain h0 | h0 := le_total t 0
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.smoothTransition.nonneg _)).trans
          (by positivity)
      · exact (mul_le_of_le_one_right h0 (Real.smoothTransition.le_one _)).trans h
    · beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀ hδ).2 h]), mul_zero]
      positivity

/-- **Velocities of families of half-line trajectories** are tangent to the unstable manifold, if
the radii do not become negative. -/
theorem curveVelocity_mem_unstableTangentSpace
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {Γ : ℝ → ℝ → BlownUp Y} (hΓ : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (x 1))
    (hφ : ∀ s t, ∫ y, ‖(Γ s t).spinor y‖ ^ 2 ∂frameVolume e = 1)
    (hf : ∀ s, ∀ t ≤ 0, tangentTimeDeriv (coordinates (Γ s)) t = -blownGradient he u q (Γ s t))
    (hl : ∀ s, ∃ c, a.IsRepresentedBy he u q c ∧ TendsToPoint e atBot (Γ s) c)
    (hb : ∃ C, ∀ t ≤ 0, tangentInner e (curveVelocity Γ t) (curveVelocity Γ t) ≤ C)
    (hr : (∀ s t, (Γ s t).radius = 0) ∨ 0 < (Γ 0 0).radius ∨
      (∀ t, (Γ 0 t).radius = 0) ∧ 0 < (curveVelocity Γ 0).2.1) :
    curveVelocity Γ 0 ∈ unstableTangentSpace he u q a (Γ 0 0) := by
  have hl2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ![p.1, p.2] :=
    contDiff_pi.2 fun i => by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  have hrs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Γ p.1 p.2).radius := hΓ.2.comp hl2
  have hΓt {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (s : ℝ) :
      IsSmoothTangentPath (coordinates fun t => Γ s (κ t)) := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => ![s, κ t] :=
      contDiff_pi.2 fun i => by fin_cases i <;> [exact contDiff_const; exact hκ]
    exact ⟨isSmoothFamily_comp hΓ.1 h1, hΓ.2.comp h1⟩
  -- the radii are not negative for small parameters and times
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ > 0, ∀ s ∈ Ico 0 ρ, ∀ t, |t| < ρ → 0 ≤ (Γ s t).radius := by
    obtain hr | hr | ⟨hr, hr'⟩ := hr
    · exact ⟨1, one_pos, fun s _ t _ => (hr s t).ge⟩
    · obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1
        ((hrs.continuous.tendsto (0, 0)).eventually_const_lt hr)
      exact ⟨ρ, hρ, fun s hs t ht => (h (y := (s, t)) (by
        simp [Prod.dist_eq, abs_of_nonneg hs.1, hs.2, ht])).le⟩
    · set R : ℝ × ℝ → ℝ := fun p => (Γ p.1 p.2).radius
      have h1 (s t : ℝ) : HasDerivAt (fun s => (Γ s t).radius) (fderiv ℝ R (s, t) (1, 0)) s :=
        (hrs.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, t)) s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
      obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1
        ((((hrs.continuous_fderiv (by simp)).clm_apply continuous_const).tendsto
          (0, 0)).eventually_const_lt (hr'.trans_eq (h1 0 0).deriv))
      refine ⟨ρ, hρ, fun s hs t ht => (hr t).ge.trans ?_⟩
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 ρ) (f := fun s => (Γ s t).radius)
        (fun s _ => (h1 s t).continuousAt.continuousWithinAt)
        (fun s _ => (h1 s t).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
        ⟨le_rfl, hρ⟩ hs hs.1
      have hs' := interior_subset hs
      rw [(h1 s t).deriv]
      exact (h (y := (s, t)) (by simp [Prod.dist_eq, abs_of_nonneg hs'.1, hs'.2, ht])).le
  -- and so they are for all negative times
  have hr0 (s : ℝ) (hs : s ∈ Ico 0 ρ) (t : ℝ) (ht : t < ρ) : 0 ≤ (Γ s t).radius := by
    obtain ht0 | ht0 := le_total 0 t
    · exact hρ0 s hs t (by rwa [abs_of_nonneg ht0])
    · rw [eq_mul_radialSolution_of_mem (r := fun t => (Γ s t).radius)
        (contDiff_rate hu hu0 hq (hΓt contDiff_id s)).continuous (convex_Iic 0) (mem_Iic.2 le_rfl)
        (fun t ht => ?_) ht0]
      · exact mul_nonneg (hρ0 s hs 0 (by simpa using hρ)) (Real.exp_pos _).le
      · exact ((hΓt contDiff_id s).2.differentiable (by simp) t).hasDerivAt.congr_deriv
          ((congrArg (fun v : Tangent Y => v.2.1) (hf s t ht)).trans (neg_mul _ _).symm)
  obtain ⟨κ, hκ, hκ0, hκ1, hκ2⟩ := exists_stop (δ := ρ / 3) (by positivity)
  have hκρ (t : ℝ) : κ t < ρ := (hκ1 t).trans_lt (by linarith)
  have hκt (t : ℝ) (ht : t ≤ 0) : κ =ᶠ[𝓝 t] id :=
    (eventually_le_nhds (ht.trans_lt (by positivity : 0 < ρ / 3))).mono fun t ht => hκ0 t ht
  have hd {v w : ℝ → Tangent Y} {t : ℝ} (h : v =ᶠ[𝓝 t] w) :
      tangentTimeDeriv v t = tangentTimeDeriv w t :=
    Prod.ext (funext₂ fun y k => (h.fun_comp fun v => v.1 y k).deriv_eq)
      (Prod.ext (h.fun_comp fun v => v.2.1).deriv_eq
        (funext fun y => (h.fun_comp fun v => v.2.2 y).deriv_eq))
  have hv (t : ℝ) (ht : t ≤ 0) :
      curveVelocity (fun s t => Γ (κ s) (κ t)) t = curveVelocity Γ t := by
    refine hd ((hκt 0 le_rfl).mono fun s hs => ?_)
    simp only [coordinates, hs, (hκt t ht).self_of_nhds, id]
  refine Submodule.subset_span ⟨fun s t => Γ (κ s) (κ t), ⟨?_, fun s hs => ⟨⟨hΓt hκ _, fun t =>
    ⟨?_, hr0 _ ⟨hκ2 s hs, hκρ s⟩ _ (hκρ t), hφ _ _⟩, fun t ht => ?_⟩, ?_⟩, ?_⟩, ?_, hv 0 le_rfl⟩
  · have hκ' : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => ![κ (x 0), κ (x 1)] :=
      contDiff_pi.2 fun i => by
        fin_cases i <;> [exact hκ.comp (contDiff_apply ℝ ℝ 0); exact hκ.comp (contDiff_apply ℝ ℝ 1)]
    exact ⟨isSmoothFamily_comp hΓ.1 hκ', hΓ.2.comp hκ'⟩
  · exact isSmoothField_slice (hΓt hκ _).1 t
  · refine (hd ((hκt t ht).mono fun t ht => ?_)).trans ((hf (κ s) t ht).trans ?_)
    · simp only [coordinates, ht, id]
    · rw [(hκt t ht).self_of_nhds, id]
  · exact (hl (κ s)).imp fun c hc => ⟨hc.1, hc.2.congr ((eventually_le_atBot 0).mono fun t ht =>
      congrArg (Γ (κ s)) (hκt t ht).self_of_nhds)⟩
  · exact hb.imp fun C hC t ht => (hv t ht).symm ▸ hC t ht
  · simp only [(hκt 0 le_rfl).self_of_nhds, id]

end MonopoleFloer
