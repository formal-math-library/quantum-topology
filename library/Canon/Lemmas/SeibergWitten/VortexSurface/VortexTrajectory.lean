/-
Flow lines between vortices near approximate trajectories.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.ModelMonopole
import Canon.Lemmas.SeibergWitten.VortexLine.Vortices
import Canon.Lemmas.SeibergWitten.VortexSurface.FlowLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyTrajectory
import Canon.Lemmas.SeibergWitten.VortexSurface.NoObstruction

/-!
# Flow lines between vortices

Near an approximate solution of the Seiberg-Witten equations on the product of the line with a
three-manifold there is a solution, if the linearised equation is uniformly onto. It is a flow line
without obstructions. If the approximate solution has vortices along closed orbits at its ends, the
monopoles at the ends of the flow line have them, too.

## Main result

* `SeibergWitten.VortexSurface.exists_isFlowLine_of_isUniformlyOnto`
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit hu [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The vortices of a limit. -/
private theorem hasVortices_of_hasEnd {ι : Type*} {T : ι → LinearTube e} {v b : Y → Fin 3 → ℝ}
    (hv : IsStableField he v) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {g : ℕ → ℂ → ℝ} {c : ι → ℕ} {z : MonopoleFloer.Field Y} (hz : IsSmoothField z)
    {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasEnd e z.2 σ) {φ : Y → ℍ[ℝ]} {R C r δ δ' ρ : ℝ}
    (hφ : ∀ t, R ≤ t → ∀ y, ‖σ t y - φ y‖ ≤ C) (hr : 0 ≤ r) (hrC : r * C ≤ δ')
    (h : HasVortices T g c δ ρ fun y => r • alphaPart (v y) (direction he u y) (φ y)) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i, 2 * δ < (T i).radius) (hδ' : δ + δ' < 1) :
    HasVortices T g c (δ + δ') ρ (r • alphaPath he u v (fun _ => z) 0) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  refine h.of_norm_sub_le hT hd ?_ (fun y => ?_) hδ0 hδ hδ' fun y => ?_
  · have h1 := hz.2.continuous
    have h2 := imQCLM.continuous.comp hv.smooth.continuous
    have h3 := imQCLM.continuous.comp hn.continuous
    exact ((h1.sub ((h2.mul h1).mul h3)).const_smul (1 / 2 : ℝ)).const_smul r
  · rw [Pi.smul_apply, mul_smul_comm, smul_mul_assoc, alphaPath,
      imQ_mul_alphaPart (hv.dotProduct_self y) (hn1 y)]
  · obtain ⟨δ₁, hδ₁, h1⟩ := hσ
    obtain ⟨K, hK⟩ := h1 []
    have h2 : ‖z.2 y - φ y‖ ≤ C := by
      have h3 : Filter.Tendsto (fun t => C + K * Real.exp (-(δ₁ * t))) Filter.atTop (nhds C) := by
        simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.const_mul_atTop hδ₁)).const_mul K).const_add C
      refine ge_of_tendsto h3 ?_
      filter_upwards [Filter.eventually_ge_atTop (max 0 R)] with t ht
      have h4 := norm_sub_le (σ t y - φ y) (σ t y - z.2 y)
      rw [sub_sub_sub_cancel_left] at h4
      exact h4.trans (add_le_add (hφ t ((le_max_right _ _).trans ht) y)
        (hK t ((le_max_left _ _).trans ht) y))
    have h3 := norm_alphaPart_sub_le (hv.dotProduct_self y) (hn1 y) (φ := z.2 y - φ y) (ψ := 0)
      (by simp)
    rw [sub_zero, sub_zero] at h3
    have h4 : alphaPart (v y) (direction he u y) (z.2 y) -
        alphaPart (v y) (direction he u y) (φ y) =
          alphaPart (v y) (direction he u y) (z.2 y - φ y) := by
      simp only [alphaPart, mul_sub, sub_mul]
      module
    rw [Pi.smul_apply, ← smul_sub, alphaPath, h4, norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (h3.trans h2) hr).trans hrC

/-- **Trajectories between vortices** near approximate trajectories. -/
theorem exists_isFlowLine_of_isUniformlyOnto {ι : Type*} [Fintype ι] {T : ι → LinearTube e}
    {κ : ℝ} (hκ : 0 < κ) {v b l W : Y → Fin 3 → ℝ} (hv : IsStableField he v)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hq : ∀ r, IsTame he u (perturbation v b r))
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y) (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (g : ℕ → ℂ → ℝ) (N₀ : ℕ) : ∃ N : ℝ, 1 ≤ N ∧ ∀ τ ε, 0 < τ → N * τ ≤ 1 → 0 < ε →
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (m : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (d d' : ι → ℕ), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, m (s * t) y = m (s * ρ ^ τ) y ∧
        χ (s * t) y = χ (s * ρ ^ τ) y ∧ A (s * t) y = A (s * ρ ^ τ) y ∧
        φ (s * t) y = φ (s * ρ ^ τ) y) →
      IsUniformlyOnto he u (fun _ => v) m τ ρ χ A φ →
      (∀ t y, ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧
        ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) A φ t y‖ ≤ ρ ^ (1 + τ)) →
      (∀ s, windowMean e (pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) A φ) s ≤
        ρ ^ (τ - 1)) →
      (∀ i, d i ≤ N₀ ∧ d' i ≤ N₀) →
      (∀ p ∈ ({(-1, d), (1, d')} : Set (ℝ × (ι → ℕ))), HasVortices T g p.2 δ ρ fun y =>
        (√(2 * κ * ρ ^ 2))⁻¹ • alphaPart (v y) (direction he u y) (φ (p.1 * ρ ^ τ) y)) →
      ∃ (V : ℝ → Y → SpinorPair) (γ : Y → ℂ) (x y : MonopoleFloer.Field Y)
        (z : ℝ → MonopoleFloer.Field Y), γ ∈ gaugeGroup Y ∧
        IsNearbyLine he u (fun _ => v) m (N * τ) ρ χ (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) A φ
          V z ∧ IsFlowLine he u (perturbation v b (2 * κ * ρ ^ 2)) x (gaugeField he u γ y) z ∧
        (∀ k, IsObstruction he u (perturbation v b (2 * κ * ρ ^ 2)) z k → k = 0) ∧
        ∀ p ∈ ({(x, d), (y, d')} : Set (MonopoleFloer.Field Y × (ι → ℕ))),
          FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) p.1 ∧
          MonopoleFloer.IsNondegenerate he u (perturbation v b (2 * κ * ρ ^ 2)) (blowUp e p.1) ∧
          |energy he u l W p.1 - ∑ i, p.2 i * (T i).period| ≤ ε ∧ HasVortices T g p.2 ε ρ
            ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => p.1) 0) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨N₁, hN₁, h1⟩ := exists_isUniformlyOnto_add (he := he) hu hu0
  obtain ⟨N₂, hN₂, h2⟩ := exists_solution_of_eq_const (he := he) hu hu0
  have hN : 1 ≤ N₁ * N₂ := one_le_mul_of_one_le_of_one_le hN₁ hN₂
  refine ⟨4 * (N₁ * N₂), by linarith, fun τ ε hτ hNτ hε => ?_⟩
  have hNτ' : N₁ * (N₂ * τ) ≤ 1 / 4 := by linarith
  have h2τ : N₂ * τ ≤ N₁ * (N₂ * τ) := le_mul_of_one_le_left (by positivity) hN₁
  have hτ2 : τ ≤ N₂ * τ := le_mul_of_one_le_left hτ.le hN₂
  obtain ⟨ρ₁, h1⟩ := h1 (N₂ * τ) (by positivity) (by linarith)
  obtain ⟨ρ₂, h2⟩ := h2 τ hτ (by linarith)
  obtain ⟨η, ρ₃, hη, h3⟩ := exists_abs_energy_sub_le hκ hu hu0 hv hb hl hlv hW hT hd N₀ hε
  obtain ⟨r, hr, hr'⟩ := Pi.exists_forall_pos_add_lt fun i => (T i).radius_pos
  simp only [zero_add] at hr'
  -- the precision
  set ε₁ := min ε (min η (1 / 4)) with hε₁
  have hε0 : 0 < ε₁ := by positivity
  have hκ2 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨ρ₄, h4⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop (y := 1 / 4) (by norm_num)).eventually
      (ge_mem_nhds (show 0 < ε₁ / 2 * √(2 * κ) by positivity)))
  refine ⟨min (ε₁ / 2) (r / 2), max (max 1 ρ₁) (max ρ₂ (max ρ₃ ρ₄)), by positivity,
    fun ρ m χ A φ d d' hρ hA hφ hc hon hbd hE hdN hdα => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρ₃, hρ₄⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have h5 := h4 ρ hρ₄
  have hr0 : 0 < 2 * κ * ρ ^ 2 := by positivity
  -- the solution
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y =>
      (2 * κ * ρ ^ 2) • v p.2 - b p.2 :=
    ((((2 * κ * ρ ^ 2) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hv.smooth).sub
      hb).comp contMDiff_snd
  obtain ⟨V, x, hV, hVl, hV0, hVm, hVρ, hVs, hx⟩ := h2 ρ (fun _ => v) m
    (fun _ y => (2 * κ * ρ ^ 2) • v y - b y) χ A φ hρ₂ (hv.smooth.comp contMDiff_snd)
    (fun _ => hv.dotProduct_self) hw (fun _ _ => hq _) hA hφ (fun s hs t ht => ⟨rfl, rfl,
      funext fun y => (hc s hs t ht y).1, funext fun y => (hc s hs t ht y).2.1,
      funext fun y => (hc s hs t ht y).2.2.1, funext fun y => (hc s hs t ht y).2.2.2⟩) hon hbd hE
  obtain ⟨hx₀, hxn₀, hAx, hφx⟩ := hx (-1) (by simp)
  obtain ⟨hx₁, hxn₁, hAy, hφy⟩ := hx 1 (by simp)
  simp only [neg_one_mul, one_mul] at hAx hφx hAy hφy
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      A p.1 p.2 - 2 * star (V p.1 p.2).fst :=
    hA.sub ((ContinuousLinearMap.mul ℝ ℍ[ℝ] 2 ∘L starQuaternionCLM ∘L
      WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      φ p.1 p.2 + (V p.1 p.2).snd :=
    hφ.add ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hV)
  -- the trajectory
  obtain ⟨θ, θ', hθ, hθ', hθt, hz⟩ := exists_isFlowLine_of_pathError_eq_zero
    (A := fun t p => A t p - 2 * star (V t p).fst) (φ := fun t p => φ t p + (V t p).snd) hu hu0
    hx₀.smooth hx₁.smooth hA' hφ' hAx hφx hAy hφy fun t p => by
      have h8 : pathError he u (fun _ z k => 2 * κ * ρ ^ 2 * v z k - b z k)
          (fun t p => A t p - 2 * star (V t p).fst) (fun t p => φ t p + (V t p).snd) t p = 0 :=
        hV0 t p
      rw [h8]
      exact ⟨by simp, rfl⟩
  have hon' := h1 ρ (fun _ => v) m χ A φ V hρ₁ (hv.smooth.comp contMDiff_snd)
    (fun _ => hv.dotProduct_self) hA hφ hV (fun l => by
      obtain ⟨B₁, hB₁⟩ := exists_norm_pathDerivs_le he hA
        (fun s hs t ht y => (hc s hs t ht y).2.2.1) l
      obtain ⟨B₂, hB₂⟩ := exists_norm_pathDerivs_le he hφ
        (fun s hs t ht y => (hc s hs t ht y).2.2.2) l
      obtain ⟨B₃, hB₃⟩ := hVl l
      exact ⟨max B₁ (max B₂ B₃), fun t y => ⟨(hB₁ t y).trans (le_max_left _ _),
        (hB₂ t y).trans (le_max_of_le_right (le_max_left _ _)),
        (hB₃ t y).trans (le_max_of_le_right (le_max_right _ _))⟩⟩) (hon.mono hτ2 hρ1) hVs
  have hγ := exp_mem_gaugeGroup hθ' 1
  simp only [one_mul] at hγ
  have hNτ₂ : N₂ * τ ≤ 4 * (N₁ * N₂) * τ := by linarith
  refine ⟨V, _, x (-1), x 1, _, hγ, ⟨hV, hVl, fun t p => (hVρ t p).trans
    (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)), fun s => (hVm s).trans
      (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)), hVs.mono hNτ₂ hρ1,
        hon'.mono (by linarith) hρ1, hV0, fun s hs => ⟨x s, (hx s hs).1.smooth, (hx s hs).2.2⟩, θ,
          fun _ => 1, const_mem_gaugeGroup norm_one, hθ, hθt, fun t => (gaugeField_one ..).symm⟩,
    hz, fun k hk => hon'.eq_zero_of_isObstruction hu hu0 hA' hφ' hθ hθt hk, ?_⟩
  -- the vortices of the ends
  have h8 {s : ℝ} (hs : s ∈ ({-1, 1} : Set ℝ)) {z : MonopoleFloer.Field Y} {c : ι → ℕ}
      (hz : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) z)
      (hzφ : HasEnd e z.2 fun t p => φ (s * t) p + (V (s * t) p).snd) (hcN : ∀ i, c i ≤ N₀)
      (hcα : HasVortices T g c (min (ε₁ / 2) (r / 2)) ρ fun y => (√(2 * κ * ρ ^ 2))⁻¹ •
        alphaPart (v y) (direction he u y) (φ (s * ρ ^ τ) y)) :
      |energy he u l W z - ∑ i, c i * (T i).period| ≤ ε ∧ HasVortices T g c ε ρ
        ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => z) 0) := by
    have h9 : HasVortices T g c (min (ε₁ / 2) (r / 2) + ε₁ / 2) ρ
        ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => z) 0) := by
      refine hasVortices_of_hasEnd hu0 hv (contMDiff_direction he u hu hu0) hT hd hz.smooth hzφ
        (R := ρ ^ τ) (C := ρ ^ (3 / 4 : ℝ)) (fun t ht p => ?_) (by positivity) ?_ hcα
        (by positivity) (fun i => ?_) ?_
      · rw [(hc s hs t ht p).2.2.2, add_sub_cancel_left]
        exact (WithLp.norm_snd_le _ _).trans ((hVρ _ _).trans
          (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)))
      · rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hr0), Real.sqrt_mul (by positivity),
          Real.sqrt_sq hρ0.le, show (3 / 4 : ℝ) = -(1 / 4) + 1 by norm_num, Real.rpow_add hρ0,
          Real.rpow_one]
        exact (mul_le_mul_of_nonneg_right h5 hρ0.le).trans_eq (by ring)
      · linarith [min_le_right (ε₁ / 2) (r / 2), hr' i]
      · linarith [min_le_left (ε₁ / 2) (r / 2), min_le_right ε (min η (1 / 4)),
          min_le_right η (1 / 4)]
    have h10 : HasVortices T g c ε₁ ρ ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => z) 0) :=
      h9.mono (by linarith [min_le_left (ε₁ / 2) (r / 2)])
    refine ⟨?_, h10.mono (min_le_left _ _)⟩
    have h11 := (min_le_right ε (min η (1 / 4))).trans (min_le_left η (1 / 4))
    have h12 := (min_le_right ε (min η (1 / 4))).trans (min_le_right η (1 / 4))
    rw [← alphaPath_smul] at h10
    refine h3 ρ hρ₃ _ (isPath_of_gradient_eq_zero hr0 hz.smooth hz.gradient_eq_zero)
      (fun y hy => ?_) c hcN h10.exists_hasTurns
    have h13 := h10.le_norm y fun i ⟨p, hp, hpy⟩ => hy i ⟨p, lt_of_lt_of_le hp h11, hpy⟩
    nlinarith
  rintro p (rfl | rfl)
  · exact ⟨hx₀, hxn₀, h8 (s := -1) (by simp) hx₀ (by simpa using hφx) (fun i => (hdN i).1)
      (hdα (-1, d) (by simp))⟩
  · exact ⟨hx₁, hxn₁, h8 (s := 1) (by simp) hx₁ (by simpa using hφy) (fun i => (hdN i).2)
      (hdα (1, d') (by simp))⟩

end SeibergWitten.VortexSurface
