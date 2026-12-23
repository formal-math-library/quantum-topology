/-
Flow lines near approximate solutions along currents are unique.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTubeExists
import Canon.Lemmas.SeibergWitten.VortexEnd.StartClock
import Canon.Lemmas.SeibergWitten.VortexEnd.StartSquares
import Canon.Lemmas.SeibergWitten.VortexSurface.ApproximateLine
import Canon.Lemmas.SeibergWitten.VortexSurface.FixedTime
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyFlow
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyPhase

/-!
# Flow lines near the start of a current

Near a rigid current there are approximate solutions of the Seiberg-Witten equations. If the current
moves in time, then a function measures the time of the solutions near them. So two such solutions
with the same ends differ by a gauge transformation and a shift of the time only.

## Main result

* `SeibergWitten.VortexEnd.IsCurrentSection.exists_forall_eq_gaugeField`
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

section Gauge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- A flow line near another one is near the approximate solution, up to gauge. -/
private theorem exists_gauge_of_near {v : Y → Fin 3 → ℝ} {n w : ℝ → Y → Fin 3 → ℝ}
    {τ ρ ε ε' M : ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    {z z' : ℝ → MonopoleFloer.Field Y} {γ : ℝ × Y → ℂ}
    (h : IsNearbyLine he u (fun _ => v) n τ ρ χ w A φ V z)
    (hz : IsFlowOn he u (fun _ => perturbation v 0 (ρ ^ 2)) Set.univ z')
    (hM : ∀ t y, ‖deriv (fun s => (z' s).1 y) t‖ ≤ M ∧ ‖deriv (fun s => (z' s).2 y) t‖ ≤ M)
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ1 : ∀ t y, ‖γ (t, y)‖ = 1 ∧ ‖deriv (fun s => γ (s, y)) t‖ ≤ ε ∧
      let a := gaugeField he u (fun y => γ (t, y)) (z' t)
      ‖a.1 y - (z t).1 y‖ ≤ ε ∧ ‖a.2 y - (z t).2 y‖ ≤ ε)
    (hε : 5 * (ε + ρ ^ (1 / 2 + τ)) ≤ ε') : ∃ g ∈ gaugeGroup Y, ∃ κ : ℝ → Y → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => κ p.1 p.2) ∧
      let x (t : ℝ) := gaugeField he u g (z' t)
      IsFlowOn he u (fun _ => perturbation v 0 (ρ ^ 2)) Set.univ x ∧ ∀ t y,
        ‖deriv (fun s => (x s).1 y) t‖ ≤ M ∧ ‖deriv (fun s => (x s).2 y) t‖ ≤ M ∧
        ‖imQ ((x t).1 y) - 2 * pathGradient e κ t y - A t y‖ ≤ ε' ∧
        ‖spinorSMul (direction he u y) (exp (κ t y * I)) ((x t).2 y) - φ t y‖ ≤ ε' := by
  obtain ⟨g, hg, κ, hκ, h1⟩ := h.exists_phase hu0 hγ hγ1
  refine ⟨g, hg, κ, hκ, hz.gaugeField hu hu0 hg fun _ _ x _ => Prod.ext rfl (funext fun y => by
    simp [perturbation, turnField, spinorSMul]), fun t y => ⟨?_, ?_, (h1 t y).1.trans hε,
      (h1 t y).2.trans hε⟩⟩
  · refine le_of_eq_of_le (congrArg norm ?_) (hM t y).1
    exact deriv_sub_const (f := fun s => (z' s).1 y)
      (fun k => 2 * ((g y)⁻¹ * frameDeriv e k g y).im)
  · refine le_of_eq_of_le ((congrArg norm ?_).trans (norm_spinorSMul
      (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) _)) (hM t y).2
    exact deriv_mul_const
      (IsSmoothFunctionFamily.differentiableAt (u := fun s => (z' s).2) hz.1.2 y t) _

end Gauge

variable {D : SliceDatum} {v : D.Slice → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube D.frame} {k m m' : ι → ℕ} {ν : ι → ℝ} {Z : Set (ℝ × D.Slice)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {x x' : D.Slice → ℍ[ℝ]}
  {σ₀ : ℝ → D.Slice → ℍ[ℝ]} {f : ℂ → ℝ}

/-- **Flow lines near the start of a current** that moves at the point `p₀` are the same up to gauge
transformations and shifts. -/
theorem IsCurrentSection.exists_forall_eq_gaugeField
    (hσ : IsCurrentSection D.isLocalFrameOn D.field v T k m m' ν Z a a' x x' σ₀)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : ∀ i, (T i).IsAdapted D.isLocalFrameOn D.field v 0)
    (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hf : IsProfile (1 / 2) f) {p₀ : ℝ × D.Slice} (hp₀ : p₀ ∈ Z)
    (hp₁ : deriv (fun s => σ₀ s p₀.2) p₀.1 ≠ 0) {N : ℝ} (hN : 1 ≤ N) (K : ℝ) :
    ∃ S₁ l₁ ε₁ τ₁ r₁ : ℝ, 0 < ε₁ ∧ 0 < τ₁ ∧ 0 < r₁ ∧ ∀ {S l r d ε : ℝ} {σ P B : ℝ → D.Slice → ℍ[ℝ]}
      {foot : ℝ × D.Slice → ℝ × D.Slice} {R : ℝ → D.Slice → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {w w' : D.Slice → ℍ[ℝ]}, S₁ ≤ S → l₁ ≤ l → r ≤ r₁ → ε ≤ ε₁ →
      IsNormalTube D.isLocalFrameOn D.field v T k m m' ν a a' S l r d σ P B foot R →
      IsPositiveMultiple (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) ε σ₀ σ →
      HasEnd D.frame w (fun s => σ (-s)) → HasEnd D.frame w' σ →
      IsSolvable D.isLocalFrameOn D.field (fun _ => v) σ P B d foot
        (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
        (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) →
      ∀ M M' : ℝ, ∃ ε' > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₁ → ∃ ρ₀ : ℝ, ∀ (ρ : ℝ)
        (n : ℝ → D.Slice → Fin 3 → ℝ) (A φ : ℝ → D.Slice → ℍ[ℝ]) (V : ℝ → D.Slice → SpinorPair)
        (p q : MonopoleFloer.Field D.Slice) (z z' : ℝ → MonopoleFloer.Field D.Slice)
        (γ : ℝ × D.Slice → ℂ) (b : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
        (hb : IsTame D.isLocalFrameOn D.field b), ρ₀ ≤ ρ → b = perturbation v 0 (ρ ^ 2) →
        IsStart D.isLocalFrameOn D.field v T k m m' ν (1 / 2) ρ S (2 * l) r (ρ ^ (τ - 1)) ε M f σ P
          B a a' A φ →
        IsApproximateLine D.isLocalFrameOn D.field (fun _ => v) n τ ρ (fun _ y => ρ ^ 2 • v y) A φ →
        IsNearbyLine D.isLocalFrameOn D.field (fun _ => v) n (N * τ) ρ (fun _ _ => 1)
          (fun _ y => ρ ^ 2 • v y) A φ V z →
        (∀ c ∈ ({p, q} : Set (MonopoleFloer.Field D.Slice)),
          FurtherProofs.MonopoleKnot.IsMonopole D.isLocalFrameOn D.field b c ∧
            MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field b (blowUp D.frame c)) →
        IsFlowLine D.isLocalFrameOn D.field b p q z → (D.perturb hb).flow p q = 1 →
        (D.perturb hb).functional p ≤ (D.perturb hb).functional q + M' * ρ ^ 2 →
        IsFlowOn D.isLocalFrameOn D.field (fun _ => b) Set.univ z' →
        (∀ c ∈ ({z, z'} : Set (ℝ → MonopoleFloer.Field D.Slice)), ∀ t y, ‖(c t).2 y‖ ≤ M' * ρ ∧
          ‖deriv (fun s => (c s).1 y) t‖ ≤ M' * ρ ^ 2 ∧
          ‖deriv (fun s => (c s).2 y) t‖ ≤ M' * ρ ^ 2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ γ →
        (∀ t y, ‖γ (t, y)‖ = 1 ∧ ‖deriv (fun s => γ (s, y)) t‖ ≤ ε' * ρ ∧
          let x := gaugeField D.isLocalFrameOn D.field (fun y => γ (t, y)) (z' t)
          ‖x.1 y - (z t).1 y‖ ≤ ε' * ρ ∧ ‖x.2 y - (z t).2 y‖ ≤ ε' * ρ) →
        ∃ g ∈ gaugeGroup D.Slice, ∃ s, ∀ t,
          z' t = gaugeField D.isLocalFrameOn D.field g (z (t + s)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨c, c', j, j', S₀, hc, hc', hx, hx', hs, hs'⟩ := hσ.exists_end
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    have h := (exists_isNormalTube (contMDiff_direction _ _ hu hu0)
      (fun y => dotProduct_direction_self _ _ (hu0 y)) hv hv1 hTd hσ.isSectionAt hc hc' hx hx' hs
        hs' (l := 0)).1 i
    ⟨hi.trans_le h.1, hi.trans_le h.2⟩
  obtain ⟨l₁, S₁, ε₁, hε₁, h1⟩ := exists_hasSmallSquares_of_isStart (he := D.isLocalFrameOn)
    (S₀ := S₀) hu hu0 hv hv1 one_half_pos hf hT hTd hk hσ.rotation_eq
    (fun i hi => by simpa using (hs i hi).isSheets)
    (fun i hi => by simpa using (hs' i hi).isSheets) K
  obtain ⟨S₂, r₁, hr₁, h2⟩ := exists_isClock_of_isStart (he := D.isLocalFrameOn) (ν := ν) (a := a)
    (a' := a') hu hu0 hv hv1 one_half_pos hf (fun i t hi => hσ.ne_core p₀ hp₀ i t hi)
    ((hσ.isSectionAt p₀).eventually_eq_zero_iff.self_of_nhds.2 (.inl hp₀)) hp₁
  obtain ⟨N₁, hN₁, h3⟩ := exists_fixesTime D
  have hN0 : 0 < 768 * N * N₁ := by positivity
  refine ⟨max S₁ S₂, max l₁ 0, ε₁, (768 * N * N₁)⁻¹, r₁, hε₁, inv_pos.2 hN0, hr₁, ?_⟩
  intro S l r d ε σ P B foot R w w' hS hl hr hε hNT hσ' hw hw' hsol M M'
  obtain ⟨δ, K₁, hδ, h1⟩ := h1 ((le_max_left _ _).trans hS) ((le_max_left _ _).trans hl) hNT hw hw'
    hsol M
  obtain ⟨K₂, ρ₂, h2⟩ := h2 ((le_max_right _ _).trans hS) ((le_max_right _ _).trans hl) hr hNT hσ'
  obtain ⟨K₃, hK₃⟩ := Finset.exists_le ({1, K₁, K₂, M' + 5} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK₃
  obtain ⟨hK0, hK1, hK2, hK3⟩ := hK₃
  have hK4 : K₃ ≤ 128 * K₃ ^ 4 := by nlinarith [le_self_pow₀ hK0 (four_ne_zero)]
  obtain ⟨ε₀, hε₀, h4⟩ := exists_forall_eq_gaugeField_of_near (he := D.isLocalFrameOn) hu hu0
    (128 * K₃ ^ 4)
  refine ⟨ε₀ / 10, by positivity, fun τ hτ hτ₁ => ?_⟩
  have hτN : 768 * N * N₁ * τ ≤ 1 := (le_inv_mul_iff₀ hN0).1 (by simpa using hτ₁)
  have hτ1 : 768 * (N * τ) ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ N) hτ.le) (sub_nonneg.2 hN₁)]
  have hτ2 : N₁ * (N * τ) ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ N) hτ.le) (by linarith : 0 ≤ N₁)]
  have hτ3 : 0 < N * τ := by positivity
  obtain ⟨ρ₁, h1⟩ := h1 (N * τ) hτ3
  obtain ⟨ρ₃, h3⟩ := h3 K₃ (N * τ) hK0 hτ3 hτ2
  obtain ⟨ρ₄, h4⟩ := h4 (N * τ) hτ3 hτ1
  have hτ4 : τ ≤ N * τ := le_mul_of_one_le_left hτ.le hN
  have h5 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - τ)).eventually_le_const
    (lt_min (lt_min hδ one_pos) hε₀)
  have h6 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - N * τ)).eventually_le_const
    (by positivity : 0 < ε₀ / 10)
  obtain ⟨ρ₅, h5⟩ := eventually_atTop.1 (h5.and h6)
  obtain ⟨ρ₀, hρ₀⟩ := Finset.exists_le ({1, ρ₁, ρ₂, ρ₃, ρ₄, ρ₅} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hρ₀
  refine ⟨ρ₀, ?_⟩
  rintro ρ n A φ V p q z z' γ _ hq hρ rfl hA hA' hz hpq hzf hflow hE hz' hM hγ hγ1
  obtain ⟨i0, i1, i2, i3, i4, i5⟩ := hρ₀
  have hρ1 : 1 ≤ ρ := i0.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨e1, e2⟩ := h5 ρ (i5.trans hρ)
  rw [neg_sub] at e1 e2
  obtain ⟨e1, e3⟩ := le_min_iff.1 e1
  obtain ⟨e1, e4⟩ := le_min_iff.1 e1
  have e5 : ρ ^ (1 / 2 + N * τ) ≤ ε₀ / 10 * ρ := by
    rw [show 1 / 2 + N * τ = N * τ - 1 / 2 + 1 by ring, Real.rpow_add_one hρ0.ne']
    gcongr
  obtain ⟨hmass, ⟨n', hn1, hn2⟩, hU⟩ := h1 ρ A φ (i1.trans hρ) (hA.mono e1 hε)
  obtain ⟨b, hb0, hb⟩ := h2 ρ (i2.trans hρ)
  replace hb := hb ε M A φ (hA.mono e4 le_rfl)
  obtain ⟨g', hg', κ', hκ', hf', hx'⟩ := exists_gauge_of_near hu hu0 hz hz'
    (fun t y => (hM z' (.inr rfl) t y).2) hγ hγ1 (ε' := ε₀ * ρ) (by linarith)
  obtain ⟨g₁, hg₁, κ₁, hκ₁, hf₁, hx₁⟩ := exists_gauge_of_near hu hu0 hz
    (z' := z) ⟨hzf.smooth, fun t _ => hzf.flow t⟩ (fun t y => (hM z (.inl rfl) t y).2)
    (γ := fun _ => 1) (ε := 0) contMDiff_const (fun t y => by simp [gaugeField_one]) le_rfl
  rw [zero_add] at hx₁
  have e6 : ρ ^ (1 / 2 + N * τ) ≤ ρ := by
    simpa using Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith : 1 / 2 + N * τ ≤ 1)
  have hφ (t : ℝ) (y : D.Slice) : ‖φ t y‖ ≤ K₃ * ρ := by
    have h7 := direction_sq_add_sq_add_sq D.isLocalFrameOn D.field (hu0 y)
    have h8 : ‖spinorSMul (direction D.isLocalFrameOn D.field y) (exp (κ₁ t y * I))
        ((gaugeField D.isLocalFrameOn D.field g₁ (z t)).2 y)‖ = ‖(z t).2 y‖ :=
      (norm_spinorSMul h7 (norm_exp_ofReal_mul_I _) _).trans (norm_spinorSMul h7 (hg₁.2 y) _)
    have h9 := norm_le_norm_add_norm_sub' (φ t y) (spinorSMul (direction D.isLocalFrameOn D.field y)
      (exp (κ₁ t y * I)) ((gaugeField D.isLocalFrameOn D.field g₁ (z t)).2 y))
    rw [norm_sub_rev, h8] at h9
    nlinarith [(hM z (.inl rfl) t y).1, (hx₁ t y).2.2.2, mul_le_mul_of_nonneg_right hK3 hρ0.le]
  have hBd (l : List (Fin 4)) : ∃ B, ∀ t y, ‖pathDerivs D.frame A l t y‖ ≤ B ∧
      ‖pathDerivs D.frame φ l t y‖ ≤ B := by
    obtain ⟨B₁, hB₁⟩ := exists_norm_pathDerivs_le D.isLocalFrameOn hA.contMDiff_form
      (fun s hs t ht y => (hA'.eq_end s hs t ht y).2.1) l
    obtain ⟨B₂, hB₂⟩ := exists_norm_pathDerivs_le D.isLocalFrameOn hA.contMDiff_spinor
      (fun s hs t ht y => (hA'.eq_end s hs t ht y).2.2) l
    exact ⟨max B₁ B₂, fun t y => ⟨(hB₁ t y).trans (le_max_left _ _),
      (hB₂ t y).trans (le_max_right _ _)⟩⟩
  obtain ⟨hW, hbW⟩ := h3 ρ (ρ ^ 2) v 0 n (fun _ y => ρ ^ 2 • v y) (fun _ _ => 1) b A φ V p q z hq
    (i3.trans hρ) hv hv1 contMDiff_const hA.contMDiff_form hA.contMDiff_spinor hBd hφ
    (hA'.isUniformlyOnto.mono hτ4 hρ1) hz hpq hzf hflow (hE.trans (by
      have : M' ≤ K₃ := by linarith
      gcongr)) (hb.mono hK2 hρ0) (fun t y ht => hb0 t y (hK2.trans ht)) fun U hU' =>
        (hU U hU').trans (mul_le_mul_of_nonneg_right hK1 (pathMean_nonneg _))
  have hερ : 0 < ε₀ * ρ := by positivity
  have hM' : M' * ρ ^ 2 ≤ 128 * K₃ ^ 4 * ρ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hE' (t : ℝ) (y : D.Slice) : ‖pathError D.isLocalFrameOn D.field (fun _ y => ρ ^ 2 • v y) A φ
      t y‖ ≤ ε₀ * ρ ^ 2 := by
    refine (hA'.norm_le t y).2.2.trans ?_
    rw [show 1 + τ = τ - 1 + 2 by ring, Real.rpow_add hρ0, Real.rpow_two]
    gcongr
  obtain ⟨g, hg, s, h7⟩ := h4 v n' (fun _ _ => 1) ρ A φ b ![κ', κ₁]
    ![fun t => gaugeField D.isLocalFrameOn D.field g' (z' t),
      fun t => gaugeField D.isLocalFrameOn D.field g₁ (z t)] (i4.trans hρ) hv.continuous hv1
    hA.contMDiff_form hA.contMDiff_spinor (hn2.of_le (hK1.trans hK4)) hn1
    (fun ψ hψ => (hmass ψ hψ).trans (mul_le_mul_of_nonneg_right (hK1.trans hK4) (by positivity)))
    (hb.mono (hK2.trans hK4) hρ0) (fun t y ht => hb0 t y ((hK2.trans hK4).trans ht)) hW hbW
    (fun t y => ⟨(hφ t y).trans (mul_le_mul_of_nonneg_right hK4 hρ0.le), hE' t y⟩)
    (fun s => (hA'.windowMean_le s).trans (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)))
    (Fin.forall_fin_two.2 ⟨⟨hκ', hf', fun t y => ⟨(hx' t y).1.trans hM', (hx' t y).2.1.trans hM',
      (hx' t y).2.2⟩⟩, ⟨hκ₁, hf₁, fun t y => ⟨(hx₁ t y).1.trans hM', (hx₁ t y).2.1.trans hM',
        (hx₁ t y).2.2.1.trans (by linarith), (hx₁ t y).2.2.2.trans (by linarith)⟩⟩⟩)
  refine ⟨_, mul_mem_gaugeGroup (mul_mem_gaugeGroup hg₁ hg) (inv_mem_gaugeGroup hg'), s,
    fun t => ?_⟩
  rw [← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hg') (mul_mem_gaugeGroup hg₁ hg),
    ← gaugeField_gaugeField hu0 hg hg₁]
  exact ((gaugeField_inv_gaugeField hu0 hg' (z' t)).symm.trans (congrArg _ (h7 t)))

end SeibergWitten.VortexEnd
