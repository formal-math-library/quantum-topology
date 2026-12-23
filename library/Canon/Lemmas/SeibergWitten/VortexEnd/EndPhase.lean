/-
The phase of approximate solutions along a surface, at its ends.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndSection
import Canon.Lemmas.SeibergWitten.VortexEnd.SpinorPhase

/-!
# The phase at the ends of a surface

Consider approximate solutions of the Seiberg-Witten equations along a surface. At late times they
have the phase of one section on the three-manifold, where it is not small.

## Main result

* `SeibergWitten.VortexEnd.StillSet.IsEndSection.exists_norm_spinorSMul_sub_le`
-/

open Filter MonopoleFloer Set
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]} {ς : ℝ} {G : Y → Fin 3 → ℝ} {s : Y → ℍ[ℝ]}

/-- **The phase of the start** of a surface at late times is that of a section on the
three-manifold. -/
theorem StillSet.IsEndSection.exists_norm_spinorSMul_sub_le (hς : ς = 1 ∨ ς = -1)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) (hs : N.IsEndSection v μ σ₀ ς G s) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ S₀ : ℝ, ∀ {S l r ε₀ K : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → (∀ i, 2 * r ≤ (T i).radius) → IsNormalSection he u v Ω σ P B →
      IsPositiveMultiple Ω ε σ₀ σ → ∃ S₁ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ A φ : ℝ → Y → ℍ[ℝ],
        IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r 1 ε₀ ε K f σ P B a a' A φ → ∀ t, S₁ ≤ t →
          ∃ q ∈ gaugeGroup Y, ∀ y, δ ≤ ‖s y‖ → ‖spinorSMul (direction he u y) (q y) (φ (ς * t) y) -
            (ρ * √√(G y ⬝ᵥ G y) / ‖s y‖) • s y‖ ≤ δ * ρ := by
  obtain ⟨s₀, hs₀, hss₀⟩ := hs.exists_limit
  obtain ⟨ε, hε, S₀, h1⟩ := h.exists_norm_spinorSMul_sub_le hn hn1 one_half_pos hf hς hs₀
    (half_pos hδ)
  obtain ⟨S₂, h2⟩ := eventually_atTop.1
    (hs.eventually_abs_sub_le hς h (by positivity : 0 < (δ / 2) ^ 2))
  refine ⟨ε, hε, S₀, fun {S l r ε₀ K σ P B} => ?_⟩
  intro Ω hS hl hr hσ hp
  obtain ⟨S₁, ρ₀, h1⟩ := h1 (ε₀ := ε₀) (K := K) hS hl hr hσ hp
  refine ⟨max S₁ S₂, max ρ₀ δ⁻¹, fun ρ hρ A φ hst t ht => ?_⟩
  simp only [max_le_iff] at hρ ht
  obtain ⟨q, hq, hq1, h1⟩ := h1 ρ hρ.1 A φ hst t ht.1
  have hρ0 : 0 < ρ := (inv_pos.2 hδ).trans_le hρ.2
  refine ⟨q, hq, fun y hy => ?_⟩
  have hy0 : s y ≠ 0 := norm_pos_iff.1 (hδ.trans_le hy)
  have h3 {r : ℝ} (hr : 0 < r) {x : ℍ[ℝ]} (hx : s y = r • x) (c : ℝ) :
      (c / ‖s y‖) • s y = (c / ‖x‖) • x := by
    rw [hx, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
    congr 1
    field_simp
  by_cases hyN : y ∈ interior N.carrier
  · obtain ⟨hyc, r, hr, hsy⟩ := hs.exists_eq_smul_vacuum y (interior_subset hyN) hy0
    have h4 := (hst.norm_sub_vacuum_le (ς * t) y hyc).2
    have h5 : N.vacuum y ≠ 0 := fun h5 => hy0 (by rw [hsy, h5, smul_zero])
    rw [hq1 y fun i hi => disjoint_left.1 (h.disjoint_domain i) (.inr (.inl hyc)) hi, h3 hr hsy,
      ← hs.norm_vacuum_sq hn1 hyc, Real.sqrt_sq (norm_nonneg _), mul_div_cancel_right₀ _
      (norm_ne_zero_iff.2 h5)]
    refine le_trans ?_ ((inv_le_iff_one_le_mul₀' hδ).1 hρ.2)
    simpa [spinorSMul] using h4
  · obtain ⟨r, ⟨hr0, hr1⟩, hsy⟩ := hss₀ y hyN
    have hr : 0 < r := hr0.lt_of_ne' fun h4 => hy0 (by rw [hsy, h4, zero_smul])
    have h4 : δ ≤ ‖s₀ y‖ := by
      rw [hsy, norm_smul, Real.norm_of_nonneg hr0] at hy
      exact hy.trans (mul_le_of_le_one_left (norm_nonneg _) hr1)
    obtain ⟨c, hc, hμ⟩ := h.exists_pos
    have h5 : |√(μ (ς * t) y) - √√(G y ⬝ᵥ G y)| ≤ δ / 2 := by
      have h5 := abs_le.1 (h2 t ht.2 y hyN)
      have h6 := Real.sq_sqrt (hc.le.trans (hμ (ς * t) y))
      have h7 := Real.sq_sqrt (Real.sqrt_nonneg (G y ⬝ᵥ G y))
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rcases le_total √(μ (ς * t) y) √√(G y ⬝ᵥ G y) with h8 | h8 <;>
        nlinarith [Real.sqrt_nonneg (μ (ς * t) y), Real.sqrt_nonneg √(G y ⬝ᵥ G y)]
    have h6 := h1 y hyN (by linarith)
    rw [h3 hr hsy]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add_left h6 _).trans ?_)
    rw [← sub_smul, norm_smul, ← sub_div, ← mul_sub, norm_div, norm_norm,
      div_mul_cancel₀ _ (hδ.trans_le h4).ne', norm_mul, Real.norm_of_nonneg hρ0.le,
      mul_one_div_cancel two_ne_zero, one_mul, Real.norm_eq_abs]
    nlinarith

end SeibergWitten.VortexEnd
