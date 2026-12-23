/-
The small part of the spinor of approximate solutions near currents.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BetaMeans
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowVortex

/-!
# The small part of the spinor

The part of the spinor of an approximate solution that anticommutes with the field `v` is bounded
along a current where it is simple, and close to zero in the tubes about closed orbits.

## Main results

* `SeibergWitten.VortexEnd.IsStart.mono`: weaker bounds.
* `SeibergWitten.VortexEnd.exists_norm_betaPart_le`: the part along the current.
* `SeibergWitten.VortexEnd.IsTubeStart.norm_betaPart_le`: the part in the tubes.
-/

open Polynomial SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The part `β` does not see spinors in the line bundle. -/
theorem norm_betaPart_le_sub {w n : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) (hn : n ⬝ᵥ n = 1)
    {φ χ : ℍ[ℝ]} (h : imQ w * χ = χ * imQ n) : ‖betaPart w n φ‖ ≤ ‖φ - χ‖ := by
  refine le_of_eq_of_le (congrArg norm ?_) (norm_betaPart_le hw hn (φ - χ))
  rw [betaPart, betaPart, mul_sub, h, sub_mul, mul_assoc χ, imQ_mul_self_of_dotProduct_self hn]
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}

/-- **The small part of the spinor along a current** is bounded. -/
theorem exists_norm_betaPart_le (hu0 : ∀ x, u x ≠ 0) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {κ : ℝ}
    {f : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hκ : 0 < κ) (hf : IsProfile κ f)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) : ∃ C, 0 ≤ C ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ∀ (t : ℝ) (y : Y) (φ : ℍ[ℝ]), ‖φ - vortexSpinor κ f ρ σ B t y‖ ≤ 1 →
        ‖betaPart (v y) (direction he u y) φ‖ ≤ C := by
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_norm_le []
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  refine ⟨√(κ / 2) * (C ^ 2 * |K|) + 1, by positivity, fun ρ hρ t y φ hφ => ?_⟩
  have h1 : ‖betaPart (v y) (direction he u y) (vortexSpinor κ f ρ σ B t y)‖ ≤
      √(κ / 2) * (C ^ 2 * |K|) := by
    rw [betaPart_vortexSpinor (v := fun _ => v) hn1 hσ.imQ_mul hσ.imQ_mul_spinor, norm_smul,
      mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc,
      Real.norm_of_nonneg (hC.one_sub_mul_exp_neg_nonneg (by positivity))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hC.one_sub_mul_exp_neg_le_const (by positivity))
      ((hK t y).2.2.trans (le_abs_self K)) (norm_nonneg _) (sq_nonneg C)) (Real.sqrt_nonneg _)
  have h2 : betaPart (v y) (direction he u y) φ =
      betaPart (v y) (direction he u y) (vortexSpinor κ f ρ σ B t y) +
        betaPart (v y) (direction he u y) (φ - vortexSpinor κ f ρ σ B t y) := by
    rw [betaPart, betaPart, betaPart, mul_sub, sub_mul]
    module
  rw [h2]
  exact (norm_add_le _ _).trans (add_le_add h1 ((norm_betaPart_le (hv1 y) (hn1 y) _).trans hφ))

/-- The small part of the spinor in a tube. -/
theorem IsNearTubeField.norm_betaPart_le {T : LinearTube e} {κ ν ρ δ K : ℝ} {R : Set (ℝ × ℝ × ℂ)}
    {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (hT : T.IsAdapted he u v b₀)
    (h : IsNearTubeField he u T κ ν ρ δ K R P g A φ) {s : ℝ} {p : ℝ × ℂ} (hp : (s, p) ∈ R)
    (hpT : ‖p.2‖ < T.radius) : ‖betaPart (v (T p)) (direction he u (T p)) (φ s (T p))‖ ≤ δ := by
  obtain ⟨k, θ, -, -, -, -, h⟩ := h
  have h1 := (h s p hp).2
  rw [hT.direction_eq p hpT, tubeSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor] at h1
  rw [hT.field_eq p hpT, hT.direction_eq p hpT]
  exact (norm_betaPart_le_sub (by simp) (by simp) (imQ_mul_orbitSpinor _)).trans h1

variable {ι : Type*} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {κ ρ S l r δ ε K : ℝ}
  {f : ℂ → ℝ} {σ P B A φ : ℝ → Y → ℍ[ℝ]} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}

/-- Approximate solutions with weaker bounds. -/
theorem IsStart.mono {δ' ε' : ℝ} (h : IsStart he u v T k m m' ν κ ρ S l r δ ε K f σ P B a a' A φ)
    (hδ : δ ≤ δ') (hε : ε ≤ ε') :
    IsStart he u v T k m m' ν κ ρ S l r δ' ε' K f σ P B a a' A φ := by
  have h1 {T : LinearTube e} {κ ν ρ K : ℝ} {R : Set (ℝ × ℝ × ℂ)} {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ}
      (h : IsNearTubeField he u T κ ν ρ δ K R P g A φ) :
      IsNearTubeField he u T κ ν ρ δ' K R P g A φ := by
    obtain ⟨k, θ, h1, h2, h3, h4, h5⟩ := h
    exact ⟨k, θ, h1, h2, h3, h4, fun s p hp =>
      ⟨(h5 s p hp).1.trans hδ, (h5 s p hp).2.trans hδ⟩⟩
  refine ⟨⟨h.contMDiff_form, h.contMDiff_spinor, fun i hi => ?_, fun i hi => ?_,
    fun i hi => h1 (h.isNearTubeField_core i hi)⟩, fun p hp => ?_⟩
  · obtain ⟨g, h2, h3, h4⟩ := h.exists_left i hi
    exact ⟨g, h2.mono hε, h3, h1 h4⟩
  · obtain ⟨g, h2, h3, h4⟩ := h.exists_right i hi
    exact ⟨g, h2.mono hε, h3, h1 h4⟩
  · exact ⟨(h.norm_sub_le p hp).1.trans hδ, (h.norm_sub_le p hp).2.trans hδ⟩

/-- **The small part of the spinor in the tubes** is close to zero. -/
theorem IsTubeStart.norm_betaPart_le {v : ℝ → Y → Fin 3 → ℝ}
    (h : IsTubeStart he u T k m m' ν κ ρ S l r δ ε K a a' A φ)
    (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀) (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
    (hl : 0 < l) (hr : ∀ i, 4 * r < (T i).radius) {p : ℝ × Y}
    (hp : p ∉ simpleRegion T k m m' S (2 * r) (2 / 3)) :
    ∃ i, (1 < m i ∨ 1 < m' i) ∧ p.2 ∈ (T i).image (T i).radius ∧
      ‖betaPart (v p.1 p.2) (direction he u p.2) (φ p.1 p.2)‖ ≤ δ := by
  obtain ⟨s, y⟩ := p
  have hR (i : ι) := (T i).radius_pos
  have hl' (i : ι) (hi : 1 < m i) (hs : s < -S) {q : ℝ × ℂ} (hq : ‖q.2‖ < 2 / 3 * (T i).radius) :
      ‖betaPart (v s (T i q)) (direction he u (T i q)) (φ s (T i q))‖ ≤ δ := by
    obtain ⟨g, -, -, h1⟩ := h.exists_left i hi
    exact h1.norm_betaPart_le (hT i s) ⟨hs, hq⟩ (by linarith [hR i])
  have hr' (i : ι) (hi : 1 < m' i) (hs : S < s) {q : ℝ × ℂ} (hq : ‖q.2‖ < 2 / 3 * (T i).radius) :
      ‖betaPart (v s (T i q)) (direction he u (T i q)) (φ s (T i q))‖ ≤ δ := by
    obtain ⟨g, -, -, h1⟩ := h.exists_right i hi
    exact h1.norm_betaPart_le (hT i s) ⟨hs, hq⟩ (by linarith [hR i])
  by_contra! h0
  refine hp fun i => ⟨?_, ?_, ?_⟩
  · rintro hi ⟨q, hq, rfl⟩
    have hq : ‖q.2‖ < 2 * r := hq
    have hq' : ‖q.2‖ < 2 / 3 * (T i).radius := by linarith [hr i, hR i]
    refine (h0 i (.inl (hk i hi).1) ⟨q, hq'.trans (by linarith [hR i]), rfl⟩).not_ge ?_
    rcases lt_or_ge |s| (S + l) with hs | hs
    · exact (h.isNearTubeField_core i hi).norm_betaPart_le (hT i s) ⟨hs, hq⟩
        (hq'.trans (by linarith [hR i]))
    · rcases le_abs.1 hs with hs | hs
      · exact hr' i (hk i hi).2 (by linarith) hq'
      · exact hl' i (hk i hi).1 (by linarith) hq'
  · rintro hi hs ⟨q, hq, rfl⟩
    have hq : ‖q.2‖ < 2 / 3 * (T i).radius := hq
    exact (h0 i (.inl hi) ⟨q, hq.trans (by linarith [hR i]), rfl⟩).not_ge (hl' i hi hs hq)
  · rintro hi hs ⟨q, hq, rfl⟩
    have hq : ‖q.2‖ < 2 / 3 * (T i).radius := hq
    exact (h0 i (.inr hi) ⟨q, hq.trans (by linarith [hR i]), rfl⟩).not_ge (hr' i hi hs hq)

end SeibergWitten.VortexEnd
