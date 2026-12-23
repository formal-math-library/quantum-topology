/-
Approximate solutions of the Seiberg-Witten equations near each current.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentNormalSection
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.ExistsStart
import Canon.Lemmas.SeibergWitten.VortexEnd.FittedSection
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The start of a current

The normal section of a current is fitted to its multiple cylinders and its ends with many sheets.
So near each current there are approximate solutions of the Seiberg-Witten equations.

## Main result

* `SeibergWitten.VortexEnd.exists_isStart`
-/

open Complex Filter Manifold MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {ι : Type*} [Finite ι] {T : ι → LinearTube e} (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  {k m m' : ι → ℕ} {ν : ι → ℝ}
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  {Z : Set (ℝ × Y)} (hk : ∀ p ∈ Z, ∀ i t, k i ≠ 0 → p.2 ≠ T i (t, 0)) {σ : ℝ → Y → ℍ[ℝ]}
  (hσ : ∀ p, IsSectionAt he u v T k Z σ p) {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
  {c' : (i : ι) → Fin (m' i) → ℝ × ℝ → ℂ} (hc : IsPolynomialEnd he u v T k Z (-1) c)
  (hc' : IsPolynomialEnd he u v T k Z 1 c') {x x' : Y → ℍ[ℝ]} {n n' : ι → ℤ}
  (hx : HasPolynomialEnd T c n x fun s => σ (-s)) (hx' : HasPolynomialEnd T c' n' x' σ) {S₁ : ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (ha : ∀ i, 1 < m i → HasSheets (T i) (ν i) (-1) S₁ (c i) (a i))
  (ha' : ∀ i, 1 < m' i → HasSheets (T i) (ν i) 1 S₁ (c' i) (a' i)) {l : ℝ} (hl : 0 ≤ l)

include hn hn1 hv hv1 hT hd hν hk hσ hc hc' hx hx' ha ha' hl

/-- **Approximate solutions near a current.** -/
theorem exists_isStart [MeasurableSpace Y] [BorelSpace Y]
    (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀) {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ}
    (hf : IsProfile κ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2)
      ∃ (σ' P B : ℝ → Y → ℍ[ℝ]) (w w' : Fin 3 → Y → ℍ[ℝ]) (d K : ℝ) (foot : ℝ × Y → ℝ × Y)
        (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
        IsNormalSection he u (fun _ => v) Ω σ' P B ∧ IsRetraction e σ' d foot R ∧
        (∀ j, HasEnd e (w j) (fun s => ![σ', P, B] j (-s)) ∧ HasEnd e (w' j) (![σ', P, B] j)) ∧
        IsPositiveMultiple Ω ε σ σ' ∧ ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
          ∃ A φ : ℝ → Y → ℍ[ℝ],
            IsStart he u v T k m m' ν κ ρ S l r (ρ ^ (τ - 1)) ε K f σ' P B a a' A φ ∧
            (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, A (s * t) y = A (s * ρ ^ τ) y ∧
              φ (s * t) y = φ (s * ρ ^ τ) y) ∧
            let E := pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ
            (∀ t y, ‖A t y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ t y‖ ≤ ρ ^ (1 + τ) ∧ ‖E t y‖ ≤ ρ ^ (1 + τ)) ∧
            ∀ s, windowMean e E s ≤ ρ ^ (τ - 1) := by
  have h := isSurfaceSection_of_hasPolynomialEnd hn hv hv1 hd hν hk hσ hc hc' hx hx' ha ha'
  obtain ⟨S₁, h1⟩ := h.exists_isNormalSection_isSeam hn hn1 hd (fun i _ => hT i) isClosed_empty
    (fun _ => disjoint_bot_left) isOpen_empty subset_rfl (l + 4)
  obtain ⟨S₂, h2⟩ := h.exists_isFitted (fun i _ => hT i) (fun _ => disjoint_bot_left) (V' := ∅)
    (fun _ => disjoint_bot_left) (l + 4)
  simp only [mem_empty_iff_false, ofPred_false, sdiff_empty] at h1 h2
  obtain ⟨_, hsheets⟩ := h.exists_isSheets fun _ => disjoint_bot_left
  obtain ⟨S₃, h3⟩ := exists_isStart_of_isFitted hn hn1 hv hv1 hb₀ hT hd hν hsheets hl hκ hf hε
  refine ⟨max S₃ (max S₁ S₂ + 2), fun S hS => ?_⟩
  obtain ⟨hS3, hS⟩ := max_le_iff.1 hS
  obtain ⟨hS1, hS2⟩ := max_le_iff.1 (le_sub_iff_add_le.2 hS)
  obtain ⟨r₁, hr₁, h1⟩ := h1 (S - 2) hS1
  obtain ⟨r₂, hr₂, h2⟩ := h2 (S - 2) hS2
  obtain ⟨r₃, hr₃, h3⟩ := h3 S hS3
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun r hr hr' => ?_⟩
  obtain ⟨hr1, hr2, hr3⟩ := (le_min_iff.1 hr').imp_right le_min_iff.1
  obtain ⟨ε', hε', h2⟩ := h2 (3 / 4 * r) (by positivity) (by linarith)
  obtain ⟨σ', P, B, w, w', d, foot, R, q, hσt, hσ', hR, hw, hp, hq⟩ :=
    h1 (3 / 4 * r) (min ε ε') (by positivity) (by linarith) (lt_min hε hε')
  have hΩ : simpleRegion T k m m' (S + l) r (1 / 2) ⊆
      simpleRegion T k m m' (S - 2 + (l + 4)) (3 / 4 * r) (2 / 5) :=
    simpleRegion_subset (by linarith) (mul_le_of_le_one_left hr.le (by norm_num)) (by norm_num)
  obtain ⟨K, hK⟩ := h3 hr hr3 hσt hσ' (hσ'.isSteady hw) hR (h2 (hp.mono subset_rfl
    (min_le_right _ _) fun _ _ => rfl) { hq with
      eq_smul := fun t y hy h => hq.eq_smul t y hy (h.imp_right (min_le_right _ _).trans)
      im_eq_zero := fun t y hy h => hq.im_eq_zero t y hy ((min_le_right _ _).trans h) })
  exact ⟨σ', P, B, w, w', d, K, foot, R, hσ'.mono hΩ, hR, hw,
    hp.mono hΩ (min_le_left _ _) fun _ _ => rfl, hK⟩

end SeibergWitten.VortexEnd
