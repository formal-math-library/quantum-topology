/-
Finger windows at bad curves in `R₊` and `R₋`.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerLane
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerProfile
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneWindow

/-!
# Finger windows at curves in `R₊` and `R₋`

When no bad curve meets the open annuli and some bad curve lies in the part of sign `σ`, the lane
of a finger becomes a window of the surface with shortened fibres; it has the one level `2σ`, on a
bad curve of that part.

## Main results

* `Sutured.GoodSurface.exists_finger_window_of_signedPart`: the window.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The lane of a finger, turned to fall, with its four nodes in order. -/
private theorem exists_falling (S : DecomposingSurface γ) (σ : ℤˣ)
    {x : (𝓡∂ 2).boundary S.Surface} {L : EuclideanHalfSpace 3 → M} {Q : ℝ × ℝ → S.Surface}
    {A p₁ p₂ p₃ T : ℝ} (hA : A < 0) (h1 : 0 < p₁) (h2 : p₁ < p₂) (h3 : p₂ < p₃) (hT' : p₃ < T)
    (hL : IsLaneOn L A T) (hQ : Q (0, 0) = x.1)
    (hlev : ∀ᶠ y in 𝓝 (point 0 0 0),
      L y = S.tube (Q (y.1 0, y.1 1), -((σ : ℤ) : ℝ) * y.1 2))
    (hc1 : CrossesAt S L p₁ (σ : ℤ) (-((σ : ℤ) : ℝ))) (hc2 : CrossesAt S L p₂ 0 (-((σ : ℤ) : ℝ)))
    (hc3 : CrossesAt S L p₃ (-((σ : ℤ) : ℝ)) (-((σ : ℤ) : ℝ)))
    (hoff : ∀ v ∈ Icc A T, v ∉ ({0, p₁, p₂, p₃} : Set ℝ) → L (point 0 0 v) ∉ walls S) :
    ∃ (L' : EuclideanHalfSpace 3 → M) (A' T' : ℝ) (p h : ℕ → ℝ) (k₀ : ℕ),
      IsLaneOn L' A' T' ∧ A' < p 0 ∧ p 3 < T' ∧ (∀ k < 3, p k < p (k + 1)) ∧
      (∀ k < 3, h (k + 1) < h k) ∧ (∀ k ≤ 3, |h k| ≤ 3) ∧
      (∀ c ∈ ({-1, 0, 1} : Set ℝ), ∃ k ≤ 3, h k = c) ∧ k₀ ≤ 3 ∧
      h k₀ = 2 * ((σ : ℤ) : ℝ) ∧ (∀ k ≤ 3, h k ∉ ({-1, 0, 1} : Set ℝ) → k = k₀) ∧
      IsLevelAt S L' (p k₀) ∧ L' (point 0 0 (p k₀)) = curvePoint S x ∧
      (∀ k ≤ 3, h k ∈ ({-1, 0, 1} : Set ℝ) →
        IsWallAt γ L' (p k) (h k) ∧ L' (point 0 0 (p k)) ∉ S.carrier) ∧
      ∀ v ∈ Icc A' T', (∀ k ≤ 3, v ≠ p k) → L' (point 0 0 v) ∉ walls S := by
  have h0 : L (point 0 0 0) = curvePoint S x := by
    simpa [curvePoint, hQ] using hlev.self_of_nhds
  rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast at hlev hc1 hc2 hc3 ⊢
  · refine ⟨L, A, T, fun k => [0, p₁, p₂, p₃].getD k 0, fun k => [2, 1, 0, -1].getD k 0, 0, hL,
      by simpa using hA, by simpa using hT', fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
      fun c hc => ?_, by norm_num, by simp, fun k hk h => ?_, ?_, by simpa using h0,
      fun k hk h => ?_, fun v hv h => ?_⟩
    · interval_cases k <;> simp [h1, h2, h3]
    · interval_cases k <;> norm_num
    · interval_cases k <;> norm_num
    · rcases hc with rfl | rfl | rfl
      exacts [⟨3, le_rfl, rfl⟩, ⟨2, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩]
    · interval_cases k <;> simp at h ⊢
    · exact ⟨Q, hlev.mono fun y hy => by simpa using hy⟩
    · have key : ∀ {p c : ℝ}, CrossesAt S L p c (-1) →
          IsWallAt γ L p c ∧ L (point 0 0 p) ∉ S.carrier := fun ⟨hn, i, ζ, hζ⟩ =>
        ⟨⟨i, ζ, hζ.mono fun y hy h => by rw [hy h]; ring_nf⟩, hn⟩
      interval_cases k
      · norm_num at h
      exacts [key hc1, key hc2, key hc3]
    · exact hoff v hv (by
        simpa using And.intro (h 0 (by norm_num))
          (And.intro (h 1 (by norm_num)) (And.intro (h 2 (by norm_num)) (h 3 le_rfl))))
  · have hr : ∀ v : ℝ, reflect (point 0 0 v) = point 0 0 (-v) := fun v => by simp [reflect_apply]
    refine ⟨L ∘ reflect, -T, -A, fun k => [-p₃, -p₂, -p₁, 0].getD k 0,
      fun k => [1, 0, -1, -2].getD k 0, 3, hL.reverse,
      by simpa using hT', by simpa using hA, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
      fun c hc => ?_, le_rfl, by norm_num, fun k hk h => ?_, ?_, ?_,
      fun k hk h => ?_, fun v hv h => ?_⟩
    · interval_cases k <;> simp [h1, h2, h3]
    · interval_cases k <;> norm_num
    · interval_cases k <;> norm_num
    · rcases hc with rfl | rfl | rfl
      exacts [⟨2, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨0, by norm_num, rfl⟩]
    · interval_cases k <;> simp at h ⊢
    · refine ⟨Q, ?_⟩
      have ht : Tendsto reflect (𝓝 (point 0 0 0)) (𝓝 (point 0 0 0)) := by
        simpa using tendsto_reflect 0
      filter_upwards [ht.eventually hlev] with y hy
      rw [comp_apply, hy, reflect_apply]
      simp [max_eq_left y.2]
    · simpa [hr] using h0
    · have key : ∀ {p c : ℝ}, CrossesAt S L p c 1 →
          IsWallAt γ (L ∘ reflect) (-p) c ∧ (L ∘ reflect) (point 0 0 (-p)) ∉ S.carrier :=
        fun {p c} ⟨hn, i, ζ, hζ⟩ => by
          refine ⟨⟨i, ζ, ?_⟩, by simpa [hr] using hn⟩
          have ht : Tendsto reflect (𝓝 (point 0 0 (-p))) (𝓝 (point 0 0 p)) := by
            simpa using tendsto_reflect (-p)
          filter_upwards [ht.eventually hζ] with y hy h
          rw [comp_apply, hy (by simp [reflect_apply, h]), reflect_apply]
          simp [max_eq_left y.2]
          ring_nf
      norm_num at hc1 hc2 hc3
      interval_cases k
      exacts [key hc3, key hc2, key hc1, by norm_num at h]
    · rw [comp_apply, hr]
      refine hoff (-v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ ?_
      have a := h 0 (by norm_num)
      have b := h 1 (by norm_num)
      have c := h 2 (by norm_num)
      have d := h 3 le_rfl
      simp [neg_eq_iff_eq_neg] at a b c d ⊢
      exact ⟨d, c, b, a⟩

/-- **Finger windows at curves in the parts.** -/
theorem exists_finger_window_of_signedPart {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
    [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}
    (S : DecomposingSurface γ) (hT : γ.tori = ∅)
    (hfree : ∀ i, ∀ C ∈ badCurves S,
      Disjoint C (γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}))
    (hR : HasReachingCurves S) (σ : ℤˣ)
    (hne : ∃ C ∈ badCurves S, C ⊆ signedPart γ σ \ γ.annuli) (h : S.IsDecomposition γ') :
    ∃ (S₁ : DecomposingSurface γ) (W : Window S₁),
      ((∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) →
        ∀ x : S₁.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S₁.Surface).Nonempty) ∧
      (badCurves S₁).ncard ≤ (badCurves S).ncard ∧ HasReachingCurves S₁ ∧
      S₁.IsDecomposition γ' ∧ (∀ s, S₁.IsOuter s ↔ S.IsOuter s) ∧ W.width ≤ fingerWidth ∧
      W.levels = {2 * ((σ : ℤ) : ℝ)} ∧ ∀ x y, W.chart y = curvePoint S₁ x →
        curve S₁ x ∈ badCurves S₁ ∧ curve S₁ x ⊆ signedPart γ σ \ γ.annuli := by
  obtain ⟨x, L, Q, A, p₁, p₂, p₃, T, hbad, hxσ, hA, h1, h2, h3, hT', hL, hQ, hlev, hc1, hc2, hc3,
    hoff⟩ := exists_fingerLane S hT σ hfree hR hne
  obtain ⟨L', A', T', p, q, k₀, hL', hA', hB', hp, hq, hq3, hstr, hk₀, hqk, honly, hlevel, hpt,
    hwall, hoff'⟩ := exists_falling S σ hA h1 h2 h3 hT' hL hQ hlev hc1 hc2 hc3 hoff
  have hnot : q k₀ ∉ ({-1, 0, 1} : Set ℝ) := by
    rw [hqk]; rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  obtain ⟨κ, hκ, W, hlv, hw, hcurve⟩ := exists_window S hT hL' hp hA' hB' hq hq3 hstr hwall
    (fun k hk hk' => by
      obtain rfl := honly k hk hk'
      refine ⟨hlevel, fun i hi => ?_⟩
      rw [hpt] at hi
      obtain ⟨w, hw, he⟩ := hi
      refine (hxσ (mem_curve_self S x)).2 (he ▸ collar_mem_annuli_iff.2 ?_)
      rcases hw with h | h | h <;> norm_num at h ⊢ <;> norm_num [h])
    hoff' fingerWidth_pos
  have hlevels : W.levels = {2 * ((σ : ℤ) : ℝ)} := Finset.coe_injective (by
    rw [hlv, Finset.coe_singleton]
    ext c
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hc⟩
      rw [honly k hk hc, hqk]
      rfl
    · rintro rfl
      exact ⟨⟨k₀, hk₀, hqk⟩, hqk ▸ hnot⟩)
  refine ⟨S.shrink hT hκ, W, fun hmeet => hmeet, by rw [badCurves_shrink],
    (hasReachingCurves_shrink_iff S hT hκ).2 hR,
    (S.isDecomposition_shrink_iff hT hκ).2 h, fun s => S.isOuter_shrink_iff hT hκ, hw, hlevels,
    fun x' y hy => ?_⟩
  have hlvl : y.1 2 = q k₀ := by
    have := (W.mem_carrier_iff y).1 (hy ▸ ⟨(x'.1, 0), rfl, rfl⟩)
    rw [hlevels, Finset.mem_singleton] at this
    rw [this, hqk]
  have hmem := hcurve k₀ hk₀ x' y hy hlvl
  erw [curve_shrink S hT hκ x', hpt] at hmem
  erw [badCurves_shrink, curve_shrink S hT hκ x', ← curve_eq_of_mem S hmem]
  exact ⟨hbad, hxσ⟩

end Sutured.GoodSurface
