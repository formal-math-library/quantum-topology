import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow

/-!
# What the flow of a field in a chart keeps

A compactly supported field in the coordinates of a chart flows by diffeomorphisms of the manifold
that are fixed off its support. They keep the sign of a function along which the field acts by a
multiple, and on a set that they keep the sign of any function without zeros there in the support.

## Main results

* `Canon.exists_chartFieldFlow`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A continuous function without zeros on a preconnected set has one sign there. -/
private theorem pos_iff_of_preconnected {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) : 0 < f a ↔ 0 < f b := by
  constructor <;> intro h <;> by_contra h'
  · obtain ⟨x, hx, hx'⟩ := hS.intermediate_value hb ha hf ⟨not_lt.1 h', h.le⟩
    exact h0 x hx hx'
  · obtain ⟨x, hx, hx'⟩ := hS.intermediate_value ha hb hf ⟨not_lt.1 h', h.le⟩
    exact h0 x hx hx'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace F N]

/-- The flow of a compactly supported field in the coordinates of a chart: it is the flow in the
coordinates, which follows the integral curves and stays in the support, is fixed off it, keeps
the sign of a function on whose differential the field acts by a continuous multiple of it, and on
each set that it keeps the sign of a function without zeros there in the support. -/
theorem exists_chartFieldFlow (e : OpenPartialHomeomorph E N)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm e.target) {V : E → E} (hV : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) (hVe : tsupport V ⊆ e.source) :
    ∃ (G : ℝ → (N ≃ₘ^∞⟮𝓘(ℝ, F), 𝓘(ℝ, F)⟯ N)) (g : ℝ → (E ≃ₘ[ℝ] E)),
      (∀ t, ∀ p ∈ e.source, g t p ∈ e.source ∧ G t (e p) = e (g t p)) ∧
      (∀ x, g 0 x = x) ∧ (∀ x t, HasDerivAt (fun u => g u x) (V (g t x)) t) ∧
      (∀ t, ∀ p ∈ tsupport V, g t p ∈ tsupport V) ∧
      (∀ x, G 0 x = x) ∧ (∀ x, Continuous fun t => G t x) ∧
      (∀ t, ∀ x ∉ e '' tsupport V, G t x = x) ∧
      (∀ (c : ℝ → E) (T : ℝ), 0 ≤ T → c 0 ∈ e.source →
        (∀ s ∈ Icc 0 T, HasDerivAt c (V (c s)) s) → G T (e (c 0)) = e (c T)) ∧
      (∀ (h : N → ℝ) (L a : E → ℝ), DifferentiableOn ℝ L e.source → ContinuousOn a e.source →
        (∀ p ∈ e.source, (0 < h (e p) ↔ 0 < L p) ∧ (h (e p) = 0 ↔ L p = 0)) →
        (∀ p ∈ tsupport V, fderiv ℝ L p (V p) = a p * L p) →
        ∀ t x, (0 < h (G t x) ↔ 0 < h x) ∧ (h (G t x) = 0 ↔ h x = 0)) ∧
      ∀ (s : N → ℝ) (Z : Set N), Continuous s → (∀ t, ∀ x ∈ Z, G t x ∈ Z) →
        (∀ y ∈ e '' tsupport V, y ∈ Z → s y ≠ 0) →
        ∀ t, ∀ x ∈ Z, (0 < s (G t x) ↔ 0 < s x) ∧ (s (G t x) = 0 ↔ s x = 0) := by
  obtain ⟨g, hgc, hg0, -, hgd, hgfix, hguniq⟩ := exists_fieldFlow hV hc
  choose G hGe hGfix using fun t =>
    Chartwise.exists_diffeomorph_supported (F := F) e he he' (g t) hc hVe (hgfix t)
  have hmem : ∀ t p, p ∈ tsupport V → g t p ∈ tsupport V := fun t p hp => by
    by_contra h
    exact h (((g t).injective (hgfix t _ h)).symm ▸ hp)
  have hline : ∀ x ∈ e '' tsupport V, ∀ t, G t x ∈ e '' tsupport V := by
    rintro _ ⟨p, hp, rfl⟩ t
    exact ⟨g t p, hmem t p hp, (hGe t p (hVe hp)).symm⟩
  have h0 : ∀ x, G 0 x = x := fun x => by
    by_cases hx : x ∈ e '' tsupport V
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hGe 0 p (hVe hp), hg0]
    · exact hGfix 0 x hx
  have hGc : ∀ x, Continuous fun t => G t x := fun x => by
    by_cases hx : x ∈ e '' tsupport V
    · obtain ⟨p, hp, rfl⟩ := hx
      simp only [fun t => hGe t p (hVe hp)]
      exact e.continuousOn.comp_continuous
        (hgc.continuous.comp (continuous_id.prodMk continuous_const))
        fun t => hVe (hmem t p hp)
    · simpa only [fun t => hGfix t x hx] using continuous_const
  refine ⟨G, g, fun t p hp => ⟨(em (p ∈ tsupport V)).elim (fun h => hVe (hmem t p h))
      fun h => (hgfix t p h).symm ▸ hp, hGe t p hp⟩, hg0, hgd, hmem, h0, hGc,
    fun t x hx => hGfix t x hx, fun c T hT h hcd => ?_,
    fun h L a hL ha hsgn hfield t x => ?_, fun s Z hs hZ hne t x hx => ?_⟩
  · rw [hGe T _ h, hguniq c T hT hcd]
  · by_cases hx : x ∈ e '' tsupport V
    · obtain ⟨p, hp, rfl⟩ := hx
      have h1 := sign_eq_of_hasDerivAt_mul (u := fun r => L (g r p)) (a := fun r => a (g r p))
        (ha.comp_continuous (hgc.continuous.comp (continuous_id.prodMk continuous_const))
          fun r => hVe (hmem r p hp)) (fun r => (((hL.differentiableAt
            (e.open_source.mem_nhds (hVe (hmem r p hp)))).hasFDerivAt.comp_hasDerivAt r
              (hgd p r))).congr_deriv (hfield _ (hmem r p hp))) t
      simp only [hg0] at h1
      rw [hGe t p (hVe hp), (hsgn _ (hVe (hmem t p hp))).1, (hsgn _ (hVe (hmem t p hp))).2,
        (hsgn _ (hVe hp)).1, (hsgn _ (hVe hp)).2]
      exact h1
    · rw [hGfix t x hx]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · by_cases hxV : x ∈ e '' tsupport V
    · have hne' : ∀ r, s (G r x) ≠ 0 := fun r => hne _ (hline x hxV r) (hZ r x hx)
      have h := pos_iff_of_preconnected isPreconnected_univ
        (hs.comp (hGc x)).continuousOn (fun r _ => hne' r) (mem_univ t) (mem_univ 0)
      simp only [Function.comp_apply, h0] at h
      exact ⟨h, iff_of_false (hne' t) (by simpa [h0] using hne' 0)⟩
    · rw [hGfix t x hxV]
      exact ⟨Iff.rfl, Iff.rfl⟩

end Canon

end
