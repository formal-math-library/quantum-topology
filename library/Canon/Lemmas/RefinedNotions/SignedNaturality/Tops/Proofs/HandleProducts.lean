/-
Products of integral top generators with one more handle.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.ExchangedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.TurnedProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TopTriples

/-!
# Products of integral tops with one more handle

Let two handlebodies have complete systems with an integral top.  With one more handle there are
three handlebodies, in each of two orders, and systems of circles for which the product of the two
hat tops is a hat top.

## Main results

* `RefinedNotions.SignedNaturality.isMadeByHandles_hasTopProduct`.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding HasCountsAbove HasTopProduct
open FloerTheory.TriangleEdges (windingSpan_eq_of_areEquivalentFamilies)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Integral tops** give products of hat tops with one more handle. -/
theorem isMadeByHandles_hasTopProduct : IsMadeByHandles HasIntegralTop fun D m i j l =>
    (absoluteRule D.Surface D.d).HasTopProduct m i j l where
  last {D m} hk hD her hpure h := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have H : IsSideSetting D m .minus {0} {1, 2} (torsionGenerators D m) := by
      refine isSideSetting_torsionGenerators hk hD (by simp) ?_ ?_
      · rintro _ rfl _ rfl
        exact .refl
      · rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [.refl, her, areEquivalentFamilies_curve_symm her, .refl]
    obtain ⟨Δ₀⟩ := D.nonempty_multiAnalyticData
    obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion hk m H.upper.isBlock hD
    obtain ⟨P₀, hP₀⟩ := exists_regularPath Δ₀ h12
    obtain ⟨R₀, hR₀⟩ := exists_regularPath Δ₀ h02
    obtain ⟨T, J, K, S, B, C, O, hT', -, -, -, hev⟩ := exists_thinNecks Δ₀ hk hN hN' hP₀ hR₀
    obtain ⟨ρ, hev⟩ := hev.exists
    obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ, J', K', Θ, hneck, hd, hs⟩ := hev.exists
    obtain ⟨η, R, z, h0, h1, hz, rfl⟩ := hT'.exists_eq
    have r₀ := S.regular_path 0 1 (by decide)
    have r₁ := S.regular_path 1 2 (by decide)
    obtain ⟨θ, hθ⟩ := h.hasHatTop_of_isRegularPath hk
      (isDiscSetting_hat hD (isClassClosed_torsionGenerators m _)) r₀
    obtain ⟨u, hu⟩ := (hasTops_of_isSide D _ m _ hk H.upper).hasHatTop (a := 1) (b := 2) (by simp)
      (by simp) r₁
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
    have hM : M.IsAdmissible :=
      isAdmissible_modelMultiDiagram hc hdis _ hD (isAdmissible_thinDiagram h0 h1 hz)
    have hset := isDiscSetting_hat hM (isClassClosed_torsionGenerators (D := M) m h01)
    have hprod : (absoluteRule _ _).HasTopProducts Δ₀ m 0 1 2 := by
      exact hasTopProducts_of_upper H (hasOneTorsionClass_of_isPureIn hk m (by decide)
        (show IsPureIn (_ ⊔ windingSpan (range (range ∘ D.curve 2))) from
          windingSpan_eq_of_areEquivalentFamilies her ▸ hpure)) rfl (by simp) (by simp) h12
    exact ⟨η, R, z, h0, h1, hz, c, hc, hdis, hasTopProduct_of_isNeckTriple hneck hd hT' hk hρ hN'
      hs hN hset hθ hu (hprod r₀ r₁ (S.regular_path 0 2 (by decide)) S.regular_family hθ hu)⟩
  first {D m} hk hD her hpure h := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have H : IsSideSetting D m .minus {0, 2} {1} (torsionGenerators D m) := by
      refine isSideSetting_torsionGenerators hk hD (by simp) ?_ ?_
      · rintro _ (rfl | rfl) _ (rfl | rfl)
        exacts [.refl, her, areEquivalentFamilies_curve_symm her, .refl]
      · rintro _ rfl _ rfl
        exact .refl
    obtain ⟨Δ₀⟩ := D.nonempty_multiAnalyticData
    obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion_of_last hk m H.lower.isBlock hD
    obtain ⟨P₀, hP₀⟩ := exists_regularPath Δ₀ h12
    obtain ⟨R₀, hR₀⟩ := exists_regularPath Δ₀ h02
    obtain ⟨T, J, K, S, B, C, O, hT', -, -, -, hev⟩ := exists_thinNecks Δ₀ hk hN hN' hP₀ hR₀
    obtain ⟨ρ, hev⟩ := hev.exists
    obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ, J', K', Θ, hneck, hd, hs⟩ := hev.exists
    obtain ⟨η, R, z, h0, h1, hz, rfl⟩ := hT'.exists_eq
    have r₀ := S.regular_path 0 1 (by decide)
    have r₁ := isRegularPath_reverse (S.regular_path 1 2 (by decide))
    have r₂ := isRegularPath_reverse (S.regular_path 0 2 (by decide))
    obtain ⟨θ, hθ⟩ := h.hasHatTop_of_isRegularPath hk
      (isDiscSetting_hat hD (isClassClosed_torsionGenerators m _)) r₀
    obtain ⟨u, hu⟩ := (hasTops_of_isSide D _ m _ hk H.lower).hasHatTop (a := 2) (b := 0) (by simp)
      (by simp) r₂
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
    have hM : M.IsAdmissible :=
      isAdmissible_modelMultiDiagram hc hdis _ hD (isAdmissible_thinDiagram h0 h1 hz)
    have hset := isDiscSetting_hat hM (isClassClosed_torsionGenerators (D := M) m h01)
    have hprod : (absoluteRule _ _).HasTopProducts Δ₀ m 2 0 1 := by
      exact hasTopProducts_of_lower H (hasOneTorsionClass_of_isPureIn hk m (by decide)
        (show IsPureIn (windingSpan (range (range ∘ D.curve 2)) ⊔ _) from
          windingSpan_eq_of_areEquivalentFamilies her ▸ hpure)) (by simp) (by simp) rfl h02.symm
    exact ⟨η, R, z, h0, h1, hz, c, hc, hdis, hasTopProduct_of_isNeckTriple_turned hneck hd hT' hk hρ
      hN' hs hN hset hu hθ fun G hG => hprod (J := trianglePaths 2 1 (fun s => J 0 2 (1 - s))
        (J 0 1) fun s => J 1 2 (1 - s)) r₂ r₀ r₁ hG hu hθ⟩

end RefinedNotions.SignedNaturality
