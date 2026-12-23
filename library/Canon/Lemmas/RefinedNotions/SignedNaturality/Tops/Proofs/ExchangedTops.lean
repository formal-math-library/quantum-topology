/-
Integral top generators of exchanges of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.RelatedProducts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SideTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.TopHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ReadExchanges

/-!
# Integral tops of exchanges

Handles and changes of circles keep integral tops.  So every admissible diagram of two exchanged
handlebodies has one.

## Main results

* `RefinedNotions.SignedNaturality.isKeptByHandles_hasIntegralTop`,
  `RefinedNotions.SignedNaturality.isKeptByChanges_hasIntegralTop`.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove HasTopProduct
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Changes

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {T T' : Set (Fin N)} {i j l : Fin N}
  (H : IsSideSetting D m .minus T T' (torsionGenerators D m)) (h₁ : HasOneTorsionClass D m i l)
include H h₁

/-- **Integral tops with other upper circles.** -/
theorem HasIntegralTop.upper {hij : i ≠ j} (h : HasIntegralTop (D.pair i j hij) m) (hi : i ∈ T)
    (hj : j ∈ T') (hl : l ∈ T') (hil : i ≠ l) : HasIntegralTop (D.pair i l hil) m := by
  by_cases hjl : j = l
  · subst hjl
    exact h
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData D
  obtain ⟨P, hP⟩ := exists_regularPath Δ hij
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨R, hR⟩ := exists_regularPath Δ hil
  obtain ⟨s, hs⟩ := h.hasHatTop_of_isRegularPath H.one
    (isDiscSetting_of_isHalfSetting (H.halfUpper hi) hj) hP
  obtain ⟨t, ht⟩ := (hasTops_of_isSide D Δ m T' H.one H.upper).hasHatTop hj hl hQ
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨K, hK⟩ := exists_regularFamily hP hQ hR
  exact hasIntegralTop_of_isRegularPath hR
    ⟨_, hasTopProducts_of_upper H h₁ hi hj hl hjl hP hQ hR hK hs ht⟩

/-- **Integral tops with other lower circles.** -/
theorem HasIntegralTop.lower {hjl : j ≠ l} (h : HasIntegralTop (D.pair j l hjl) m) (hi : i ∈ T)
    (hj : j ∈ T) (hl : l ∈ T') (hil : i ≠ l) : HasIntegralTop (D.pair i l hil) m := by
  by_cases hij : i = j
  · subst hij
    exact h
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData D
  obtain ⟨P, hP⟩ := exists_regularPath Δ hij
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨R, hR⟩ := exists_regularPath Δ hil
  obtain ⟨s, hs⟩ := (hasTops_of_isSide D Δ m T H.one H.lower).hasHatTop hi hj hP
  obtain ⟨t, ht⟩ := h.hasHatTop_of_isRegularPath H.one
    (isDiscSetting_of_isHalfSetting (H.halfUpper hj) hl) hQ
  obtain ⟨J, rfl, rfl, rfl⟩ := exists_paths_eq hij hjl P Q R
  obtain ⟨K, hK⟩ := exists_regularFamily hP hQ hR
  exact hasIntegralTop_of_isRegularPath hR
    ⟨_, hasTopProducts_of_lower H h₁ hi hj hl hij hP hQ hR hK hs ht⟩

end Changes

/-- **Integral tops** are kept by handles. -/
theorem isKeptByHandles_hasIntegralTop : IsKeptByHandles HasIntegralTop where
  of_areEquivalentFamilies {E m} hk hE h := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    obtain ⟨Δ⟩ := nonempty_multiAnalyticData (twoFamilies E)
    obtain ⟨Q, hQ⟩ := exists_regularPath Δ h01
    exact hasIntegralTop_of_isRegularPath hQ ((hasTops_of_isSide _ Δ m {0, 1} hk
      (isSide_pair (D := twoFamilies E) h h01 hE)).hasHatTop (by simp) (by simp) hQ)
  of_unique := hasIntegralTop_of_unique
  exists_modelDiagram hk hE h := h.exists_modelDiagram hk hE

/-- **Integral tops** are kept by changes. -/
theorem isKeptByChanges_hasIntegralTop : IsKeptByChanges HasIntegralTop where
  of_marked := HasIntegralTop.of_marked
  of_isExchangeSetting H := fun ha hb ha' hb' => fun hab' h =>
    (h.lower H.turn (H.hasOneTorsionClass ha' hb) ha' ha hb (H.turn.ne _ ha' _ hb)).upper
      H.turn (H.hasOneTorsionClass ha' hb') ha' hb hb' hab'

end RefinedNotions.SignedNaturality
