/-
Guarded families of circles of an exchange of pairs of handlebodies, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ExchangeUniqueness
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ExchangedFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.TurnedFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.ExchangedTops
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.HatGuards

/-!
# Exchanges of guarded families with signs

Two pairs of handlebodies have a common first one, and some circles of the second one are exchanged
for dual ones, of infinite order in the closed manifold of the second pair.  Families of circles of
the three handlebodies whose periodic domains are guarded in the hat flavour are a signed exchange
over every marked surface.  In it hat tops make unique morphisms.

## Main results

* `RefinedNotions.IsHatGuarded.areTurned`: guarded families.
* `RefinedNotions.SignedNaturality.AreExchanged.areTurned`: exchanges of pairs with one structure.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FurtherProofs.FloerNaturality BasedSurface RefinedNotions.SignedNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}
  {P Q : BodyPair F} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {N : ℕ}
  {c : Fin N → CircleFamily E} {σ : Fin N → Fin 3} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)

namespace IsHatGuarded

variable (hc : IsHatGuarded d m P Q χ c σ) (h : IsUpperExchange P Q)
  (hs : P.upper.windings ⊓ (P.lower.windings ⊔ Q.upper.windings) ≤ Q.upper.windings)
  (hP : χ ∈ pairPairings d P) (hQ : χ ∈ pairPairings d Q)
include hk hd h hs hP hQ

/-- **Guarded families** are a signed exchange over every marked surface. -/
theorem isSignedExchange (X : MarkedSurface E.Surface) : IsSignedExchange
    (markedMulti hc.areFamilies.multi X) m (σ ⁻¹' {0}) (σ ⁻¹' {1}) (σ ⁻¹' {2}) fun a b =>
      markedPoint hc.areFamilies.multi X a b '' hc.areFamilies.gens
        (![pairTuples d m P, pairTuples d m P, pairTuples d m Q] (σ b)) a b := by
  obtain ⟨κ, hκ⟩ := exists_gens_eq_labelGenerators hk hd Q hc.areFamilies
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData (markedMulti hc.areFamilies.multi X)
  have H := hc.isExchangeSetting hk hd h hs hP hQ
  refine .of_isExchangeSetting (H.marked X) Δ (κ := (pullbackEquiv X.map.toHomeomorph).symm κ)
    fun i hi l hl => ?_
  have hil := H.snd.ne i hi l hl
  have hl' : σ l = 2 := hl
  rw [← image_markedPoint_labelGenerators (M := hc.areFamilies.multi) m hil X, hl',
    ← hκ i l hil (h.lower_eq ▸ hc.joined_of_mem hi) (hc.joined_of_mem hl)]
  exact subset_rfl

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The morphisms of hat tops of one family of each handlebody, over every marked surface. -/
theorem hasChangedHoms {c : Fin 3 → CircleFamily E} (hc : IsHatGuarded d m P Q χ c id)
    (W : C(E.Surface, Circle)) (X : MarkedSurface E.Surface) :
    HasChangedHoms (D := markedMulti hc.areFamilies.multi X)
      (sideTwist (M := hc.areFamilies.multi) W {0} X) m (i := 0) (j := 1) (l := 2) (by decide)
      (by decide) (by decide)
      (markedPoint hc.areFamilies.multi X 0 1 '' hc.areFamilies.gens (pairTuples d m P) 0 1)
      (markedPoint hc.areFamilies.multi X 0 2 '' hc.areFamilies.gens (pairTuples d m Q) 0 2) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have s : (id ⁻¹' {0}ᶜ : Set (Fin 3)) = {1, 2} := by
    ext a
    fin_cases a <;> simp
  have hχ : ∀ g, χ (realClass g) = 0 := hP.choose_spec.2.apply_realClass
  have H := hc.isExchangeSetting hk hd h hs hP hQ
  obtain ⟨κ, hκ⟩ := exists_gens_eq_labelGenerators hk hd P hc.areFamilies
  obtain ⟨κ', hκ'⟩ := exists_gens_eq_labelGenerators hk hd Q hc.areFamilies
  have hz := hc.isGuarded.eq_zero hk hχ hc.areFamilies subset_union_right
    (.inr IsGuardedFamily.disjoint)
  rw [s] at hz
  have h₁ := (hc.isGuarded.hasDomainGuard hk hχ hc.areFamilies IsGuardedFamily.disjoint (a := 0)
    (b := 1) rfl h01.symm ((isPairedSystem_pairTuples hk hd hP).pairing hc.areFamilies h01
      (hc.joined 0) (hc.joined 1)) (.inr (mem_range_self m))).mono le_sup_right subset_rfl
        subset_rfl
  rw [s] at h₁
  -- the integral top
  have h₂ := bodyCircles_spec hk hd P.exists_upper
  have h₃ := bodyCircles_spec hk hd Q.exists_upper
  obtain ⟨g, x, y, hxy⟩ := h.exists_system
  have ht : HasIntegralTop (hc.areFamilies.pair h12) m := hxy.holds_of_isAdmissible
    isKeptByHandles_hasIntegralTop isKeptByChanges_hasIntegralTop hk hd h₂.2 h₃.2
      h₂.1.isSmoothEmbedding h₃.1.isSmoothEmbedding (hc.joined 1) (hc.joined 2)
        (hc.isAdmissible_upper hk hχ h01.symm h02.symm h12)
  have hS : IsDiscSetting (hc.areFamilies.multi.pair 1 2 h12) .minus
      (torsionGenerators hc.areFamilies.multi m 1 2) :=
    isDiscSetting_of_isHalfSetting (H.turn.halfUpper rfl) rfl
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData hc.areFamilies.multi
  obtain ⟨R, hR⟩ := exists_regularPath Δ' h12
  refine hasChangedHoms_of_hasTranslate (M := markedMulti hc.areFamilies.multi X) ?_
    ((hc.isSignedExchange hk hd h hs hP hQ X).corner 0 rfl 1 rfl 2 rfl)
    (hasTranslate_exchange_marked H (hκ 0 1 h01 (hc.joined 0) (hc.joined 1))
      (hκ' 0 2 h02 (h.lower_eq ▸ hc.joined 0) (hc.joined 2)) h₁ hz
        (ht.hasHatTop_of_isRegularPath H.fst.one hS hR).nonempty X) fun Δ _ hQ =>
          HasIntegralTop.hasHatTop_sideRule (M := hc.areFamilies.multi) (i := 1) (j := 2) H.fst.one
            hS ht W (T := {0}) (by simp) hQ
  rintro _ ha ⟨_, rfl, rfl⟩
  exact ha rfl

include hc in
/-- **Guarded families** have unique morphisms of hat tops. -/
theorem areTurned (W : C(E.Surface, Circle)) :
    AreTurned W m (pairTuples d m P) (pairTuples d m Q) c σ := by
  refine .of_triples (hc.isSignedExchange hk hd h hs hP hQ) fun e hf he hσ X => ?_
  have hc' := hc.comp he (by norm_num)
  rw [hσ] at hc'
  exact hc'.hasChangedHoms hk hd h hs hP hQ W X

end IsHatGuarded

/-- **Families of an exchange of pairs with one structure** have unique morphisms of hat tops. -/
theorem SignedNaturality.AreExchanged.areTurned [Fact (1 ≤ (3 : ℝ≥0∞))] {S S' : TupleSystem E}
    {W : C(E.Surface, Circle)} (h : AreExchanged m S S' c σ)
    : AreTurned W m S S' c σ := by
  obtain ⟨hk, F, d, P, Q, hd, hPQ, rfl, rfl, χ, hχ, hg⟩ := h
  obtain ⟨g, b, b', hb⟩ := hPQ.exists_system
  have hs := (hasExchangeSpan_exchangeSides hk hd hPQ).span
  exact IsHatGuarded.areTurned hk hd ⟨hg.areFamilies, hg.joined, hg.isGuarded.of_minus⟩
    ⟨hPQ.lower_eq, g, b, b', hb.mono le_top⟩ (by
      rw [windings_eq_map (bodyCircles_spec hk hd P.exists_lower).2,
        windings_eq_map (bodyCircles_spec hk hd P.exists_upper).2,
        windings_eq_map (bodyCircles_spec hk hd Q.exists_upper).2, ← Submodule.map_sup,
        ← Submodule.map_inf _ (LinearEquiv.injective _)]
      exact Submodule.map_mono hs) (hPQ.pairPairings_subset hχ) hχ W

end RefinedNotions
