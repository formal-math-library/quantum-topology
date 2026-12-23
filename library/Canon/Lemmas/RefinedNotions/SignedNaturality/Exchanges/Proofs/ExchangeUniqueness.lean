/-
Lemmas only: the morphisms of an exchange of the upper circles are unique.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ChangedHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.ExchangeTranslates
import Canon.Lemmas.RefinedNotions.SignedNaturality.Exchanges.Proofs.SignedExchanges

/-!
# Uniqueness of the morphisms of exchanges

A lower family of circles is given with upper ones of two handlebodies.  The morphisms of the signed
triangles with a hat top of the two upper families are composed with that of a small translate of
the first one.  So they are unique, and for two paths of the first pair they differ by the change of
the path.

## Main results

* `RefinedNotions.SignedNaturality.hasTranslate_exchange`: the signed exchange with the translate.
* `RefinedNotions.SignedNaturality.hasTranslate_exchange_marked`: over all marked surfaces.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FurtherProofs.FloerNaturality
open scoped Manifold ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : MultiDiagram 3} {m : Fin M.k} {κ κ' : H1 M.Surface}
  {S : ∀ a b : Fin 3, Set (M.Generator a b)}

/-- **Exchanges** are signed exchanges when the generators of each second pair have one label, also
if those of the first pairs have another one. -/
theorem isSignedExchange_of_subset {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
    {T T' T'' : Set (Fin N)} {S : ∀ a b : Fin N, Set (D.Generator a b)}
    (H : IsExchangeSetting D m .hat T T' T'' S) (Δ : MultiAnalyticData D) {κ : H1 D.Surface}
    (hS : ∀ i ∈ T, ∀ l ∈ T'', S i l ⊆ labelGenerators D m κ i l) :
    IsSignedExchange D m T T' T'' S := by
  first
  | exact IsSignedExchange.of_isExchangeSetting H Δ hS
  | exact
      { fst := H.fst
        snd := H.snd
        turn := H.turn
        hasOneTorsionClass := fun _ hj _ hl => H.hasOneTorsionClass hj hl
        corner := fun i hi _ hj l hl => by
          first
          | exact isUpperCorner_exchange H Δ hi hj hl
          | exact isUpperCorner_exchange H Δ hi hj hl (hS i hi l hl)
        first := fun _ hi _ hj _ hj' _ hl => isRectangleSetting_first H hi hj hj' hl
        second := fun _ hi _ hj _ hl _ hl' => isRectangleSetting_second H hi hj hl hl'
        lower := by
          intros
          first
          | apply isRectangleSetting_third H <;> assumption
          | apply isRectangleSetting_exchange H <;> assumption
          | apply isRectangleSetting_lower H <;> assumption }

/-- **The generators with a label for each handlebody** have translates of the first upper
circles. -/
theorem hasTranslate_exchange (H : IsExchangeSetting M m .hat {0} {1} {2} S)
    (hS : S 0 1 = labelGenerators M m κ 0 1) (hS' : S 0 2 = labelGenerators M m κ' 0 2)
    (h₁ : HasBlockGuard M {1, 2} (range M.w) (S 0 1))
    (hz : ∀ P ∈ blockDomains M {1, 2}, (∀ p ∉ ⋃ a, familySet M.curve a, 0 ≤ P p) →
      ∀ p ∉ ⋃ a, familySet M.curve a, P p = 0)
    (hy : (torsionGenerators M m 1 2).Nonempty) (Δ : MultiAnalyticData M) :
    HasTranslate m Δ (S 0 1) (S 0 2) := by
  obtain ⟨G, u, h, Δ', hM, hW, hg, hV⟩ := exists_isMarkedTranslate M 1 Δ
  have hT : IsWaveTranslate (M.addFamily h) G 0 u 0 1 3 := hW 0 (by decide)
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  obtain ⟨θ, hθ⟩ := exists_topPoint hT H.fst.one h13
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ' h13
  have htop := isTopGenerator_single_of_isWaveTranslate Δ' h13 hT H.fst.one hQ hθ m
  have HE := isExchangeSetting_addTranslate H hS hS' h₁ hz hy.choose_spec hM h hT hθ
    (mem_torsionGenerators_of_isTopGenerator htop (θ, ⟨0, mem_Iic.2 le_rfl⟩) (by simp))
  refine ⟨_, h, Δ', _, hg, hV, ?_, ?_,
    isSignedExchange_of_subset (D := M.addFamily h) (κ := κ') HE Δ' ?_⟩
  · exact hS.symm
  · exact hS'.symm
  · rintro _ rfl _ rfl
    exact subset_rfl

/-- **The generators with a label for each handlebody** have translates over all marked surfaces. -/
theorem hasTranslate_exchange_marked (H : IsExchangeSetting M m .hat {0} {1} {2} S)
    (hS : S 0 1 = labelGenerators M m κ 0 1) (hS' : S 0 2 = labelGenerators M m κ' 0 2)
    (h₁ : HasBlockGuard M {1, 2} (range M.w) (S 0 1))
    (hz : ∀ P ∈ blockDomains M {1, 2}, (∀ p ∉ ⋃ a, familySet M.curve a, 0 ≤ P p) →
      ∀ p ∉ ⋃ a, familySet M.curve a, P p = 0)
    (hy : (torsionGenerators M m 1 2).Nonempty) (X : MarkedSurface M.Surface)
    (Δ : MultiAnalyticData (markedMulti M X)) :
    HasTranslate (M := markedMulti M X) m Δ (markedPoint M X 0 1 '' S 0 1)
      (markedPoint M X 0 2 '' S 0 2) := by
  refine hasTranslate_exchange (H.marked X)
    ((congrArg _ hS).trans (image_markedPoint_labelGenerators m (by decide) X κ))
    ((congrArg _ hS').trans (image_markedPoint_labelGenerators m (by decide) X κ')) ?_ ?_ ?_ Δ
  · have := HasDomainGuard.marked X (fun P hP => blockDomains_marked_le X _ hP) (by decide) h₁
    rwa [← range_comp] at this
  · intro P hP hpos q hq
    obtain ⟨q, rfl⟩ := X.map.surjective q
    exact hz _ (blockDomains_marked_le X _ hP)
      (fun p hp => hpos _ fun hm => hp ((map_mem_familySet_marked_iff X).1 hm)) q
        fun hm => hq ((map_mem_familySet_marked_iff X).2 hm)
  · rw [← image_markedPoint_torsionGenerators m (by decide) X]
    exact hy.image _

end RefinedNotions.SignedNaturality
