import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Classification
import Canon.Lemmas.Links3.Seifert.NumberedGenerators
import Canon.Lemmas.Manifold3.SeifertFibred.Classification
import Canon.Published3.Seifert.SymbolEquivalence

/-!
# Equivalent Seifert invariants and isomorphic groups

Over bases of non-positive Euler characteristic, normalised Seifert invariants are equivalent
exactly when the fundamental groups are isomorphic
(`Published3.Seifert.SymbolEquivalence.nonempty_mulEquiv_iff`).
-/

open Finset LowDimensionalTopology.ClosedFibred Manifold3

namespace Published3.Seifert.SymbolEquivalence

/-- Two families of pairs have the same values exactly when a bijection matches them. -/
theorem map_univ_eq_iff {r r' : ℕ} {p : Fin r → ℕ × ℤ} {q : Fin r' → ℕ × ℤ} :
    univ.val.map q = univ.val.map p ↔ ∃ σ : Fin r ≃ Fin r', ∀ i, q (σ i) = p i := by
  refine ⟨fun h => Multiset.exists_equiv_of_map_univ_eq h.symm, ?_⟩
  rintro ⟨σ, hσ⟩
  rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ => hσ i

variable {ε ε' : Bool} {g g' r r' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {b b' : ℤ}

/-- The invariants of the flat group over the Klein bottle. -/
theorem isFlatKlein_iff : (⟨ε, g, r, α, β, b⟩ : Invariants).IsFlatKlein ↔
    (⟨b, ε, g, univ.val.map fun i => (α i, β i)⟩ : SeifertSymbol) = kleinBottleSymbol := by
  have h : IsEmpty (Fin r) ↔ r = 0 := by rw [← Fintype.card_eq_zero_iff, Fintype.card_fin]
  simp only [Invariants.IsFlatKlein, kleinBottleSymbol, SeifertSymbol.mk.injEq,
    Multiset.map_eq_zero, val_eq_zero, univ_eq_empty_iff, h]
  tauto

/-- The invariants of the flat group over the sphere. -/
theorem isFlatPillow_iff : (⟨ε, g, r, α, β, b⟩ : Invariants).IsFlatPillow ↔
    (⟨b, ε, g, univ.val.map fun i => (α i, β i)⟩ : SeifertSymbol) = pillowcaseSymbol := by
  have h : univ.val.map (fun i => (α i, β i)) = {(2, 1), (2, 1), (2, 1), (2, 1)} ↔
      r = 4 ∧ ∀ i, α i = 2 ∧ β i = 1 := by
    rw [show ({(2, 1), (2, 1), (2, 1), (2, 1)} : Multiset (ℕ × ℤ)) = Multiset.replicate 4 (2, 1)
      from rfl, Multiset.eq_replicate]
    simp
  simp only [Invariants.IsFlatPillow, pillowcaseSymbol, SeifertSymbol.mk.injEq, h]
  tauto

/-- Equal invariants up to the mirror. -/
theorem sameUpToMirror_iff :
    (⟨ε, g, r, α, β, b⟩ : Invariants).SameUpToMirror ⟨ε', g', r', α', β', b'⟩ ↔
      (⟨b', ε', g', univ.val.map fun i => (α' i, β' i)⟩ : SeifertSymbol) =
          ⟨b, ε, g, univ.val.map fun i => (α i, β i)⟩ ∨
        (⟨b', ε', g', univ.val.map fun i => (α' i, β' i)⟩ : SeifertSymbol) =
          reverseSymbol ⟨b, ε, g, univ.val.map fun i => (α i, β i)⟩ := by
  simp only [Invariants.SameUpToMirror, reverseSymbol, SeifertSymbol.mk.injEq, Multiset.map_map,
    map_univ_eq_iff, Function.comp_def, Prod.mk.injEq, Multiset.card_map, card_val, card_univ,
    Fintype.card_fin, forall_and]
  constructor
  · rintro ⟨rfl, rfl, σ, hα, ⟨hβ, rfl⟩ | ⟨hβ, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl, rfl, σ, hα, hβ⟩
    · exact Or.inr ⟨rfl, rfl, rfl, σ, hα, hβ⟩
  · rintro (⟨rfl, rfl, rfl, σ, hα, hβ⟩ | ⟨rfl, rfl, rfl, σ, hα, hβ⟩)
    · exact ⟨rfl, rfl, σ, hα, Or.inl ⟨hβ, rfl⟩⟩
    · exact ⟨rfl, rfl, σ, hα, Or.inr ⟨hβ, rfl⟩⟩

/-- The relation of the invariants of isomorphic groups is the equivalence of the symbols. -/
theorem related_iff : (⟨ε, g, r, α, β, b⟩ : Invariants).Related ⟨ε', g', r', α', β', b'⟩ ↔
    IsEquivalentSymbol ⟨b, ε, g, univ.val.map fun i => (α i, β i)⟩
      ⟨b', ε', g', univ.val.map fun i => (α' i, β' i)⟩ := by
  rw [Invariants.Related, sameUpToMirror_iff, isFlatKlein_iff, isFlatKlein_iff, isFlatPillow_iff,
    isFlatPillow_iff, IsEquivalentSymbol, or_assoc]

/-- **The classification of closed Seifert fibre spaces by their groups.**  The bases are not
spherical, and those that are not orientable have crosscaps. -/
theorem nonempty_mulEquiv_iff {p : Fin r → ℕ × ℤ} {q : Fin r' → ℕ × ℤ}
    (hp : ∀ i, 0 < (p i).2 ∧ (p i).2 < (p i).1) (hq : ∀ i, 0 < (q i).2 ∧ (q i).2 < (q i).1)
    (hg : ε = false → g ≠ 0) (hg' : ε' = false → g' ≠ 0)
    (hχ : (2 - g * cond ε 2 1 - ∑ i, (1 - ((p i).1 : ℚ)⁻¹)) ≤ 0)
    (hχ' : (2 - g' * cond ε' 2 1 - ∑ i, (1 - ((q i).1 : ℚ)⁻¹)) ≤ 0) :
    Nonempty (SeifertGroup ε g b p ≃* SeifertGroup ε' g' b' q) ↔
      IsEquivalentSymbol ⟨b, ε, g, univ.val.map p⟩ ⟨b', ε', g', univ.val.map q⟩ := by
  obtain ⟨e⟩ := nonempty_seifertGroup_mulEquiv (ε := ε) (g := g) (b := b) (p := p)
  obtain ⟨e'⟩ := nonempty_seifertGroup_mulEquiv (ε := ε') (g := g') (b := b') (p := q)
  have h : ∀ {ε : Bool} {g r : ℕ} {p : Fin r → ℕ × ℤ},
      (2 - g * cond ε 2 1 - ∑ i, (1 - ((p i).1 : ℚ)⁻¹)) ≤ 0 →
      ∑ i, (((p i).1 : ℕ) : ℚ)⁻¹ + 2 ≤ (r + g * cond ε 2 1 : ℕ) := fun {ε g r p} hχ => by
    rw [sum_sub_distrib] at hχ
    cases ε <;> simp at hχ ⊢ <;> linarith
  refine Iff.trans ⟨fun ⟨φ⟩ => ⟨(e.trans φ).trans e'.symm⟩, fun ⟨φ⟩ => ⟨(e.symm.trans φ).trans e'⟩⟩
    ((Invariants.nonempty_mulEquiv_iff (I := ⟨ε, g, r, _, _, b⟩) (J := ⟨ε', g', r', _, _, b'⟩)
      ⟨hp, hg, h hχ⟩ ⟨hq, hg', h hχ'⟩).trans related_iff)

end Published3.Seifert.SymbolEquivalence
