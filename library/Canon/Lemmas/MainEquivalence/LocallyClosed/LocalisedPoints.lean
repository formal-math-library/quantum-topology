import Canon.Lemmas.MainEquivalence.LocallyClosed.ClosedLoci

/-!
# Locally closed parts over localisations

A point over a domain lies in a given locally closed part or avoids it, after one function that is
not zero is inverted.

## Main results

* `SatakeTheory.MainEquivalence.exists_ne_zero_and_mem_or_avoiding`.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory
open LanglandsTheory.Kashiwara (CutOut mem_avoiding_iff)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k]

/-- **Over a localisation a point lies in a locally closed part or avoids it.** -/
theorem exists_ne_zero_and_mem_or_avoiding {W : ClassicalPrestack k} {S O S' O' T : Set W.obj}
    (hS : CutOut W S O) (hS' : CutOut W S' O') (hT : ∀ {b c : W.obj}, (b ⟶ c) → b ∈ T → c ∈ T)
    (h : ∀ b, _root_.IsReduced (W.p.obj b) → (b ∈ S ∩ O' ↔ b ∈ T)) (a : W.obj)
    [IsDomain (W.p.obj a)] :
    ∃ r : W.p.obj a, r ≠ 0 ∧ ∀ {b : W.obj} (m : a ⟶ b), IsUnit ((W.p.map m).hom r) →
      _root_.IsReduced (W.p.obj b) → b ∈ T ∨ b ∈ Kashiwara.avoiding W T := by
  obtain ⟨t, ht⟩ := hS a inferInstance
  obtain ⟨t', ht'⟩ := hS' a inferInstance
  by_cases h₁ : ∃ x ∈ t, x ≠ 0
  · obtain ⟨x, hx, hx'⟩ := h₁
    refine ⟨x, hx', fun {b} m hm _ => .inr ((mem_avoiding_iff hT).2 fun c f hc hc' hcT => ?_)⟩
    have h₀ := (ht c (m ≫ f) hc).1.1 ((h c hc).2 hcT).1 x hx
    rw [W.p.map_comp] at h₀
    exact (hm.map (W.p.map f).hom).ne_zero h₀
  push Not at h₁
  by_cases h₂ : ∃ y ∈ t', y ≠ 0
  · obtain ⟨y, hy, hy'⟩ := h₂
    refine ⟨y, hy', fun {b} m hm hb => .inl ((h b hb).1 ⟨(ht b m hb).1.2 fun x hx => ?_,
      (ht' b m hb).2.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨y, hy, rfl⟩) hm)⟩)⟩
    rw [h₁ x hx, map_zero]
  · push Not at h₂
    refine ⟨1, one_ne_zero, fun {b} m _ _ => .inr ((mem_avoiding_iff hT).2
      fun c f hc hc' hcT => ?_)⟩
    have h₀ := (ht' c (m ≫ f) hc).2.1 ((h c hc).2 hcT).2
    refine bot_ne_top (α := Ideal (W.p.obj c)) (h₀ ▸ (Ideal.span_eq_bot.2 ?_).symm)
    rintro _ ⟨y, hy, rfl⟩
    rw [h₂ y hy, map_zero]

end SatakeTheory.MainEquivalence
