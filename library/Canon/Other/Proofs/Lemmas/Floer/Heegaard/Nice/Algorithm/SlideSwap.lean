import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Algorithm.Faces

/-!
# The two names of a slide

A slide of the map is named by one end of each of the two edges; naming it by the other ends gives
an isomorphic map.

## Main results

* `Canon.Floer.Heegaard.SquareMap.CanSlide.sB`: the slide can be named by the other ends;
* `Canon.Floer.Heegaard.SquareMap.slideSwapIso`: the isomorphism.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

variable {M : SquareMap}

attribute [local implicit_reducible] SquareMap.slide

/-- The other end of an edge has the same side. -/
theorem side_sB (e : M.Dart) : M.side (M.sB e) = M.side e := by
  ext x
  exact ⟨fun h => ((sB_mem_side e).2 (self_mem_side e)).trans h,
    fun h => Relation.ReflTransGen.head (Or.inl (M.sB_sB e).symm) h⟩

/-- Seen from the other end the four ends are named the other way round. -/
theorem betaEnd_sB (t : M.Dart) (b k : Bool) : betaEnd (M.sB t) (b, k) = betaEnd t (!b, k) := by
  cases b <;> cases k <;> simp [betaEnd]

/-- The four ends are the same from both ends of an edge. -/
theorem exists_betaEnd_sB_iff {t x : M.Dart} :
    (∃ p, betaEnd (M.sB t) p = x) ↔ ∃ p, betaEnd t p = x :=
  ⟨fun ⟨⟨b, k⟩, h⟩ => ⟨(!b, k), by rw [← betaEnd_sB]; exact h⟩,
    fun ⟨⟨b, k⟩, h⟩ => ⟨(!b, k), by rw [betaEnd_sB, Bool.not_not]; exact h⟩⟩

variable {t e : M.Dart}

/-- A slide can be named by the other ends of the two edges. -/
theorem CanSlide.sB (h : M.CanSlide t e) : M.CanSlide (M.sB t) (M.sB e) where
  parity_eq := by simp [h.parity_eq]
  sameFace := sameFace_sB_left.2 (sameFace_sB_right.2 h.sameFace)
  not_marked := by simpa using h.not_marked
  not_marked_side x hx := h.not_marked_side x (side_sB e ▸ hx)
  ne_beyond_beta hs := h.ne_beyond_beta (by
    rw [← M.sB_fB] at hs
    exact sameFace_sB_right.1 (sameFace_sB_left.1 hs))
  notMem_side := fun ⟨b, k⟩ => by
    rw [betaEnd_sB, side_sB]
    exact h.notMem_side _

/-- The slide named by the other ends of the two edges is the same map. -/
def slideSwapIso (h : M.CanSlide t e) :
    (M.slide t e h).Iso (M.slide (M.sB t) (M.sB e) h.sB) where
  toEquiv := Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.setCongr (side_sB e).symm) (Equiv.refl _))
  map_sA := by
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩)
    · by_cases hx : x ∈ M.side e
      · simp [slide, slideSA, side_sB, hx]
      · by_cases hx' : M.sA x ∈ M.side e <;> simp [slide, slideSA, side_sB, hx, hx']
    · by_cases hx' : M.sA x ∈ M.side e <;> simp [slide, slideSA, side_sB, hx']
    · simp [slide, slideSA]
  map_sB := by
    rintro (x | ⟨⟨x, hx⟩, k⟩)
    · by_cases hp : ∃ p, betaEnd t p = x
      · obtain ⟨⟨b, k⟩, rfl⟩ := hp
        have h' : betaEnd t (b, k) = betaEnd (M.sB t) (!b, k) := by
          rw [betaEnd_sB, Bool.not_not]
        simp only [slide, slideSB, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
        rw [(betaEnd_injective t).extend_apply, h', (betaEnd_injective (M.sB t)).extend_apply]
        cases b <;> simp [slideEnd]
      · simp [slide, slideSB, extend_apply' _ _ _ hp,
          extend_apply' _ _ _ (exists_betaEnd_sB_iff.not.2 hp)]
    · by_cases h₁ : x = e
      · subst h₁
        simp [slide, slideSB, (M.sB_ne_self _).symm, betaEnd_sB]
      by_cases h₂ : x = M.sB e
      · subst h₂
        simp [slide, slideSB, M.sB_ne_self, betaEnd_sB]
      · simp [slide, slideSB, h₁, h₂]
  map_fA := by rintro (x | ⟨x, k⟩) <;> simp [slide]
  map_fB := by rintro (x | ⟨x, k⟩) <;> simp [slide]
  map_marked := by
    rintro (x | ⟨⟨x, hx⟩, _ | _⟩) <;>
      simp [slide, slideMarked, or_comm, ← M.sB_fB]

end Canon.Floer.Heegaard.SquareMap

end
