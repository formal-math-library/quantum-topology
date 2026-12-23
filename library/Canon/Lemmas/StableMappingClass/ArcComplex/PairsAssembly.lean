/-
The input on pairs of gaps for the arc model of a chord surface.
-/
import Canon.Lemmas.StableMappingClass.ArcComplex.Pairs
import Canon.Lemmas.StableMappingClass.ArcComplex.SlidePairs

/-!
# Pairs of gaps of a chord surface

Of two gaps in one region either one follows the other round the region, and then there is a
slide between them, or neither does, and then the complex of all systems between them is acyclic.

## Main results

* `StableMappingClass.Chord.pairsAcyclicOrSlide_arcModel`: the hypothesis `PairsAcyclicOrSlide`
  holds in every arc model of a chord surface.
-/

namespace StableMappingClass.Chord

open Connectivity

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {hS : IsSurface H Q}
variable {ρ : Finset (arcData hS).Arc} {c₀ c₁ : (arcData hS).Gap}

open scoped Classical in
/-- If a point over one gap is followed in their region by one over another, there is a setting
for a slide. -/
theorem sideSetting_of_isJoinedBySide (d : Dart H Q) (hρ : (arcData hS).IsSystem ρ)
    (hc₀ : (arcData hS).IsGap ρ c₀) (hc₁ : (arcData hS).IsGap ρ c₁) (hne : c₀ ≠ c₁)
    (h : IsJoinedBySide ρ c₀ c₁) : SideSetting ρ (gapSet ρ c₀) c₀ c₁ :=
  ⟨hρ, hc₀, hc₁, hne, isRegion_gapSet d hρ hc₀, h⟩

open scoped Classical in
/-- Without arcs every map is a slide. -/
theorem isSlide_of_isEmpty {M : ArcModel} (hA : M.Arc → False) {ρ : Finset M.Arc}
    (hρ : M.IsSystem ρ) (G G' : M.Gap) : M.IsSlide ρ G G' id := by
  have hemp : ∀ τ : Finset M.Arc, τ = ∅ := fun τ =>
    Finset.eq_empty_of_forall_notMem fun v _ => hA v
  have hmem : ∀ a b, (∅ : Finset M.Arc) ∈ M.nonseparatingSystems ρ a b := fun a b =>
    ⟨⟨Finset.disjoint_empty_left _, by rwa [Finset.union_empty], by simp⟩, by
      rw [Finset.union_empty]
      intro K K' hK hK' h
      rwa [M.proj_self hK, M.proj_self hK'] at h⟩
  exact ⟨fun v _ => (hA v).elim, fun τ _ => by simp [hemp τ, ArcModel.noSeqSystems, hmem],
    fun v => (hA v).elim⟩

open scoped Classical in
/-- The arc model of a chord surface satisfies the hypothesis on pairs of gaps. -/
theorem pairsAcyclicOrSlide_arcModel {gen : Set P → ℕ} (hgen : IsRegionGenus H Q gen)
    (hbound : ∃ B, ∀ ρ, (arcData hS).IsSystem ρ → ρ.card ≤ B) :
    (arcModel hS hgen hbound).PairsAcyclicOrSlide := by
  intro (ρ : Finset (arcData hS).Arc) hρ (c₀ : (arcData hS).Gap) (c₁ : (arcData hS).Gap) hc₀ hc₁
    hne hreg _
  by_cases hd : Nonempty (Dart H Q)
  · obtain ⟨d⟩ := hd
    by_cases h₀ : IsJoinedBySide ρ c₀ c₁
    · exact .inr (.inl (sideSetting_of_isJoinedBySide d hρ hc₀ hc₁ hne h₀).exists_isSlide)
    by_cases h₁ : IsJoinedBySide ρ c₁ c₀
    · exact .inr (.inr (sideSetting_of_isJoinedBySide d hρ hc₁ hc₀ hne.symm h₁).exists_isSlide)
    exact .inl (acyclicUpTo_allSystems_of_pure hgen hbound hρ hc₀ hc₁ hne hreg h₀ h₁)
  · exact .inr (.inl ⟨id, isSlide_of_isEmpty
      (fun v => hd ⟨((arcModel hS hgen hbound).arc_surjective v).choose⟩) hρ c₀ c₁⟩)

end StableMappingClass.Chord
