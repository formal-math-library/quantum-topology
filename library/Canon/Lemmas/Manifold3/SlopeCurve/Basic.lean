/-
First lemmas: embedded circles carrying a class of the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Surface.Circle

/-!
# Embedded circles carrying a class of the fundamental group: first lemmas

## Main results

* `FundamentalGroup.isConj_or_isConj_inv_of_range_eq`: two classes carried by the same curve are
  conjugate, up to inversion of one of them.
-/

open Topology

namespace FundamentalGroup

variable {T : Type*} [TopologicalSpace T]

/-- Reparametrising a free loop by a homeomorphism of the circle keeps its representatives, or
inverts them all. -/
theorem RepresentsLoop.comp_homeomorph {b : T} {α : FundamentalGroup T b} {γ : C(Circle, T)}
    (h : RepresentsLoop α γ) (s : Circle ≃ₜ Circle) :
    RepresentsLoop α (γ.comp (s : C(Circle, Circle))) ∨
      RepresentsLoop α⁻¹ (γ.comp (s : C(Circle, Circle))) := by
  obtain ⟨q, hq⟩ := h
  have hq' : fundamentalGroupMulEquivOfPath q α = circleClass γ := hq
  obtain ⟨g₀, hg₀, hmap⟩ : ∃ g₀ : FundamentalGroup Circle 1,
      Circle.fundamentalGroupEquiv 1 g₀ = Multiplicative.ofAdd 1 ∧
        FundamentalGroup.map γ 1 g₀ = circleClass γ :=
    ⟨circleClass (ContinuousMap.id Circle), Circle.fundamentalGroupEquiv_circleClass_id, rfl⟩
  rcases Circle.degree_homeomorph s with hs | hs
  · left
    have h1 : RepresentsLoop g₀ (s : C(Circle, Circle)) := by
      rw [Circle.representsLoop_iff, hg₀, hs]
    have h2 := h1.map γ
    rw [hmap, ← hq'] at h2
    exact (representsLoop_mulEquivOfPath_iff q).1 h2
  · right
    have h1 : RepresentsLoop g₀⁻¹ (s : C(Circle, Circle)) := by
      rw [Circle.representsLoop_iff, map_inv, hg₀, hs, ← ofAdd_neg]
    have h2 := h1.map γ
    rw [map_inv, hmap, ← hq', ← map_inv] at h2
    exact (representsLoop_mulEquivOfPath_iff q).1 h2

/-- Two elements of the fundamental group represented by embedded circles with the same image are
conjugate, after inverting one of them if the two circles run in opposite directions. -/
theorem isConj_or_isConj_inv_of_range_eq {b : T} {α β : FundamentalGroup T b}
    {γ γ' : C(Circle, T)} (hγ : IsEmbedding γ) (hγ' : IsEmbedding γ')
    (hr : Set.range γ = Set.range γ') (hα : RepresentsLoop α γ) (hβ : RepresentsLoop β γ') :
    IsConj α β ∨ IsConj α⁻¹ β := by
  obtain ⟨s, hs⟩ := Circle.exists_homeomorph_of_range_eq hγ hγ' hr
  have e : γ' = γ.comp (s : C(Circle, Circle)) := by
    ext z : 1
    exact hs z
  rw [e] at hβ
  rcases hα.comp_homeomorph s with h | h
  · exact Or.inl (h.isConj hβ)
  · exact Or.inr (h.isConj hβ)

end FundamentalGroup
