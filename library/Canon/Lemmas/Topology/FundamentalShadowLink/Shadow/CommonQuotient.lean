/-
Spaces that are the same quotient of a compact space.
-/
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Separation.Hausdorff

/-!
# Common quotients of a compact space

Two continuous maps of a compact space to Hausdorff spaces that have the same fibres over two sets
define a homeomorphism of these sets.
-/

open Set Topology

namespace SimplePolyhedron

variable {K A B : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace A] [T2Space A]
  [TopologicalSpace B] {π : K → A} {ρ : K → B} {A' : Set A} {B' : Set B}

/-- A map that is constant on the fibres of a map of a compact space descends. -/
theorem exists_continuous_of_fibres (hπ : Continuous π) (hρ : Continuous ρ)
    (hA : ∀ a ∈ A', ∃ k, π k = a) (hm : ∀ k, π k ∈ A' → ρ k ∈ B')
    (hf : ∀ k l, π k ∈ A' → π k = π l → ρ k = ρ l) :
    ∃ h : A' → B', Continuous h ∧ ∀ k (hk : π k ∈ A'), (h ⟨π k, hk⟩ : B) = ρ k := by
  choose s hs using hA
  have hh : ∀ k (hk : π k ∈ A'), ρ (s _ hk) = ρ k := fun k hk =>
    (hf _ _ hk (hs _ hk).symm).symm
  refine ⟨fun a => ⟨ρ (s a a.2), hm _ (by rw [hs a a.2]; exact a.2)⟩, ?_, hh⟩
  have hq : IsQuotientMap (A'.restrictPreimage π) :=
    (hπ.isClosedMap.restrictPreimage A').isQuotientMap hπ.restrictPreimage fun a =>
      ⟨⟨s a a.2, by rw [mem_preimage, hs a a.2]; exact a.2⟩, Subtype.ext (hs a a.2)⟩
  rw [hq.continuous_iff]
  refine Continuous.subtype_mk ((hρ.comp continuous_subtype_val).congr fun k => ?_) _
  exact (hh k k.2).symm

/-- **Maps of a compact space with the same fibres define a homeomorphism.** -/
theorem exists_homeomorph_of_fibres [T2Space B] (hπ : Continuous π) (hρ : Continuous ρ)
    (hA : ∀ a ∈ A', ∃ k, π k = a) (hB : ∀ b ∈ B', ∃ k, ρ k = b) (hm : ∀ k, π k ∈ A' ↔ ρ k ∈ B')
    (hf : ∀ k l, π k ∈ A' → π l ∈ A' → (π k = π l ↔ ρ k = ρ l)) :
    ∃ h : A' ≃ₜ B', ∀ k (hk : π k ∈ A'), (h ⟨π k, hk⟩ : B) = ρ k := by
  obtain ⟨h, hc, hh⟩ := exists_continuous_of_fibres hπ hρ hA (fun k => (hm k).1)
    fun k l hk hkl => (hf k l hk (hkl ▸ hk)).1 hkl
  obtain ⟨i, ic, ih⟩ := exists_continuous_of_fibres hρ hπ hB (fun k => (hm k).2)
    fun k l hk hkl => (hf k l ((hm k).2 hk) ((hm l).2 (hkl ▸ hk))).2 hkl
  refine ⟨⟨⟨h, i, ?_, ?_⟩, hc, ic⟩, hh⟩
  · rintro ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := hA a ha
    have : h ⟨π k, ha⟩ = ⟨ρ k, (hm k).1 ha⟩ := Subtype.ext (hh k ha)
    rw [this]
    exact Subtype.ext (ih k _)
  · rintro ⟨b, hb⟩
    obtain ⟨k, rfl⟩ := hB b hb
    have : i ⟨ρ k, hb⟩ = ⟨π k, (hm k).2 hb⟩ := Subtype.ext (ih k hb)
    rw [this]
    exact Subtype.ext (hh k _)

end SimplePolyhedron
